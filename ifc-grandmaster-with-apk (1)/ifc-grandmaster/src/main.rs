mod deflate_codec;

use std::collections::{BTreeMap, HashMap};
use std::env;
use std::fs::{self, File};
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::sync::{mpsc, Arc, Mutex};
use std::thread;
use std::time::Instant;

// ============================================================================
// FORMAT CONSTANTS (IFC9 + IFC-OMEGA)
// ============================================================================

const MAGIC: &[u8; 4] = b"IFC9";
const MODE_SINGLE_FILE: u8 = 0;
const MODE_DIR_TREE: u8 = 1;

const FLAG_STORE: u8 = 0;
const FLAG_TEXT_FOLD: u8 = 1;
const FLAG_DELTA: u8 = 2;
const FLAG_ZLIB_UNWRAP: u8 = 3;
#[allow(dead_code)]
const FLAG_RAW_CM: u8 = 4;
const FLAG_DICT_CM: u8 = 5;
const FLAG_HYBRID_FAST: u8 = 6;
const FLAG_BWT_WRT: u8 = 7;
const FLAG_OMEGA_MAX: u8 = 8;

const EOS_MARKER: u8 = 0xFF;

// Virtual Archive Entry Types
const ENTRY_FILE: u8 = 0;
const ENTRY_EMPTY_DIR: u8 = 1;
const ENTRY_END_OF_ARCHIVE: u8 = 2;

// Chunking & Pre-Processor Constants
const CHUNK_SIZE: usize = 16 * 1024 * 1024;
const BWT_BLOCK_SIZE_STD: usize = 4 * 1024 * 1024;
const BWT_BLOCK_SIZE_ULTRA: usize = 8 * 1024 * 1024;
const IO_BUF_SIZE: usize = 256 * 1024;
const ESCAPE_BYTE: u8 = 0x1B;
const HIGH_ENTROPY_THRESHOLD: f64 = 7.65;
const PROBE_ENTROPY_THRESHOLD: f64 = 6.90;
const PROBE_SAMPLE_LEN: usize = 32 * 1024;

// Layer 2: Zero-Escape Semantic VQ-WRT Constants (up to 16,384 entries via 3-byte tier3 overflow)
const VQ_TIER1_BASE: u8 = 0x80;
const VQ_TIER1_COUNT: usize = 96; // 0x80..=0xDF
const VQ_TIER2_BASE: u8 = 0xE0;
const VQ_TIER2_PREFIXES: usize = 30; // 0xE0..=0xFD
const VQ_TIER2_COUNT: usize = VQ_TIER2_PREFIXES * 256; // 7,680
const VQ_TIER3_BASE: u8 = 0xFE;
const VQ_MAX_TOKENS: usize = 16_384;
const VQ_ESC_BYTE: u8 = 0xFF;
const VQ_MIN_LEN: usize = 3;
const VQ_MAX_LEN: usize = 24;

// Legacy WRT / Dict Constants (Flags 5..=7)
const WRT_TIER1_BASE: u8 = 0x80;
const WRT_TIER1_COUNT: usize = 111;
const WRT_TIER2_BASE: u8 = 0xEF;
const WRT_TIER2_PREFIXES: usize = 15;
const WRT_TIER2_COUNT: usize = WRT_TIER2_PREFIXES * 256;
const WRT_MAX_TOKENS: usize = WRT_TIER1_COUNT + WRT_TIER2_COUNT;
const WRT_ESC_BYTE: u8 = 0xFF;
const WRT_MIN_LEN: usize = 3;
const WRT_MAX_LEN: usize = 24;
const WORD_TIER1_MAX: usize = 127;
const DYN_DICT_TIER1: usize = 127;

// LZ77 Match Finder Constants
const LZ_HASH_BITS: usize = 22;
const LZ_MIN_MATCH: usize = 4;
const LZ_MAX_MATCH: usize = 273;
const LZ_MAX_DIST: usize = CHUNK_SIZE;
const LZ_CHAIN_LIMIT_STD: usize = 24;
const LZ_CHAIN_LIMIT_ULTRA: usize = 64;

// rANS Constants
const RANS_L: u32 = 1u32 << 23;
const RANS_SCALE_BITS: u32 = 12;
const RANS_SCALE: u32 = 1u32 << RANS_SCALE_BITS;

// Multi-Table rANS Constants
const MT_SUBBLOCK_SIZE: usize = 16 * 1024;
const OMEGA_NUM_TABLES: usize = 8;
const BWT_NUM_TABLES: usize = 6;
const MT_ALPHABET_SIZE: usize = 258;

// Legacy PAQ Constants
const NUM_ORDERS: usize = 12;
const STD_ORDER_SLOTS: usize = 16_384;
const ULTRA_ORDER_SLOTS: usize = 262_144;
const STD_MATCH_WIN: usize = 262_144;
const ULTRA_MATCH_WIN: usize = 4 * 1024 * 1024;
const ULTRA_MODE_BIT: u8 = 0x80;

const TEXT_TOKENS: &[&[u8]] = &[
    b"function ", b"https://", b"http://", b"return ", b"struct ", b"string",
    b"class=", b"style=", b"xmlns=", b"false", b"const ", b"pub fn ",
    b"impl ", b"match ", b"true", b"null", b"</div>", b"</span>",
    b"</script>", b"<div>", b"<span>", b"<script", b"utf-8", b"\": \"",
    b"\", \"", b"\": ", b"\",", b"\r\n", b"    ", b"  ", b"/>", b"</",
    b"{\n", b"}\n", b"==", b"!=", b"->", b"::", b"&&", b"||",
];

// ============================================================================
// CRC32, ENTROPY & INTEGRITY HELPERS
// ============================================================================

const fn build_crc32_table() -> [u32; 256] {
    let mut table = [0u32; 256];
    let mut i = 0;
    while i < 256 {
        let mut c = i as u32;
        let mut j = 0;
        while j < 8 {
            c = if (c & 1) != 0 {
                0xEDB8_8320u32 ^ (c >> 1)
            } else {
                c >> 1
            };
            j += 1;
        }
        table[i] = c;
        i += 1;
    }
    table
}
const CRC32_TABLE: [u32; 256] = build_crc32_table();

#[inline]
fn crc32(data: &[u8]) -> u32 {
    let mut crc = 0xFFFF_FFFFu32;
    for &b in data {
        crc = CRC32_TABLE[((crc ^ (b as u32)) & 0xFF) as usize] ^ (crc >> 8);
    }
    !crc
}

#[inline]
fn corrupt_err(stage: &str, e: io::Error) -> io::Error {
    io::Error::new(
        io::ErrorKind::InvalidData,
        format!("corrupted {} stream (integrity check failed): {}", stage, e),
    )
}

fn shannon_entropy(data: &[u8]) -> f64 {
    if data.is_empty() {
        return 0.0;
    }
    let mut counts = [0u32; 256];
    for &b in data {
        counts[b as usize] += 1;
    }
    let len = data.len() as f64;
    let mut ent = 0.0f64;
    for &c in &counts {
        if c > 0 {
            let p = (c as f64) / len;
            ent -= p * p.log2();
        }
    }
    ent
}

fn is_text_like(data: &[u8]) -> bool {
    if data.is_empty() {
        return false;
    }
    let sample_len = data.len().min(65_536);
    let mut printable = 0usize;
    let mut markup = 0usize;
    for &b in &data[..sample_len] {
        if (0x20..=0x7E).contains(&b) || matches!(b, b'\n' | b'\r' | b'\t') {
            printable += 1;
            if matches!(b, b'<' | b'>' | b'{' | b'}' | b'"' | b':' | b'=') {
                markup += 1;
            }
        }
    }
    (printable as f64) / (sample_len as f64) >= 0.85 && markup >= 8
}

fn push_varint(out: &mut Vec<u8>, mut val: u64) {
    loop {
        let mut b = (val & 0x7F) as u8;
        val >>= 7;
        if val != 0 {
            b |= 0x80;
        }
        out.push(b);
        if val == 0 {
            break;
        }
    }
}

fn read_varint(data: &[u8], off: &mut usize) -> io::Result<u64> {
    let mut val = 0u64;
    let mut shift = 0u32;
    loop {
        if *off >= data.len() || shift > 63 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad varint"));
        }
        let b = data[*off];
        *off += 1;
        val |= ((b & 0x7F) as u64) << shift;
        if (b & 0x80) == 0 {
            return Ok(val);
        }
        shift += 7;
    }
}

// Howard Hinnant's exact Gregorian calendar algorithms (pure integer arithmetic)
#[inline]
fn days_from_civil(y: i64, m: u32, d: u32) -> i64 {
    let y = y - if m <= 2 { 1 } else { 0 };
    let era = if y >= 0 { y } else { y - 399 } / 400;
    let yoe = (y - era * 400) as u32; // [0, 399]
    let m_adj = if m > 2 { m - 3 } else { m + 9 }; // [0, 11]
    let doy = (153 * m_adj + 2) / 5 + d - 1; // [0, 365]
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy; // [0, 146096]
    era * 146_097 + (doe as i64) - 719_468
}

#[inline]
fn civil_from_days(z: i64) -> (i64, u32, u32) {
    let z = z + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u32; // [0, 146096]
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365; // [0, 399]
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100); // [0, 365]
    let mp = (5 * doy + 2) / 153; // [0, 11]
    let d = doy - (153 * mp + 2) / 5 + 1; // [1, 31]
    let m = if mp < 10 { mp + 3 } else { mp - 9 }; // [1, 12]
    let y = if m <= 2 { y + 1 } else { y };
    (y, m, d)
}

fn parse_iso_timestamp_epoch(ts: &[u8]) -> Option<u64> {
    // Expected YYYY-MM-DDTHH:MM:SSZ (20 bytes)
    if ts.len() != 20
        || ts[4] != b'-'
        || ts[7] != b'-'
        || ts[10] != b'T'
        || ts[13] != b':'
        || ts[16] != b':'
        || ts[19] != b'Z'
    {
        return None;
    }
    let s = std::str::from_utf8(ts).ok()?;
    let year: i64 = s[0..4].parse().ok()?;
    let month: u32 = s[5..7].parse().ok()?;
    let day: u32 = s[8..10].parse().ok()?;
    let hour: u64 = s[11..13].parse().ok()?;
    let min: u64 = s[14..16].parse().ok()?;
    let sec: u64 = s[17..19].parse().ok()?;
    if !(1..=12).contains(&month) || !(1..=31).contains(&day) || hour > 23 || min > 59 || sec > 59 {
        return None;
    }
    let days = days_from_civil(year, month, day);
    // Verify day/month actually exist in Gregorian calendar (rejects Feb 30, Apr 31, etc.)
    let (ry, rm, rd) = civil_from_days(days);
    if ry != year || rm != month || rd != day {
        return None;
    }
    let epoch_signed = (days as i128) * 86_400 + (hour as i128) * 3_600 + (min as i128) * 60 + (sec as i128);
    u64::try_from(epoch_signed).ok()
}

fn format_iso_timestamp_epoch(epoch: u64) -> [u8; 20] {
    let epoch_i = epoch as i128;
    let days = epoch_i.div_euclid(86_400) as i64;
    let rem = epoch_i.rem_euclid(86_400) as u64;
    let hour = rem / 3_600;
    let min = (rem % 3_600) / 60;
    let sec = rem % 60;
    let (year, month, day) = civil_from_days(days);
    let s = format!(
        "{:04}-{:02}-{:02}T{:02}:{:02}:{:02}Z",
        year, month, day, hour, min, sec
    );
    let mut out = [0u8; 20];
    let bytes = s.as_bytes();
    if bytes.len() == 20 {
        out.copy_from_slice(bytes);
    }
    out
}

// ============================================================================
// LAYER 1: DYNAMIC WIKIPEDIA XML & KNOWLEDGE-GRAPH 4-STREAM SPLITTER
// ============================================================================

const XML_BOILERPLATE_TAGS: &[(&[u8], u8)] = &[
    (b"<page>", 1),
    (b"</page>", 2),
    (b"<revision>", 3),
    (b"</revision>", 4),
    (b"<timestamp>", 5),
    (b"</timestamp>", 6),
    (b"<contributor>", 7),
    (b"</contributor>", 8),
    (b"<text xml:space=\"preserve\">", 9),
    (b"</text>", 10),
    (b"<title>", 11),
    (b"</title>", 12),
    (b"<id>", 13),
    (b"</id>", 14),
];

fn is_wiki_xml_chunk(data: &[u8]) -> bool {
    if data.len() < 256 {
        return false;
    }
    let sample = &data[..data.len().min(256 * 1024)];
    let has_page = sample.windows(6).any(|w| w == b"<page>");
    let has_title = sample.windows(7).any(|w| w == b"<title>");
    let has_text = sample.windows(5).any(|w| w == b"<text");
    has_page && (has_title || has_text)
}

fn find_subslice(haystack: &[u8], needle: &[u8], start: usize) -> Option<usize> {
    if needle.is_empty() || start + needle.len() > haystack.len() {
        return None;
    }
    haystack[start..]
        .windows(needle.len())
        .position(|w| w == needle)
        .map(|p| start + p)
}

fn omega_xml_split_streams(input: &[u8]) -> Option<[Vec<u8>; 4]> {
    if !is_wiki_xml_chunk(input) {
        return None;
    }
    let mut stream_a: Vec<u8> = Vec::with_capacity(input.len() / 8); // Structure & Timestamps/IDs
    let mut stream_b: Vec<u8> = Vec::with_capacity(input.len() / 16); // Titles & Link Graph
    let mut stream_c: Vec<u8> = Vec::with_capacity(input.len() / 2); // Article Body Text
    let mut stream_d: Vec<u8> = Vec::with_capacity(input.len() / 16); // Residual / Escapes

    let mut title_to_id: HashMap<&[u8], u32> = HashMap::with_capacity(16_384);
    let mut next_title_id = 0u32;
    let mut last_id = 0u64;
    let mut last_ts = 0u64;

    let mut pos = 0usize;
    while pos < input.len() {
        let mut matched_tag = None;
        for &(tag, code) in XML_BOILERPLATE_TAGS {
            if input[pos..].starts_with(tag) {
                matched_tag = Some((tag, code));
                break;
            }
        }
        if let Some((tag, code)) = matched_tag {
            stream_a.push(code);
            pos += tag.len();

            if code == 13 {
                if let Some(end_id) = find_subslice(input, b"</id>", pos) {
                    let id_slice = &input[pos..end_id];
                    if let Ok(s) = std::str::from_utf8(id_slice) {
                        if let Ok(num) = s.trim().parse::<u64>() {
                            if num.to_string().as_bytes() == id_slice {
                                let diff = num.wrapping_sub(last_id);
                                last_id = num;
                                stream_a.push(0xA1);
                                push_varint(&mut stream_a, diff);
                                pos = end_id + 5;
                                continue;
                            }
                        }
                    }
                }
            } else if code == 5 {
                if let Some(end_ts) = find_subslice(input, b"</timestamp>", pos) {
                    let ts_slice = &input[pos..end_ts];
                    if let Some(epoch) = parse_iso_timestamp_epoch(ts_slice) {
                        if format_iso_timestamp_epoch(epoch).as_slice() == ts_slice {
                            let diff = epoch.wrapping_sub(last_ts);
                            last_ts = epoch;
                            stream_a.push(0xA3);
                            push_varint(&mut stream_a, diff);
                            pos = end_ts + 12;
                            continue;
                        }
                    }
                }
            } else if code == 11 {
                if let Some(end_t) = find_subslice(input, b"</title>", pos) {
                    let title = &input[pos..end_t];
                    let id = if let Some(&existing) = title_to_id.get(title) {
                        existing
                    } else {
                        let id = next_title_id;
                        next_title_id += 1;
                        title_to_id.insert(title, id);
                        push_varint(&mut stream_b, title.len() as u64);
                        stream_b.extend_from_slice(title);
                        id
                    };
                    stream_a.push(0xA2);
                    push_varint(&mut stream_a, id as u64);
                    pos = end_t + 8;
                    continue;
                }
            }
            continue;
        }

        if input[pos..].starts_with(b"[[") {
            if let Some(end_link) = find_subslice(input, b"]]", pos + 2) {
                let inner = &input[pos + 2..end_link];
                if inner.len() <= 256 && !inner.contains(&b'\n') {
                    let target = match inner.iter().position(|&b| b == b'|') {
                        Some(pipe) => &inner[..pipe],
                        None => inner,
                    };
                    if let Some(&id) = title_to_id.get(target) {
                        stream_c.push(0xFE);
                        push_varint(&mut stream_c, id as u64);
                        if let Some(pipe) = inner.iter().position(|&b| b == b'|') {
                            let alias = &inner[pipe + 1..];
                            stream_c.push(1);
                            push_varint(&mut stream_c, alias.len() as u64);
                            stream_c.extend_from_slice(alias);
                        } else {
                            stream_c.push(0);
                        }
                        pos = end_link + 2;
                        continue;
                    }
                }
            }
        }

        let b = input[pos];
        if b < 0x80 {
            stream_c.push(b);
        } else {
            stream_c.push(0xFF);
            stream_d.push(b);
        }
        pos += 1;
    }

    let est_total = 20 + stream_a.len() + stream_b.len() + stream_c.len() + stream_d.len();
    (est_total < input.len()).then_some([stream_a, stream_b, stream_c, stream_d])
}

fn omega_xml_reconstruct_streams(
    streams: &[Vec<u8>; 4],
    expected_len: usize,
) -> io::Result<Vec<u8>> {
    let [stream_a, stream_b, stream_c, stream_d] = streams;

    let mut titles: Vec<&[u8]> = Vec::new();
    let mut boff = 0usize;
    while boff < stream_b.len() {
        let tlen = read_varint(stream_b, &mut boff)? as usize;
        if boff + tlen > stream_b.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad title entry"));
        }
        titles.push(&stream_b[boff..boff + tlen]);
        boff += tlen;
    }

    let mut out = Vec::with_capacity(expected_len);
    let mut aoff = 0usize;
    let mut coff = 0usize;
    let mut doff = 0usize;
    let mut last_id = 0u64;
    let mut last_ts = 0u64;

    while out.len() < expected_len {
        if aoff < stream_a.len() {
            let code = stream_a[aoff];
            aoff += 1;
            if code == 0xA1 {
                let diff = read_varint(stream_a, &mut aoff)?;
                last_id = last_id.wrapping_add(diff);
                out.extend_from_slice(last_id.to_string().as_bytes());
                continue;
            } else if code == 0xA3 {
                let diff = read_varint(stream_a, &mut aoff)?;
                last_ts = last_ts.wrapping_add(diff);
                out.extend_from_slice(&format_iso_timestamp_epoch(last_ts));
                continue;
            } else if code == 0xA2 {
                let tid = read_varint(stream_a, &mut aoff)? as usize;
                let title = titles
                    .get(tid)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad title ID"))?;
                out.extend_from_slice(title);
                continue;
            } else if let Some(&(tag, _)) = XML_BOILERPLATE_TAGS.iter().find(|&&(_, c)| c == code) {
                out.extend_from_slice(tag);
                continue;
            }
        }
        if coff >= stream_c.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "XML stream C EOF"));
        }
        let b = stream_c[coff];
        coff += 1;
        if b == 0xFE {
            let tid = read_varint(stream_c, &mut coff)? as usize;
            let target = titles
                .get(tid)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad link target"))?;
            if coff >= stream_c.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad link flag"));
            }
            let has_alias = stream_c[coff] != 0;
            coff += 1;
            out.extend_from_slice(b"[[");
            out.extend_from_slice(target);
            if has_alias {
                let alen = read_varint(stream_c, &mut coff)? as usize;
                if coff + alen > stream_c.len() {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad link alias"));
                }
                out.push(b'|');
                out.extend_from_slice(&stream_c[coff..coff + alen]);
                coff += alen;
            }
            out.extend_from_slice(b"]]");
        } else if b == 0xFF {
            if doff >= stream_d.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "XML stream D EOF"));
            }
            out.push(stream_d[doff]);
            doff += 1;
        } else {
            out.push(b);
        }
    }

    if out.len() != expected_len {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "XML length mismatch"));
    }
    Ok(out)
}

// ============================================================================
// LAYER 2: SEMANTIC VECTOR-QUANTIZED MORPHOLOGICAL WRT
// ============================================================================

#[inline]
fn is_vq_word_start(b: u8) -> bool {
    b.is_ascii_alphanumeric() || matches!(b, b'_' | b'<' | b'/' | b'[' | b']')
}

#[inline]
fn is_vq_word_cont(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(b, b'_' | b'>' | b'=' | b':' | b'-' | b'/' | b'[' | b']' | b' ')
}

#[inline]
fn simhash_token_cluster(tok: &[u8], freq: u32) -> u64 {
    let left_cls = if tok.is_empty() { 0u32 } else { (tok[0] >> 4) as u32 };
    let right_cls = if tok.is_empty() {
        0u32
    } else {
        (tok[tok.len() - 1] >> 4) as u32
    };
    let mut mask = 0u32;
    for &b in tok {
        mask |= 1u32 << (b & 31);
    }
    let sig = (left_cls << 24) ^ (right_cls << 18) ^ ((tok.len() as u32) << 10) ^ mask;
    ((sig as u64) << 32) | (u32::MAX - freq) as u64
}

fn vq_wrt_encode(input: &[u8]) -> Option<Vec<u8>> {
    if input.len() < 1024 {
        return None;
    }
    let sample = &input[..input.len().min(1024 * 1024)];
    let mut freq: HashMap<&[u8], u32> = HashMap::with_capacity(65_536);
    let mut i = 0usize;
    while i + VQ_MIN_LEN <= sample.len() {
        if is_vq_word_start(sample[i]) {
            let start = i;
            i += 1;
            let limit = (start + VQ_MAX_LEN).min(sample.len());
            while i < limit && is_vq_word_cont(sample[i]) {
                if sample[i] == b' ' && i - start >= 2 {
                    i += 1;
                    break;
                }
                i += 1;
            }
            if i - start >= VQ_MIN_LEN {
                let tok = &sample[start..i];
                if freq.len() < 131_072 || freq.contains_key(tok) {
                    *freq.entry(tok).or_insert(0) += 1;
                }
            }
        } else {
            i += 1;
        }
    }

    let mut candidates: Vec<(isize, u32, &[u8])> = freq
        .into_iter()
        .filter_map(|(tok, cnt)| {
            let gain = (cnt as isize) * ((tok.len() as isize) - 2) - ((tok.len() as isize) + 1);
            (cnt >= 3 && gain > 4).then_some((gain, cnt, tok))
        })
        .collect();
    candidates.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.2.len().cmp(&a.2.len())));
    candidates.truncate(VQ_MAX_TOKENS);
    if candidates.len() < 8 {
        return None;
    }

    let mut clustered: Vec<(u64, &[u8])> = candidates
        .iter()
        .map(|&(_, cnt, tok)| (simhash_token_cluster(tok, cnt), tok))
        .collect();
    clustered.sort_unstable_by_key(|&(key, _)| key);

    let mut lookup: HashMap<&[u8], u16> = HashMap::with_capacity(clustered.len() * 2);
    for (idx, &(_, tok)) in clustered.iter().enumerate() {
        lookup.insert(tok, idx as u16);
    }

    let tier2_limit = VQ_TIER1_COUNT + VQ_TIER2_COUNT;
    let mut body = Vec::with_capacity(input.len());
    let mut pos = 0usize;
    let mut savings_est: isize = 0;
    while pos < input.len() {
        let b = input[pos];
        if b >= 0x80 {
            body.push(VQ_ESC_BYTE);
            body.push(b);
            savings_est -= 1;
            pos += 1;
            continue;
        }
        if is_vq_word_start(b) && pos + VQ_MIN_LEN <= input.len() {
            let mut end = pos + 1;
            let limit = (pos + VQ_MAX_LEN).min(input.len());
            while end < limit && is_vq_word_cont(input[end]) {
                if input[end] == b' ' && end - pos >= 2 {
                    end += 1;
                    break;
                }
                end += 1;
            }
            let mut cur_end = end;
            let mut matched = None;
            while cur_end >= pos + VQ_MIN_LEN {
                if let Some(&id) = lookup.get(&input[pos..cur_end]) {
                    matched = Some((id as usize, cur_end - pos));
                    break;
                }
                cur_end -= 1;
            }
            if let Some((id_u, mlen)) = matched {
                if id_u < VQ_TIER1_COUNT {
                    body.push(VQ_TIER1_BASE + (id_u as u8));
                    savings_est += (mlen as isize) - 1;
                } else if id_u < tier2_limit {
                    let t2 = id_u - VQ_TIER1_COUNT;
                    body.push(VQ_TIER2_BASE + ((t2 >> 8) as u8));
                    body.push((t2 & 0xFF) as u8);
                    savings_est += (mlen as isize) - 2;
                } else {
                    let t3 = id_u - tier2_limit;
                    body.push(VQ_TIER3_BASE);
                    body.push(((t3 >> 8) & 0xFF) as u8);
                    body.push((t3 & 0xFF) as u8);
                    savings_est += (mlen as isize) - 3;
                }
                pos += mlen;
                continue;
            }
        }
        body.push(b);
        pos += 1;
    }

    if savings_est <= 256 {
        return None;
    }

    let mut out = Vec::with_capacity(6 + clustered.len() * 10 + body.len());
    out.extend_from_slice(&(clustered.len() as u16).to_le_bytes());
    for &(_, tok) in &clustered {
        out.push(tok.len() as u8);
        out.extend_from_slice(tok);
    }
    out.extend_from_slice(&(body.len() as u32).to_le_bytes());
    out.extend_from_slice(&body);
    (out.len() < input.len()).then_some(out)
}

fn vq_wrt_decode(data: &[u8], expected_len: usize) -> io::Result<Vec<u8>> {
    if data.len() < 2 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Empty VQ-WRT"));
    }
    let count = u16::from_le_bytes([data[0], data[1]]) as usize;
    let mut off = 2usize;
    let mut dict: Vec<&[u8]> = Vec::with_capacity(count);
    for _ in 0..count {
        if off >= data.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated VQ dict"));
        }
        let len = data[off] as usize;
        off += 1;
        if off + len > data.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated VQ tok"));
        }
        dict.push(&data[off..off + len]);
        off += len;
    }
    if off + 4 > data.len() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated VQ len"));
    }
    let body_len = u32::from_le_bytes([data[off], data[off + 1], data[off + 2], data[off + 3]]) as usize;
    off += 4;
    if off + body_len > data.len() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated VQ body"));
    }
    let body = &data[off..off + body_len];
    let tier2_limit = VQ_TIER1_COUNT + VQ_TIER2_COUNT;
    let mut out = Vec::with_capacity(expected_len);
    let mut i = 0usize;
    while i < body.len() {
        let b = body[i];
        if b < 0x80 {
            out.push(b);
            i += 1;
        } else if b == VQ_ESC_BYTE {
            i += 1;
            if i >= body.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated VQ esc"));
            }
            out.push(body[i]);
            i += 1;
        } else if b < VQ_TIER2_BASE {
            let idx = (b - VQ_TIER1_BASE) as usize;
            out.extend_from_slice(
                dict.get(idx)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad VQ tier1"))?,
            );
            i += 1;
        } else if b < VQ_TIER3_BASE {
            let hi = (b - VQ_TIER2_BASE) as usize;
            i += 1;
            if i >= body.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated VQ tier2"));
            }
            let idx = VQ_TIER1_COUNT + (hi << 8) + (body[i] as usize);
            out.extend_from_slice(
                dict.get(idx)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad VQ tier2"))?,
            );
            i += 1;
        } else if b == VQ_TIER3_BASE {
            if i + 2 >= body.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated VQ tier3"));
            }
            let idx = tier2_limit + ((body[i + 1] as usize) << 8) + (body[i + 2] as usize);
            out.extend_from_slice(
                dict.get(idx)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad VQ tier3"))?,
            );
            i += 3;
        } else {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Reserved VQ byte"));
        }
    }
    if out.len() != expected_len {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "VQ length mismatch"));
    }
    Ok(out)
}

// ============================================================================
// LAYER 3: SA-IS LINEAR-TIME SUFFIX ARRAY BWT + MTF + BIJECTIVE ZERO-RLE
// ============================================================================

fn induce_sa_sais(
    s: &[u32],
    alpha: usize,
    is_s: &[bool],
    lms_positions: &[usize],
    sa: &mut [isize],
) {
    let n = s.len();
    let mut bucket_cnt = vec![0usize; alpha];
    for &ch in s {
        bucket_cnt[ch as usize] += 1;
    }

    let mut tails = vec![0usize; alpha];
    let mut acc = 0usize;
    for i in 0..alpha {
        acc += bucket_cnt[i];
        tails[i] = acc;
    }

    sa.fill(-1);
    let mut cur_tails = tails.clone();
    for &pos in lms_positions.iter().rev() {
        let ch = s[pos] as usize;
        cur_tails[ch] -= 1;
        sa[cur_tails[ch]] = pos as isize;
    }

    let mut heads = vec![0usize; alpha];
    acc = 0usize;
    for i in 0..alpha {
        heads[i] = acc;
        acc += bucket_cnt[i];
    }
    for i in 0..n {
        let p = sa[i];
        if p > 0 {
            let j = (p as usize) - 1;
            if !is_s[j] {
                let ch = s[j] as usize;
                sa[heads[ch]] = j as isize;
                heads[ch] += 1;
            }
        }
    }

    cur_tails = tails;
    for i in (0..n).rev() {
        let p = sa[i];
        if p > 0 {
            let j = (p as usize) - 1;
            if is_s[j] {
                let ch = s[j] as usize;
                cur_tails[ch] -= 1;
                sa[cur_tails[ch]] = j as isize;
            }
        }
    }
}

fn sais_u32(s: &[u32], alpha: usize) -> Vec<usize> {
    let n = s.len();
    if n == 0 {
        return Vec::new();
    }
    if n == 1 {
        return vec![0];
    }
    if n <= 64 {
        let mut sa: Vec<usize> = (0..n).collect();
        sa.sort_unstable_by(|&a, &b| s[a..].cmp(&s[b..]));
        return sa;
    }

    let mut is_s = vec![false; n];
    is_s[n - 1] = true;
    for i in (0..n - 1).rev() {
        is_s[i] = s[i] < s[i + 1] || (s[i] == s[i + 1] && is_s[i + 1]);
    }

    let mut is_lms = vec![false; n];
    let mut lms_pos = Vec::new();
    for i in 1..n {
        if is_s[i] && !is_s[i - 1] {
            is_lms[i] = true;
            lms_pos.push(i);
        }
    }

    let mut sa = vec![-1isize; n];
    induce_sa_sais(s, alpha, &is_s, &lms_pos, &mut sa);

    let mut name = vec![-1isize; n];
    let mut prev_lms: Option<usize> = None;
    let mut cur_name = 0isize;
    for &p in &sa {
        let pos = p as usize;
        if is_lms[pos] {
            if let Some(prev) = prev_lms {
                let mut diff = false;
                let mut d = 0usize;
                loop {
                    let a = pos + d;
                    let b = prev + d;
                    if a >= n || b >= n || s[a] != s[b] || is_lms[a] != is_lms[b] {
                        diff = true;
                        break;
                    }
                    if d > 0 && (is_lms[a] || is_lms[b]) {
                        break;
                    }
                    d += 1;
                }
                if diff {
                    cur_name += 1;
                }
            }
            name[pos] = cur_name;
            prev_lms = Some(pos);
        }
    }

    let m = lms_pos.len();
    let mut s1 = Vec::with_capacity(m);
    for &pos in &lms_pos {
        s1.push(name[pos] as u32);
    }

    let sa1 = if (cur_name as usize) + 1 == m {
        let mut r = vec![0usize; m];
        for (i, &v) in s1.iter().enumerate() {
            r[v as usize] = i;
        }
        r
    } else {
        sais_u32(&s1, (cur_name as usize) + 1)
    };

    let mut ordered_lms = Vec::with_capacity(m);
    for &idx in &sa1 {
        ordered_lms.push(lms_pos[idx]);
    }

    induce_sa_sais(s, alpha, &is_s, &ordered_lms, &mut sa);
    sa.into_iter().map(|x| x as usize).collect()
}

fn build_sentinel_sa(input: &[u8]) -> Vec<usize> {
    let n = input.len();
    let mut s = Vec::with_capacity(n + 1);
    for &b in input {
        s.push((b as u32) + 1);
    }
    s.push(0);
    sais_u32(&s, 257)
}

fn bwt_encode(input: &[u8]) -> (Vec<u8>, u32) {
    if input.len() <= 1 {
        return (input.to_vec(), 0);
    }
    let sa = build_sentinel_sa(input);
    let mut out = Vec::with_capacity(input.len());
    let mut primary_idx = 0u32;
    for (row, &pos) in sa.iter().enumerate() {
        if pos == 0 {
            primary_idx = row as u32;
        } else {
            out.push(input[pos - 1]);
        }
    }
    (out, primary_idx)
}

fn bwt_decode(last_col: &[u8], primary_idx: u32) -> io::Result<Vec<u8>> {
    let n = last_col.len();
    if n <= 1 {
        return Ok(last_col.to_vec());
    }
    let p_idx = primary_idx as usize;
    if p_idx > n {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad BWT primary"));
    }
    let mut counts = [0usize; 256];
    for &b in last_col {
        counts[b as usize] += 1;
    }
    let mut starts = [0usize; 256];
    let mut sum = 1usize;
    for i in 0..256 {
        starts[i] = sum;
        sum += counts[i];
    }
    let mut occ = starts;
    let mut lf = vec![0usize; n + 1];
    let mut l_pos = 0usize;
    for row in 0..=n {
        if row == p_idx {
            lf[row] = 0;
        } else {
            let b = last_col[l_pos] as usize;
            lf[row] = occ[b];
            occ[b] += 1;
            l_pos += 1;
        }
    }
    let mut out = vec![0u8; n];
    let mut cur = 0usize;
    for i in (0..n).rev() {
        if cur == p_idx {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "BWT cycle"));
        }
        out[i] = last_col[if cur < p_idx { cur } else { cur - 1 }];
        cur = lf[cur];
    }
    Ok(out)
}

fn mtf_rle0_encode(input: &[u8]) -> Vec<u16> {
    let mut table: [u8; 256] = std::array::from_fn(|i| i as u8);
    let mut out = Vec::with_capacity(input.len() / 2 + 16);
    let mut zero_run = 0usize;
    let flush = |run: &mut usize, dst: &mut Vec<u16>| {
        let mut r = *run;
        while r > 0 {
            if (r & 1) == 1 {
                dst.push(0);
                r = (r - 1) >> 1;
            } else {
                dst.push(1);
                r = (r - 2) >> 1;
            }
        }
        *run = 0;
    };
    for &b in input {
        let idx = table.iter().position(|&x| x == b).unwrap();
        if idx > 0 {
            table.copy_within(0..idx, 1);
            table[0] = b;
            if zero_run > 0 {
                flush(&mut zero_run, &mut out);
            }
            out.push((idx as u16) + 1);
        } else {
            zero_run += 1;
        }
    }
    if zero_run > 0 {
        flush(&mut zero_run, &mut out);
    }
    out
}

fn mtf_rle0_decode(symbols: &[u16], expected_len: usize) -> io::Result<Vec<u8>> {
    let mut table: [u8; 256] = std::array::from_fn(|i| i as u8);
    let mut out = Vec::with_capacity(expected_len);
    let mut i = 0usize;
    while i < symbols.len() {
        let s = symbols[i];
        if s == 0 || s == 1 {
            let (mut run, mut p) = (0usize, 1usize);
            while i < symbols.len() && (symbols[i] == 0 || symbols[i] == 1) {
                run = run
                    .checked_add(if symbols[i] == 0 { p } else { p * 2 })
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "RLE0 overflow"))?;
                p = p.saturating_mul(2);
                i += 1;
            }
            if out.len() + run > expected_len {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "RLE0 overrun"));
            }
            out.resize(out.len() + run, table[0]);
        } else if (2..=256).contains(&s) {
            let idx = (s - 1) as usize;
            let b = table[idx];
            table.copy_within(0..idx, 1);
            table[0] = b;
            out.push(b);
            i += 1;
        } else {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad MTF symbol"));
        }
    }
    if out.len() != expected_len {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "MTF length mismatch"));
    }
    Ok(out)
}

// ============================================================================
// LAYER 4: INT8 LUT ORDER-1 CONTEXT MIXER + 8-TABLE 32-BIT rANS CODER
// ============================================================================

#[derive(Clone, Copy)]
struct RansSymbol {
    start: u32,
    freq: u32,
}

struct RansEncoder {
    state: u32,
    out: Vec<u8>,
}

impl RansEncoder {
    fn new(cap: usize) -> Self {
        Self {
            state: RANS_L,
            out: Vec::with_capacity(cap),
        }
    }
    #[inline]
    fn encode(&mut self, start: u32, freq: u32) {
        let x_max = ((RANS_L >> RANS_SCALE_BITS) << 8) * freq;
        while self.state >= x_max {
            self.out.push((self.state & 0xFF) as u8);
            self.state >>= 8;
        }
        self.state = (self.state / freq) * RANS_SCALE + (self.state % freq) + start;
    }
    fn finish(mut self) -> Vec<u8> {
        self.out.reverse();
        let mut buf = Vec::with_capacity(4 + self.out.len());
        buf.extend_from_slice(&self.state.to_le_bytes());
        buf.extend_from_slice(&self.out);
        buf
    }
}

fn rans_decode_stream<F>(payload: &[u8], count: usize, mut decode_one: F) -> io::Result<Vec<u8>>
where
    F: FnMut(u32) -> (u8, RansSymbol),
{
    if payload.len() < 4 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Short rANS"));
    }
    let mut state = u32::from_le_bytes([payload[0], payload[1], payload[2], payload[3]]);
    let stream = &payload[4..];
    let (mut pos, mut out) = (0usize, Vec::with_capacity(count));
    for _ in 0..count {
        let cum = state & (RANS_SCALE - 1);
        let (sym, s) = decode_one(cum);
        out.push(sym);
        state = s.freq * (state >> RANS_SCALE_BITS) + cum - s.start;
        while state < RANS_L {
            let b = if pos < stream.len() {
                let v = stream[pos];
                pos += 1;
                v
            } else {
                0
            };
            state = (state << 8) | (b as u32);
        }
    }
    Ok(out)
}

fn normalize_freqs_u16(counts: &[u64], alpha_size: usize) -> Vec<u32> {
    let mut freqs = vec![1u32; alpha_size];
    let total: u64 = counts[..alpha_size].iter().sum();
    if total == 0 || (alpha_size as u32) >= RANS_SCALE {
        freqs.fill((RANS_SCALE / (alpha_size as u32).max(1)).max(1));
        return freqs;
    }
    let avail = (RANS_SCALE - (alpha_size as u32)) as u128;
    let mut sum = 0u32;
    for i in 0..alpha_size {
        let f = (((counts[i] as u128) * avail) / (total as u128)) as u32 + 1;
        freqs[i] = f;
        sum += f;
    }
    while sum < RANS_SCALE {
        let best = (0..alpha_size).max_by_key(|&i| counts[i]).unwrap();
        freqs[best] += 1;
        sum += 1;
    }
    while sum > RANS_SCALE {
        let best = (0..alpha_size).max_by_key(|&i| freqs[i]).unwrap();
        if freqs[best] > 1 {
            freqs[best] -= 1;
            sum -= 1;
        } else {
            break;
        }
    }
    freqs
}

fn build_cdf_vec(freqs: &[u32]) -> Vec<u32> {
    let mut cdf = Vec::with_capacity(freqs.len() + 1);
    let mut acc = 0u32;
    for &f in freqs {
        cdf.push(acc);
        acc += f;
    }
    cdf.push(acc);
    cdf
}

struct Int8Order1Mixer {
    lut: Vec<i8>,
}

impl Int8Order1Mixer {
    fn new(num_tables: usize) -> Self {
        Self {
            lut: vec![16i8; 256 * num_tables],
        }
    }
    #[inline]
    fn update(&mut self, prev_sym: u8, chosen_table: usize, num_tables: usize) {
        let base = (prev_sym as usize) * num_tables;
        for t in 0..num_tables {
            let w = self.lut[base + t] as i16;
            let next_w = if t == chosen_table {
                (w + 4).min(127)
            } else {
                (w - 1).max(-128)
            };
            self.lut[base + t] = next_w as i8;
        }
    }
    #[inline]
    fn best_table(&self, prev_sym: u8, num_tables: usize, subblock_costs: &[f32]) -> usize {
        let base = (prev_sym as usize) * num_tables;
        let mut best_t = 0usize;
        let mut best_score = f32::INFINITY;
        for t in 0..num_tables {
            let bias = (self.lut[base + t] as f32) * 0.05;
            let score = subblock_costs[t] - bias;
            if score < best_score {
                best_score = score;
                best_t = t;
            }
        }
        best_t
    }
}

fn multi_table_rans_encode_with_max(symbols: &[u16], max_tables: usize) -> Vec<u8> {
    if symbols.is_empty() {
        return Vec::new();
    }
    let num_subblocks = (symbols.len() + MT_SUBBLOCK_SIZE - 1) / MT_SUBBLOCK_SIZE;
    let num_tables = max_tables.min(num_subblocks.max(1));
    let mut table_counts = vec![vec![0u64; MT_ALPHABET_SIZE]; num_tables];
    let mut selectors = vec![0u8; num_subblocks];
    for (sb, sel) in selectors.iter_mut().enumerate() {
        let t = (sb * num_tables) / num_subblocks;
        *sel = t as u8;
        let (s, e) = (
            sb * MT_SUBBLOCK_SIZE,
            ((sb + 1) * MT_SUBBLOCK_SIZE).min(symbols.len()),
        );
        for &sym in &symbols[s..e] {
            table_counts[t][sym as usize] += 1;
        }
    }
    let mut table_freqs: Vec<Vec<u32>> = table_counts
        .iter()
        .map(|c| normalize_freqs_u16(c, MT_ALPHABET_SIZE))
        .collect();
    let mut mixer = Int8Order1Mixer::new(num_tables);
    for _ in 0..3 {
        let costs: Vec<Vec<f32>> = table_freqs
            .iter()
            .map(|f| {
                f.iter()
                    .map(|&v| -((v as f32) / (RANS_SCALE as f32)).log2())
                    .collect()
            })
            .collect();
        let mut new_counts = vec![vec![0u64; MT_ALPHABET_SIZE]; num_tables];
        let mut prev_sym = 0u8;
        for (sb, sel) in selectors.iter_mut().enumerate() {
            let (s, e) = (
                sb * MT_SUBBLOCK_SIZE,
                ((sb + 1) * MT_SUBBLOCK_SIZE).min(symbols.len()),
            );
            let subblock_costs: Vec<f32> = (0..num_tables)
                .map(|t| symbols[s..e].iter().map(|&sym| costs[t][sym as usize]).sum())
                .collect();
            let best_t = mixer.best_table(prev_sym, num_tables, &subblock_costs);
            *sel = best_t as u8;
            for &sym in &symbols[s..e] {
                new_counts[best_t][sym as usize] += 1;
            }
            if e > s {
                prev_sym = (symbols[e - 1] & 0xFF) as u8;
            }
            mixer.update(prev_sym
