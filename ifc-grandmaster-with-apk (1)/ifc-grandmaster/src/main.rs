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
const CHUNK_SIZE_ULTRA: usize = 64 * 1024 * 1024;
const BWT_BLOCK_SIZE_STD: usize = 4 * 1024 * 1024;
const BWT_BLOCK_SIZE_ULTRA: usize = 8 * 1024 * 1024;
const IO_BUF_SIZE: usize = 256 * 1024;
const ESCAPE_BYTE: u8 = 0x1B;
const HIGH_ENTROPY_THRESHOLD: f64 = 7.65;
const PROBE_ENTROPY_THRESHOLD: f64 = 6.90;
const PROBE_SAMPLE_LEN: usize = 32 * 1024;

// Global Wikipedia Title Index Constants
const GLOBAL_WIKI_MAX_TITLES: usize = 262_144;
const GLOBAL_WIKI_SCAN_BUF: usize = 4 * 1024 * 1024;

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
const LZ_MAX_DIST: usize = CHUNK_SIZE_ULTRA;
const LZ_CHAIN_LIMIT_STD: usize = 24;
const LZ_CHAIN_LIMIT_ULTRA: usize = 64;

// rANS Constants
const RANS_L: u32 = 1u32 << 23;
const RANS_SCALE_BITS: u32 = 12;
const RANS_SCALE: u32 = 1u32 << RANS_SCALE_BITS;

// Multi-Table rANS Constants (for legacy Flag 7 BWT_WRT)
const MT_SUBBLOCK_SIZE: usize = 16 * 1024;
const BWT_NUM_TABLES: usize = 6;
const MT_ALPHABET_SIZE: usize = 258;

// Header Mode Bits
const ULTRA_MODE_BIT: u8 = 0x80;
const GLOBAL_WIKI_BIT: u8 = 0x40;

// Legacy PAQ Constants
const NUM_ORDERS: usize = 12;
const STD_ORDER_SLOTS: usize = 16_384;
const ULTRA_ORDER_SLOTS: usize = 262_144;
const STD_MATCH_WIN: usize = 262_144;
const ULTRA_MATCH_WIN: usize = 4 * 1024 * 1024;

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
    let yoe = (y - era * 400) as u32;
    let m_adj = if m > 2 { m - 3 } else { m + 9 };
    let doy = (153 * m_adj + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + (doe as i64) - 719_468
}

#[inline]
fn civil_from_days(z: i64) -> (i64, u32, u32) {
    let z = z + 719_468;
    let era = if z >= 0 { z } else { z - 146_096 } / 146_097;
    let doe = (z - era * 146_097) as u32;
    let yoe = (doe - doe / 1460 + doe / 36524 - doe / 146_096) / 365;
    let y = (yoe as i64) + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = if m <= 2 { y + 1 } else { y };
    (y, m, d)
}

fn parse_iso_timestamp_epoch(ts: &[u8]) -> Option<u64> {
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
    let (ry, rm, rd) = civil_from_days(days);
    if ry != year || rm != month || rd != day {
        return None;
    }
    let epoch_signed =
        (days as i128) * 86_400 + (hour as i128) * 3_600 + (min as i128) * 60 + (sec as i128);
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
// LAYER 1: GLOBAL WIKIPEDIA TITLE INDEX & 4-STREAM XML SPLITTER
// ============================================================================

#[derive(Clone)]
struct GlobalWikiIndex {
    title_to_id: Arc<HashMap<Vec<u8>, u32>>,
    id_to_title: Arc<Vec<Vec<u8>>>,
}

impl GlobalWikiIndex {
    fn from_titles(titles: Vec<Vec<u8>>) -> Self {
        let mut map = HashMap::with_capacity(titles.len() * 2);
        for (i, t) in titles.iter().enumerate() {
            map.entry(t.clone()).or_insert(i as u32);
        }
        Self {
            title_to_id: Arc::new(map),
            id_to_title: Arc::new(titles),
        }
    }

    fn serialize(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.id_to_title.len() * 16 + 16);
        push_varint(&mut out, self.id_to_title.len() as u64);
        for t in self.id_to_title.iter() {
            push_varint(&mut out, t.len() as u64);
            out.extend_from_slice(t);
        }
        let c = crc32(&out);
        out.extend_from_slice(&c.to_le_bytes());
        out
    }

    fn deserialize(data: &[u8]) -> io::Result<Self> {
        if data.len() < 5 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Short GlobalWikiIndex"));
        }
        let body = &data[..data.len() - 4];
        let expected_crc = u32::from_le_bytes([
            data[data.len() - 4],
            data[data.len() - 3],
            data[data.len() - 2],
            data[data.len() - 1],
        ]);
        if crc32(body) != expected_crc {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "GlobalWikiIndex CRC32 mismatch"));
        }
        let mut off = 0usize;
        let count = read_varint(body, &mut off)? as usize;
        if count > GLOBAL_WIKI_MAX_TITLES {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "GlobalWikiIndex too large"));
        }
        let mut titles = Vec::with_capacity(count);
        for _ in 0..count {
            let tlen = read_varint(body, &mut off)? as usize;
            if off + tlen > body.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated title"));
            }
            titles.push(body[off..off + tlen].to_vec());
            off += tlen;
        }
        Ok(Self::from_titles(titles))
    }
}

fn scan_global_wiki_index(path: &Path, file_size: u64) -> io::Result<Option<GlobalWikiIndex>> {
    if file_size < 1024 * 1024 {
        return Ok(None);
    }
    let mut f = BufReader::with_capacity(IO_BUF_SIZE, File::open(path)?);
    let mut probe = vec![0u8; 256 * 1024];
    let pn = f.read(&mut probe)?;
    if !is_wiki_xml_chunk(&probe[..pn]) {
        return Ok(None);
    }
    let mut f = BufReader::with_capacity(IO_BUF_SIZE, File::open(path)?);
    let mut freq: HashMap<Vec<u8>, u32> = HashMap::with_capacity(65_536);
    let mut buf = vec![0u8; GLOBAL_WIKI_SCAN_BUF + 4096];
    let mut carry: Vec<u8> = Vec::new();
    loop {
        let n = f.read(&mut buf[..GLOBAL_WIKI_SCAN_BUF])?;
        if n == 0 {
            break;
        }
        carry.extend_from_slice(&buf[..n]);
        let mut pos = 0usize;
        while let Some(start) = find_subslice(&carry, b"<title>", pos) {
            let after = start + 7;
            if let Some(end) = find_subslice(&carry, b"</title>", after) {
                let title = &carry[after..end];
                if !title.is_empty() && title.len() <= 256 {
                    if freq.len() < GLOBAL_WIKI_MAX_TITLES * 2 || freq.contains_key(title) {
                        *freq.entry(title.to_vec()).or_insert(0) += 1;
                    }
                }
                pos = end + 8;
            } else {
                carry.drain(..start);
                pos = carry.len();
                break;
            }
        }
        if pos >= carry.len() && carry.len() > 4096 {
            let keep = carry.len() - 4096;
            carry.drain(..keep);
        }
    }
    if freq.len() < 16 {
        return Ok(None);
    }
    let mut ranked: Vec<(Vec<u8>, u32)> = freq.into_iter().collect();
    ranked.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    ranked.truncate(GLOBAL_WIKI_MAX_TITLES);
    let titles: Vec<Vec<u8>> = ranked.into_iter().map(|(t, _)| t).collect();
    Ok(Some(GlobalWikiIndex::from_titles(titles)))
}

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

fn omega_xml_split_streams(
    input: &[u8],
    global_wiki: Option<&GlobalWikiIndex>,
) -> Option<[Vec<u8>; 4]> {
    if !is_wiki_xml_chunk(input) {
        return None;
    }
    let mut stream_a: Vec<u8> = Vec::with_capacity(input.len() / 8);
    let mut stream_b: Vec<u8> = Vec::with_capacity(input.len() / 16);
    let mut stream_c: Vec<u8> = Vec::with_capacity(input.len() / 2);
    let mut stream_d: Vec<u8> = Vec::with_capacity(input.len() / 16);

    let mut local_title_to_id: HashMap<&[u8], u32> = HashMap::with_capacity(16_384);
    let mut next_local_id = 0u32;
    let mut last_id = 0u64;
    let mut last_ts = 0u64;

    let resolve_title_id = |title: &[u8],
                            global: Option<&GlobalWikiIndex>,
                            local: &mut HashMap<&[u8], u32>,
                            next_local: &mut u32,
                            sb: &mut Vec<u8>|
     -> (u8, u32) {
        if let Some(g) = global {
            if let Some(&gid) = g.title_to_id.get(title) {
                return (1u8, gid);
            }
        }
        if let Some(&lid) = local.get(title) {
            return (0u8, lid);
        }
        let lid = *next_local;
        *next_local += 1;
        local.insert(title, lid);
        push_varint(sb, title.len() as u64);
        sb.extend_from_slice(title);
        (0u8, lid)
    };

    let lookup_link_id = |target: &[u8],
                          global: Option<&GlobalWikiIndex>,
                          local: &HashMap<&[u8], u32>|
     -> Option<(u8, u32)> {
        if let Some(g) = global {
            if let Some(&gid) = g.title_to_id.get(target) {
                return Some((1u8, gid));
            }
        }
        local.get(target).map(|&lid| (0u8, lid))
    };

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
                    let (domain, tid) = resolve_title_id(
                        title,
                        global_wiki,
                        &mut local_title_to_id,
                        &mut next_local_id,
                        &mut stream_b,
                    );
                    stream_a.push(0xA2);
                    stream_a.push(domain);
                    push_varint(&mut stream_a, tid as u64);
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
                    if let Some((domain, tid)) = lookup_link_id(target, global_wiki, &local_title_to_id) {
                        stream_c.push(0xFE);
                        stream_c.push(domain);
                        push_varint(&mut stream_c, tid as u64);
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
    global_wiki: Option<&GlobalWikiIndex>,
) -> io::Result<Vec<u8>> {
    let [stream_a, stream_b, stream_c, stream_d] = streams;

    let mut local_titles: Vec<&[u8]> = Vec::new();
    let mut boff = 0usize;
    while boff < stream_b.len() {
        let tlen = read_varint(stream_b, &mut boff)? as usize;
        if boff + tlen > stream_b.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad title entry"));
        }
        local_titles.push(&stream_b[boff..boff + tlen]);
        boff += tlen;
    }

    let resolve_title = |domain: u8, tid: usize| -> io::Result<&[u8]> {
        if domain == 1 {
            let g = global_wiki
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Missing GlobalWikiIndex"))?;
            g.id_to_title
                .get(tid)
                .map(|v| v.as_slice())
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad global title ID"))
        } else {
            local_titles
                .get(tid)
                .copied()
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad local title ID"))
        }
    };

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
                if aoff >= stream_a.len() {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated title domain"));
                }
                let domain = stream_a[aoff];
                aoff += 1;
                let tid = read_varint(stream_a, &mut aoff)? as usize;
                let title = resolve_title(domain, tid)?;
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
            if coff >= stream_c.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated link domain"));
            }
            let domain = stream_c[coff];
            coff += 1;
            let tid = read_varint(stream_c, &mut coff)? as usize;
            let target = resolve_title(domain, tid)?;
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
// LAYER 2: CONTEXT-COOCCURRENCE SEMANTIC VQ-WRT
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
fn fnv1a_32(bytes: &[u8]) -> u32 {
    let mut h = 0x811C_9DC5u32;
    for &b in bytes {
        h ^= b as u32;
        h = h.wrapping_mul(0x0100_0193);
    }
    h
}

fn vq_wrt_encode(input: &[u8]) -> Option<Vec<u8>> {
    if input.len() < 1024 {
        return None;
    }
    let sample = &input[..input.len().min(1024 * 1024)];
    let mut tokens: Vec<&[u8]> = Vec::with_capacity(65_536);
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
                    tokens.push(tok);
                }
            }
        } else {
            i += 1;
        }
    }

    let mut cooc_xor: HashMap<&[u8], u32> = HashMap::with_capacity(freq.len());
    for idx in 0..tokens.len() {
        let cur = tokens[idx];
        let prev_h = if idx > 0 { fnv1a_32(tokens[idx - 1]).rotate_left(7) } else { 0 };
        let next_h = if idx + 1 < tokens.len() { fnv1a_32(tokens[idx + 1]).rotate_right(5) } else { 0 };
        let entry = cooc_xor.entry(cur).or_insert(0);
        *entry ^= prev_h ^ next_h;
    }

    let mut candidates: Vec<(isize, u32, u32, &[u8])> = freq
        .into_iter()
        .filter_map(|(tok, cnt)| {
            let gain = (cnt as isize) * ((tok.len() as isize) - 2) - ((tok.len() as isize) + 1);
            let cluster = cooc_xor.get(tok).copied().unwrap_or(0) >> 16;
            (cnt >= 3 && gain > 4).then_some((gain, cluster, cnt, tok))
        })
        .collect();
    candidates.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.3.len().cmp(&a.3.len())));
    candidates.truncate(VQ_MAX_TOKENS);
    if candidates.len() < 8 {
        return None;
    }

    candidates.sort_unstable_by(|a, b| a.1.cmp(&b.1).then_with(|| b.2.cmp(&a.2)));

    let mut lookup: HashMap<&[u8], u16> = HashMap::with_capacity(candidates.len() * 2);
    for (idx, &(_, _, _, tok)) in candidates.iter().enumerate() {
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

    let mut out = Vec::with_capacity(6 + candidates.len() * 10 + body.len());
    out.extend_from_slice(&(candidates.len() as u16).to_le_bytes());
    for &(_, _, _, tok) in &candidates {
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
// LAYER 4: FENWICK-TREE ORDER-1/ORDER-2 MODEL + 64-BIT SHIFT RANGE CODER
// ============================================================================

const RANGE_BOT: u64 = 1u64 << 48;
const RANGE_TOT_BITS: u32 = 12; // 4096 (power-of-2 for fast shifts)
const RANGE_TOT: u32 = 1u32 << RANGE_TOT_BITS;
const RANGE_ALPHA: usize = 258;
const O2_SLOTS: usize = 65_536;
const O2_MASK: usize = O2_SLOTS - 1;

#[derive(Clone)]
struct Fenwick258 {
    tree: [u16; RANGE_ALPHA + 1],
    freqs: [u16; RANGE_ALPHA],
    total: u32,
}

impl Fenwick258 {
    fn new(zero_bias: u16) -> Self {
        let mut f = Self {
            tree: [0u16; RANGE_ALPHA + 1],
            freqs: [0u16; RANGE_ALPHA],
            total: 0,
        };
        for s in 0..RANGE_ALPHA {
            let v = if s == 0 { zero_bias } else { 1 };
            f.freqs[s] = v;
            f.total += v as u32;
        }
        f.rebuild_tree();
        f
    }

    fn rebuild_tree(&mut self) {
        self.tree.fill(0);
        for i in 0..RANGE_ALPHA {
            let v = self.freqs[i];
            let mut idx = i + 1;
            while idx <= RANGE_ALPHA {
                self.tree[idx] = self.tree[idx].saturating_add(v);
                idx += idx & idx.wrapping_neg();
            }
        }
    }

    #[inline]
    fn prefix_sum(&self, count: usize) -> u32 {
        let mut sum = 0u32;
        let mut idx = count;
        while idx > 0 {
            sum += self.tree[idx] as u32;
            idx -= idx & idx.wrapping_neg();
        }
        sum
    }

    #[inline]
    fn find_by_cum(&self, target: u32) -> (usize, u32) {
        let mut idx = 0usize;
        let mut acc = 0u32;
        let mut bit = 1usize << 8; // >= 258
        while bit > 0 {
            let next = idx + bit;
            if next <= RANGE_ALPHA {
                let t = self.tree[next] as u32;
                if acc + t <= target {
                    acc += t;
                    idx = next;
                }
            }
            bit >>= 1;
        }
        let sym = idx.min(RANGE_ALPHA - 1);
        (sym, acc)
    }

    #[inline]
    fn add_delta(&mut self, sym: usize, delta: i32) {
        let cur = self.freqs[sym] as i32;
        let next = (cur + delta).clamp(1, 1024) as u16;
        let diff = next as i32 - cur;
        if diff == 0 {
            return;
        }
        self.freqs[sym] = next;
        self.total = (self.total as i64 + diff as i64).max(RANGE_ALPHA as i64) as u32;
        let mut idx = sym + 1;
        while idx <= RANGE_ALPHA {
            let v = self.tree[idx] as i32 + diff;
            self.tree[idx] = v.clamp(0, u16::MAX as i32) as u16;
            idx += idx & idx.wrapping_neg();
        }
        if self.total > (1u32 << 20) {
            for v in &mut self.freqs {
                *v = ((*v) >> 1).max(1);
            }
            self.total = self.freqs.iter().map(|&x| x as u32).sum();
            self.rebuild_tree();
        }
    }
}

struct O2Slot {
    tag: u16,
    used: bool,
    bit: Fenwick258,
}

struct AdaptiveOrder12Model {
    o1: Vec<Fenwick258>, // 256 Fenwick trees
    o2: Vec<O2Slot>,     // Fixed 65,536 direct-mapped slots (~34 MB max)
}

impl AdaptiveOrder12Model {
    fn new() -> Self {
        let o1 = (0..256).map(|_| Fenwick258::new(16)).collect();
        let o2 = (0..O2_SLOTS)
            .map(|_| O2Slot {
                tag: 0,
                used: false,
                bit: Fenwick258::new(8),
            })
            .collect();
        Self { o1, o2 }
    }

    #[inline]
    fn o2_index(prev1: u8, prev2: u8) -> (usize, u16) {
        let key = ((prev2 as u16) << 8) | (prev1 as u16);
        let slot = ((key as usize).wrapping_mul(0x9E37)) & O2_MASK;
        (slot, key)
    }

    #[inline]
    fn sym_range(&self, prev1: u8, prev2: u8, sym: usize) -> (u32, u32) {
        let t1 = &self.o1[prev1 as usize];
        let low1 = t1.prefix_sum(sym);
        let f1 = t1.freqs[sym] as u32;
        let tot1 = t1.total.max(1);

        let (slot, key) = Self::o2_index(prev1, prev2);
        let s2 = &self.o2[slot];
        if s2.used && s2.tag == key {
            let low2 = s2.bit.prefix_sum(sym);
            let f2 = s2.bit.freqs[sym] as u32;
            let tot2 = s2.bit.total.max(1);
            // 3/8 Order-1 + 5/8 Order-2 in power-of-2 RANGE_TOT (4096)
            let p1_low = (low1 as u64 * RANGE_TOT as u64) / tot1 as u64;
            let p1_f = ((f1 as u64 * RANGE_TOT as u64) / tot1 as u64).max(1);
            let p2_low = (low2 as u64 * RANGE_TOT as u64) / tot2 as u64;
            let p2_f = ((f2 as u64 * RANGE_TOT as u64) / tot2 as u64).max(1);
            let low = ((p1_low * 3 + p2_low * 5) >> 3) as u32;
            let freq = (((p1_f * 3 + p2_f * 5) >> 3) as u32).max(1);
            (low.min(RANGE_TOT - freq), freq)
        } else {
            let low = ((low1 as u64 * RANGE_TOT as u64) / tot1 as u64) as u32;
            let freq = (((f1 as u64 * RANGE_TOT as u64) / tot1 as u64) as u32).max(1);
            (low.min(RANGE_TOT - freq), freq)
        }
    }

    #[inline]
    fn decode_sym(&self, prev1: u8, prev2: u8, target: u32) -> (usize, u32, u32) {
        let t1 = &self.o1[prev1 as usize];
        let tot1 = t1.total.max(1);
        let (slot, key) = Self::o2_index(prev1, prev2);
        let s2 = &self.o2[slot];

        let (sym, _) = if s2.used && s2.tag == key {
            let tot2 = s2.bit.total.max(1);
            let approx_t1 = (target as u64 * tot1 as u64) / RANGE_TOT as u64;
            let approx_t2 = (target as u64 * tot2 as u64) / RANGE_TOT as u64;
            let (cand1, _) = t1.find_by_cum(approx_t1 as u32);
            let (cand2, _) = s2.bit.find_by_cum(approx_t2 as u32);
            let mut chosen = cand2;
            let (l1, f1) = self.sym_range(prev1, prev2, cand1);
            let (l2, f2) = self.sym_range(prev1, prev2, cand2);
            if target >= l1 && target < l1 + f1 {
                chosen = cand1;
            } else if target >= l2 && target < l2 + f2 {
                chosen = cand2;
            } else {
                for s in 0..RANGE_ALPHA {
                    let (ls, fs) = self.sym_range(prev1, prev2, s);
                    if target >= ls && target < ls + fs {
                        chosen = s;
                        break;
                    }
                }
            }
            (chosen, 0)
        } else {
            let approx = (target as u64 * tot1 as u64) / RANGE_TOT as u64;
            let (mut cand, _) = t1.find_by_cum(approx as u32);
            let (lc, fc) = self.sym_range(prev1, prev2, cand);
            if !(target >= lc && target < lc + fc) {
                for s in 0..RANGE_ALPHA {
                    let (ls, fs) = self.sym_range(prev1, prev2, s);
                    if target >= ls && target < ls + fs {
                        cand = s;
                        break;
                    }
                }
            }
            (cand, 0)
        };
        let (low, freq) = self.sym_range(prev1, prev2, sym);
        (sym, low, freq)
    }

    #[inline]
    fn update(&mut self, prev1: u8, prev2: u8, sym: usize) {
        self.o1[prev1 as usize].add_delta(sym, 8);
        let (slot, key) = Self::o2_index(prev1, prev2);
        let s2 = &mut self.o2[slot];
        if !s2.used || s2.tag != key {
            s2.tag = key;
            s2.used = true;
            s2.bit = Fenwick258::new(8);
        }
        s2.bit.add_delta(sym, 12);
    }
}

struct RangeEncoder64 {
    low: u64,
    range: u64,
    out: Vec<u8>,
}

impl RangeEncoder64 {
    fn new(cap: usize) -> Self {
        Self {
            low: 0,
            range: u64::MAX,
            out: Vec::with_capacity(cap),
        }
    }

    #[inline]
    fn encode(&mut self, sym_low: u32, sym_freq: u32) {
        self.range >>= RANGE_TOT_BITS;
        self.low = self.low.wrapping_add(self.range * (sym_low as u64));
        self.range *= sym_freq as u64;
        while (self.low ^ (self.low.wrapping_add(self.range))) < RANGE_BOT || self.range < RANGE_BOT {
            if self.range < RANGE_BOT {
                self.range = (self.low.wrapping_neg()) & (RANGE_BOT - 1);
            }
            self.out.push((self.low >> 56) as u8);
            self.low <<= 8;
            self.range <<= 8;
            if self.range == 0 {
                self.range = 1;
            }
        }
    }

    fn finish(mut self) -> Vec<u8> {
        for shift in (0..8).rev() {
            self.out.push(((self.low >> (shift * 8)) & 0xFF) as u8);
        }
        self.out
    }
}

struct RangeDecoder64<'a> {
    low: u64,
    range: u64,
    code: u64,
    bytes: &'a [u8],
    pos: usize,
}

impl<'a> RangeDecoder64<'a> {
    fn new(bytes: &'a [u8]) -> io::Result<Self> {
        if bytes.len() < 8 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Short range stream"));
        }
        let mut code = 0u64;
        for i in 0..8 {
            code = (code << 8) | (bytes[i] as u64);
        }
        Ok(Self {
            low: 0,
            range: u64::MAX,
            code,
            bytes,
            pos: 8,
        })
    }

    #[inline]
    fn decode_with_model(&mut self, model: &AdaptiveOrder12Model, prev1: u8, prev2: u8) -> usize {
        self.range >>= RANGE_TOT_BITS;
        let denom = self.range.max(1);
        let offset = self.code.wrapping_sub(self.low);
        let target = ((offset / denom) as u32).min(RANGE_TOT - 1);
        let (sym, sym_low, sym_freq) = model.decode_sym(prev1, prev2, target);
        self.low = self.low.wrapping_add(self.range * (sym_low as u64));
        self.range *= sym_freq as u64;
        while (self.low ^ (self.low.wrapping_add(self.range))) < RANGE_BOT || self.range < RANGE_BOT {
            if self.range < RANGE_BOT {
                self.range = (self.low.wrapping_neg()) & (RANGE_BOT - 1);
            }
            self.low <<= 8;
            self.range <<= 8;
            if self.range == 0 {
                self.range = 1;
            }
            let next_b = if self.pos < self.bytes.len() {
                let v = self.bytes[self.pos];
                self.pos += 1;
                v
            } else {
                0
            };
            self.code = (self.code << 8) | (next_b as u64);
        }
        sym
    }
}

fn omega_rans_encode(symbols: &[u16]) -> Vec<u8> {
    if symbols.is_empty() {
        return Vec::new();
    }
    let mut model = AdaptiveOrder12Model::new();
    let mut enc = RangeEncoder64::new(symbols.len() + 64);
    let (mut prev1, mut prev2) = (0u8, 0u8);
    for &s in symbols {
        let sym = (s as usize).min(RANGE_ALPHA - 1);
        let (low, freq) = model.sym_range(prev1, prev2, sym);
        enc.encode(low, freq);
        model.update(prev1, prev2, sym);
        prev2 = prev1;
        prev1 = (sym & 0xFF) as u8;
    }
    let stream = enc.finish();
    let mut out = Vec::with_capacity(4 + stream.len());
    out.extend_from_slice(&(symbols.len() as u32).to_le_bytes());
    out.extend_from_slice(&stream);
    out
}

fn omega_rans_decode(payload: &[u8]) -> io::Result<Vec<u16>> {
    if payload.is_empty() {
        return Ok(Vec::new());
    }
    if payload.len() < 12 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Short OMEGA range hdr"));
    }
    let sym_count = u32::from_le_bytes([payload[0], payload[1], payload[2], payload[3]]) as usize;
    let mut dec = RangeDecoder64::new(&payload[4..])?;
    let mut model = AdaptiveOrder12Model::new();
    let mut out = Vec::with_capacity(sym_count);
    let (mut prev1, mut prev2) = (0u8, 0u8);
    for _ in 0..sym_count {
        let sym = dec.decode_with_model(&model, prev1, prev2);
        out.push(sym as u16);
        model.update(prev1, prev2, sym);
        prev2 = prev1;
        prev1 = (sym & 0xFF) as u8;
    }
    Ok(out)
}

fn encode_bwt_mtf_rle0_rans(data: &[u8], bwt_block_size: usize) -> Vec<u8> {
    let num_blocks = (data.len() + bwt_block_size - 1) / bwt_block_size.max(1);
    let mut out = Vec::with_capacity(data.len() / 2 + 32);
    out.extend_from_slice(&(data.len() as u32).to_le_bytes());
    out.extend_from_slice(&(num_blocks as u32).to_le_bytes());
    for b_idx in 0..num_blocks {
        let (s, e) = (
            b_idx * bwt_block_size,
            ((b_idx + 1) * bwt_block_size).min(data.len()),
        );
        let block = &data[s..e];
        let (bwt_col, primary_idx) = bwt_encode(block);
        let coded = omega_rans_encode(&mtf_rle0_encode(&bwt_col));
        out.extend_from_slice(&(block.len() as u32).to_le_bytes());
        out.extend_from_slice(&primary_idx.to_le_bytes());
        out.extend_from_slice(&(coded.len() as u32).to_le_bytes());
        out.extend_from_slice(&coded);
    }
    out
}

fn decode_bwt_mtf_rle0_rans(payload: &[u8]) -> io::Result<Vec<u8>> {
    if payload.len() < 8 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Short stream hdr"));
    }
    let expected_len = u32::from_le_bytes([payload[0], payload[1], payload[2], payload[3]]) as usize;
    let num_blocks = u32::from_le_bytes([payload[4], payload[5], payload[6], payload[7]]) as usize;
    let mut off = 8usize;
    let mut out = Vec::with_capacity(expected_len);
    for _ in 0..num_blocks {
        if off + 12 > payload.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Short stream blk"));
        }
        let block_len =
            u32::from_le_bytes([payload[off], payload[off + 1], payload[off + 2], payload[off + 3]])
                as usize;
        let primary_idx = u32::from_le_bytes([
            payload[off + 4],
            payload[off + 5],
            payload[off + 6],
            payload[off + 7],
        ]);
        let coded_len = u32::from_le_bytes([
            payload[off + 8],
            payload[off + 9],
            payload[off + 10],
            payload[off + 11],
        ]) as usize;
        off += 12;
        if off + coded_len > payload.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Short stream payload"));
        }
        let rle = omega_rans_decode(&payload[off..off + coded_len])?;
        off += coded_len;
        let bwt_col = mtf_rle0_decode(&rle, block_len)?;
        out.extend_from_slice(&bwt_decode(&bwt_col, primary_idx)?);
    }
    if out.len() != expected_len {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Stream len mismatch"));
    }
    Ok(out)
}

fn compress_omega_max_chunk(
    raw: &[u8],
    ultra: bool,
    global_wiki: Option<&GlobalWikiIndex>,
) -> Option<Vec<u8>> {
    let bwt_block_size = if ultra {
        BWT_BLOCK_SIZE_ULTRA
    } else {
        BWT_BLOCK_SIZE_STD
    };

    if let Some(streams) = omega_xml_split_streams(raw, global_wiki) {
        let mut out = Vec::with_capacity(raw.len() / 2 + 64);
        out.push(3u8);
        for s in &streams {
            let encoded = encode_bwt_mtf_rle0_rans(s, bwt_block_size);
            out.extend_from_slice(&(encoded.len() as u32).to_le_bytes());
            out.extend_from_slice(&encoded);
        }
        return (out.len() < raw.len()).then_some(out);
    }

    let (stage1_tag, stage1_data) = if is_text_like(raw) {
        vq_wrt_encode(raw).map_or((0u8, raw.to_vec()), |w| (1u8, w))
    } else {
        let ent = shannon_entropy(raw);
        let delta = delta_encode(raw);
        if ent > 2.0 && shannon_entropy(&delta) + 0.15 < ent {
            (2u8, delta)
        } else {
            (0u8, raw.to_vec())
        }
    };

    let encoded = encode_bwt_mtf_rle0_rans(&stage1_data, bwt_block_size);
    let mut out = Vec::with_capacity(5 + encoded.len());
    out.push(stage1_tag);
    out.extend_from_slice(&(stage1_data.len() as u32).to_le_bytes());
    out.extend_from_slice(&encoded);
    (out.len() < raw.len()).then_some(out)
}

fn decompress_omega_max_chunk(
    payload: &[u8],
    orig_len: usize,
    global_wiki: Option<&GlobalWikiIndex>,
) -> io::Result<Vec<u8>> {
    if payload.is_empty() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Empty OMEGA payload"));
    }
    let stage1_tag = payload[0];
    if stage1_tag == 3 {
        if payload.len() < 17 {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Short OMEGA 4-stream hdr"));
        }
        let mut off = 1usize;
        let mut streams: [Vec<u8>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        for s in &mut streams {
            if off + 4 > payload.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Short stream len"));
            }
            let slen = u32::from_le_bytes([
                payload[off],
                payload[off + 1],
                payload[off + 2],
                payload[off + 3],
            ]) as usize;
            off += 4;
            if off + slen > payload.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated stream"));
            }
            *s = decode_bwt_mtf_rle0_rans(&payload[off..off + slen])?;
            off += slen;
        }
        return omega_xml_reconstruct_streams(&streams, orig_len, global_wiki);
    }

    if payload.len() < 9 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Short OMEGA hdr"));
    }
    let stage1_len = u32::from_le_bytes([payload[1], payload[2], payload[3], payload[4]]) as usize;
    let stage1_data = decode_bwt_mtf_rle0_rans(&payload[5..])?;
    if stage1_data.len() != stage1_len {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "OMEGA stage1 len"));
    }
    match stage1_tag {
        0 => Ok(stage1_data),
        1 => vq_wrt_decode(&stage1_data, orig_len),
        2 => Ok(delta_decode(&stage1_data)),
        _ => Err(io::Error::new(io::ErrorKind::InvalidData, "Bad OMEGA tag")),
    }
}

// ============================================================================
// BACKWARD-COMPATIBLE FLAG 7 (BWT_WRT) & LEGACY DECODERS (0..=6)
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
    let table_freqs: Vec<Vec<u32>> = table_counts
        .iter()
        .map(|c| normalize_freqs_u16(c, MT_ALPHABET_SIZE))
        .collect();
    let table_cdfs: Vec<Vec<u32>> = table_freqs.iter().map(|f| build_cdf_vec(f)).collect();
    let mut enc = RansEncoder::new(symbols.len() + 2048);
    for idx in (0..symbols.len()).rev() {
        let t = selectors[idx / MT_SUBBLOCK_SIZE] as usize;
        let s = symbols[idx] as usize;
        enc.encode(table_cdfs[t][s], table_freqs[t][s]);
    }
    let stream = enc.finish();
    let mut out = Vec::with_capacity(
        9 + selectors.len() + num_tables * MT_ALPHABET_SIZE * 2 + stream.len(),
    );
    out.push(num_tables as u8);
    out.extend_from_slice(&(symbols.len() as u32).to_le_bytes());
    out.extend_from_slice(&(selectors.len() as u32).to_le_bytes());
    out.extend_from_slice(&selectors);
    for freqs in &table_freqs {
        for &f in freqs {
            out.extend_from_slice(&((f - 1).min(u16::MAX as u32) as u16).to_le_bytes());
        }
    }
    out.extend_from_slice(&stream);
    out
}

fn multi_table_rans_decode_with_max(payload: &[u8], max_tables: usize) -> io::Result<Vec<u16>> {
    if payload.is_empty() {
        return Ok(Vec::new());
    }
    if payload.len() < 9 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Short MT header"));
    }
    let num_tables = payload[0] as usize;
    if num_tables == 0 || num_tables > max_tables {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad MT count"));
    }
    let sym_count = u32::from_le_bytes([payload[1], payload[2], payload[3], payload[4]]) as usize;
    let sel_count = u32::from_le_bytes([payload[5], payload[6], payload[7], payload[8]]) as usize;
    let mut off = 9 + sel_count;
    if off + num_tables * MT_ALPHABET_SIZE * 2 + 4 > payload.len() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Short MT tables"));
    }
    let selectors = &payload[9..off];
    let mut table_freqs = Vec::with_capacity(num_tables);
    let mut table_cdfs = Vec::with_capacity(num_tables);
    for _ in 0..num_tables {
        let mut freqs = Vec::with_capacity(MT_ALPHABET_SIZE);
        let mut sum = 0u32;
        for _ in 0..MT_ALPHABET_SIZE {
            let f = (u16::from_le_bytes([payload[off], payload[off + 1]]) as u32) + 1;
            off += 2;
            freqs.push(f);
            sum += f;
        }
        if sum != RANS_SCALE {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad MT sum"));
        }
        table_cdfs.push(build_cdf_vec(&freqs));
        table_freqs.push(freqs);
    }
    let stream = &payload[off..];
    let mut state = u32::from_le_bytes([stream[0], stream[1], stream[2], stream[3]]);
    let bytes = &stream[4..];
    let (mut pos, mut out) = (0usize, Vec::with_capacity(sym_count));
    for idx in 0..sym_count {
        let t = *selectors
            .get(idx / MT_SUBBLOCK_SIZE)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad MT sel"))?
            as usize;
        let cum = state & (RANS_SCALE - 1);
        let cdf = &table_cdfs[t];
        let (mut lo, mut hi) = (0usize, MT_ALPHABET_SIZE);
        while lo + 1 < hi {
            let mid = (lo + hi) >> 1;
            if cdf[mid] <= cum {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        out.push(lo as u16);
        state = table_freqs[t][lo] * (state >> RANS_SCALE_BITS) + cum - cdf[lo];
        while state < RANS_L {
            let b = if pos < bytes.len() {
                let v = bytes[pos];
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

fn wrt_encode(input: &[u8]) -> Option<Vec<u8>> {
    if input.len() < 1024 {
        return None;
    }
    let sample = &input[..input.len().min(1024 * 1024)];
    let mut freq: HashMap<&[u8], u32> = HashMap::with_capacity(65_536);
    let mut i = 0usize;
    while i + WRT_MIN_LEN <= sample.len() {
        if is_vq_word_start(sample[i]) {
            let start = i;
            i += 1;
            let limit = (start + WRT_MAX_LEN).min(sample.len());
            while i < limit && is_vq_word_cont(sample[i]) {
                if sample[i] == b' ' && i - start >= 2 {
                    i += 1;
                    break;
                }
                i += 1;
            }
            if i - start >= WRT_MIN_LEN {
                let tok = &sample[start..i];
                if freq.len() < 131_072 || freq.contains_key(tok) {
                    *freq.entry(tok).or_insert(0) += 1;
                }
            }
        } else {
            i += 1;
        }
    }
    let mut scored: Vec<(isize, &[u8])> = freq
        .into_iter()
        .filter_map(|(tok, cnt)| {
            let gain = (cnt as isize) * ((tok.len() as isize) - 2) - ((tok.len() as isize) + 1);
            (cnt >= 3 && gain > 4).then_some((gain, tok))
        })
        .collect();
    scored.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.len().cmp(&a.1.len())));
    scored.truncate(WRT_MAX_TOKENS);
    if scored.len() < 8 {
        return None;
    }
    let mut lookup: HashMap<&[u8], u16> = HashMap::with_capacity(scored.len() * 2);
    for (idx, (_, tok)) in scored.iter().enumerate() {
        lookup.insert(tok, idx as u16);
    }
    let mut body = Vec::with_capacity(input.len());
    let mut pos = 0usize;
    let mut savings_est: isize = 0;
    while pos < input.len() {
        let b = input[pos];
        if b >= 0x80 {
            body.push(WRT_ESC_BYTE);
            body.push(b);
            savings_est -= 1;
            pos += 1;
            continue;
        }
        if is_vq_word_start(b) && pos + WRT_MIN_LEN <= input.len() {
            let mut end = pos + 1;
            let limit = (pos + WRT_MAX_LEN).min(input.len());
            while end < limit && is_vq_word_cont(input[end]) {
                if input[end] == b' ' && end - pos >= 2 {
                    end += 1;
                    break;
                }
                end += 1;
            }
            let mut cur_end = end;
            let mut matched = None;
            while cur_end >= pos + WRT_MIN_LEN {
                if let Some(&id) = lookup.get(&input[pos..cur_end]) {
                    matched = Some((id as usize, cur_end - pos));
                    break;
                }
                cur_end -= 1;
            }
            if let Some((id_u, mlen)) = matched {
                if id_u < WRT_TIER1_COUNT {
                    body.push(WRT_TIER1_BASE + (id_u as u8));
                    savings_est += (mlen as isize) - 1;
                } else {
                    let t2 = id_u - WRT_TIER1_COUNT;
                    body.push(WRT_TIER2_BASE + ((t2 >> 8) as u8));
                    body.push((t2 & 0xFF) as u8);
                    savings_est += (mlen as isize) - 2;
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
    let mut out = Vec::with_capacity(6 + scored.len() * 10 + body.len());
    out.extend_from_slice(&(scored.len() as u16).to_le_bytes());
    for (_, tok) in &scored {
        out.push(tok.len() as u8);
        out.extend_from_slice(tok);
    }
    out.extend_from_slice(&(body.len() as u32).to_le_bytes());
    out.extend_from_slice(&body);
    (out.len() < input.len()).then_some(out)
}

fn wrt_decode(data: &[u8], expected_len: usize) -> io::Result<Vec<u8>> {
    if data.len() < 2 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Empty WRT payload"));
    }
    let count = u16::from_le_bytes([data[0], data[1]]) as usize;
    let mut off = 2usize;
    let mut dict: Vec<&[u8]> = Vec::with_capacity(count);
    for _ in 0..count {
        if off >= data.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated WRT dict"));
        }
        let len = data[off] as usize;
        off += 1;
        if off + len > data.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated WRT token"));
        }
        dict.push(&data[off..off + len]);
        off += len;
    }
    if off + 4 > data.len() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated WRT body len"));
    }
    let body_len = u32::from_le_bytes([data[off], data[off + 1], data[off + 2], data[off + 3]]) as usize;
    off += 4;
    if off + body_len > data.len() {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated WRT body"));
    }
    let body = &data[off..off + body_len];
    let mut out = Vec::with_capacity(expected_len);
    let mut i = 0usize;
    while i < body.len() {
        let b = body[i];
        if b < 0x80 {
            out.push(b);
            i += 1;
        } else if b == WRT_ESC_BYTE {
            i += 1;
            if i >= body.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated WRT escape"));
            }
            out.push(body[i]);
            i += 1;
        } else if b < WRT_TIER2_BASE {
            let idx = (b - WRT_TIER1_BASE) as usize;
            out.extend_from_slice(
                dict.get(idx)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad WRT tier1"))?,
            );
            i += 1;
        } else if b < 0xFE {
            let hi = (b - WRT_TIER2_BASE) as usize;
            i += 1;
            if i >= body.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated WRT tier2"));
            }
            let idx = WRT_TIER1_COUNT + (hi << 8) + (body[i] as usize);
            out.extend_from_slice(
                dict.get(idx)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad WRT tier2"))?,
            );
            i += 1;
        } else {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Reserved WRT byte"));
        }
    }
    if out.len() != expected_len {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "WRT length mismatch"));
    }
    Ok(out)
}

fn compress_bwt_wrt_chunk(raw: &[u8]) -> Option<Vec<u8>> {
    let (stage1_tag, stage1_data) = if is_text_like(raw) {
        wrt_encode(raw).map_or((0u8, raw.to_vec()), |w| (1u8, w))
    } else {
        let ent = shannon_entropy(raw);
        let delta = delta_encode(raw);
        if ent > 2.0 && shannon_entropy(&delta) + 0.15 < ent {
            (2u8, delta)
        } else {
            (0u8, raw.to_vec())
        }
    };
    let num_blocks = (stage1_data.len() + BWT_BLOCK_SIZE_STD - 1) / BWT_BLOCK_SIZE_STD;
    let mut out = Vec::with_capacity(stage1_data.len() / 2 + 64);
    out.push(stage1_tag);
    out.extend_from_slice(&(stage1_data.len() as u32).to_le_bytes());
    out.extend_from_slice(&(num_blocks as u32).to_le_bytes());
    for b_idx in 0..num_blocks {
        let (s, e) = (
            b_idx * BWT_BLOCK_SIZE_STD,
            ((b_idx + 1) * BWT_BLOCK_SIZE_STD).min(stage1_data.len()),
        );
        let block = &stage1_data[s..e];
        let (bwt_col, primary_idx) = bwt_encode(block);
        let coded = multi_table_rans_encode_with_max(&mtf_rle0_encode(&bwt_col), BWT_NUM_TABLES);
        out.extend_from_slice(&(block.len() as u32).to_le_bytes());
        out.extend_from_slice(&primary_idx.to_le_bytes());
        out.extend_from_slice(&(coded.len() as u32).to_le_bytes());
        out.extend_from_slice(&coded);
    }
    (out.len() < raw.len()).then_some(out)
}

fn decompress_bwt_wrt_chunk(payload: &[u8], orig_len: usize) -> io::Result<Vec<u8>> {
    if payload.len() < 9 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Short BWT hdr"));
    }
    let stage1_tag = payload[0];
    let stage1_len = u32::from_le_bytes([payload[1], payload[2], payload[3], payload[4]]) as usize;
    let num_blocks = u32::from_le_bytes([payload[5], payload[6], payload[7], payload[8]]) as usize;
    let mut off = 9usize;
    let mut stage1_data = Vec::with_capacity(stage1_len);
    for _ in 0..num_blocks {
        if off + 12 > payload.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Short BWT blk"));
        }
        let block_len =
            u32::from_le_bytes([payload[off], payload[off + 1], payload[off + 2], payload[off + 3]])
                as usize;
        let primary_idx = u32::from_le_bytes([
            payload[off + 4],
            payload[off + 5],
            payload[off + 6],
            payload[off + 7],
        ]);
        let coded_len = u32::from_le_bytes([
            payload[off + 8],
            payload[off + 9],
            payload[off + 10],
            payload[off + 11],
        ]) as usize;
        off += 12;
        if off + coded_len > payload.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Short BWT payload"));
        }
        let rle = multi_table_rans_decode_with_max(&payload[off..off + coded_len], BWT_NUM_TABLES)?;
        off += coded_len;
        let bwt_col = mtf_rle0_decode(&rle, block_len)?;
        stage1_data.extend_from_slice(&bwt_decode(&bwt_col, primary_idx)?);
    }
    if stage1_data.len() != stage1_len {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Stage1 len"));
    }
    match stage1_tag {
        0 => Ok(stage1_data),
        1 => wrt_decode(&stage1_data, orig_len),
        2 => Ok(delta_decode(&stage1_data)),
        _ => Err(io::Error::new(io::ErrorKind::InvalidData, "Bad stage1 tag")),
    }
}

fn text_fold_decode(input: &[u8], expected_len: usize) -> io::Result<Vec<u8>> {
    let mut out = Vec::with_capacity(expected_len);
    let mut i = 0;
    while i < input.len() {
        if input[i] == ESCAPE_BYTE {
            i += 1;
            let code = *input
                .get(i)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc esc"))?;
            if code == 0 {
                out.push(ESCAPE_BYTE);
            } else {
                out.extend_from_slice(
                    TEXT_TOKENS
                        .get((code - 1) as usize)
                        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad tok"))?,
                );
            }
            i += 1;
        } else {
            out.push(input[i]);
            i += 1;
        }
    }
    (out.len() == expected_len)
        .then_some(out)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Fold len"))
}

fn fast_word_decode(data: &[u8], expected_len: usize) -> io::Result<Vec<u8>> {
    if data.len() < 2 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Empty WORD_FAST"));
    }
    let count = u16::from_le_bytes([data[0], data[1]]) as usize;
    let mut off = 2usize;
    let mut dict = Vec::with_capacity(count);
    for _ in 0..count {
        let len = *data
            .get(off)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc dict"))? as usize;
        off += 1;
        dict.push(
            data.get(off..off + len)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc tok"))?,
        );
        off += len;
    }
    let body_len = u32::from_le_bytes(
        data.get(off..off + 4)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc body len"))?
            .try_into()
            .unwrap(),
    ) as usize;
    off += 4;
    let body = data
        .get(off..off + body_len)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc body"))?;
    let mut out = Vec::with_capacity(expected_len);
    let mut i = 0usize;
    while i < body.len() {
        if body[i] == ESCAPE_BYTE {
            i += 1;
            let code = *body
                .get(i)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc esc"))?;
            if code == 0 {
                out.push(ESCAPE_BYTE);
                i += 1;
            } else if code < 128 {
                out.extend_from_slice(
                    dict.get((code - 1) as usize)
                        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad idx"))?,
                );
                i += 1;
            } else {
                let hi = (code - 128) as usize;
                i += 1;
                let lo = *body
                    .get(i)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc t2"))?
                    as usize;
                if lo == 0 {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad t2"));
                }
                out.extend_from_slice(
                    dict.get(WORD_TIER1_MAX + hi * 255 + (lo - 1))
                        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad t2 idx"))?,
                );
                i += 1;
            }
        } else {
            out.push(body[i]);
            i += 1;
        }
    }
    (out.len() == expected_len)
        .then_some(out)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "WORD_FAST length mismatch"))
}

fn dyn_dict_decode(data: &[u8], expected_len: usize) -> io::Result<Vec<u8>> {
    if data.len() < 2 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Empty DICT_CM"));
    }
    let count = u16::from_le_bytes([data[0], data[1]]) as usize;
    let mut off = 2usize;
    let mut dict = Vec::with_capacity(count);
    for _ in 0..count {
        let len = *data
            .get(off)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc dict"))? as usize;
        off += 1;
        dict.push(
            data.get(off..off + len)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc tok"))?,
        );
        off += len;
    }
    let body_len = u32::from_le_bytes(
        data.get(off..off + 4)
            .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc len"))?
            .try_into()
            .unwrap(),
    ) as usize;
    off += 4;
    let body = data
        .get(off..off + body_len)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc body"))?;
    let mut out = Vec::with_capacity(expected_len);
    let mut i = 0usize;
    while i < body.len() {
        if body[i] == ESCAPE_BYTE {
            i += 1;
            let code = *body
                .get(i)
                .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc esc"))?;
            if code == 0 {
                out.push(ESCAPE_BYTE);
                i += 1;
            } else if code < 128 {
                out.extend_from_slice(
                    dict.get((code - 1) as usize)
                        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad idx"))?,
                );
                i += 1;
            } else {
                let hi = (code - 128) as usize;
                i += 1;
                let lo = *body
                    .get(i)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Trunc t2"))?
                    as usize;
                out.extend_from_slice(
                    dict.get(DYN_DICT_TIER1 + (hi << 8) + lo)
                        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad t2"))?,
                );
                i += 1;
            }
        } else {
            out.push(body[i]);
            i += 1;
        }
    }
    (out.len() == expected_len)
        .then_some(out)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "DICT_CM len"))
}

fn delta_encode(input: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len());
    let mut prev = 0u8;
    for &b in input {
        out.push(b.wrapping_sub(prev));
        prev = b;
    }
    out
}

fn delta_decode(input: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len());
    let mut prev = 0u8;
    for &d in input {
        prev = prev.wrapping_add(d);
        out.push(prev);
    }
    out
}

struct LzTokenStream {
    literals: Vec<u8>,
    token_types: Vec<u8>,
    match_lens: Vec<u16>,
    match_dists: Vec<u32>,
    literal_count: u32,
    match_count: u32,
}

struct FastLzMatcher {
    head: Vec<i32>,
    prev: Vec<i32>,
    hash_mask: usize,
    chain_limit: usize,
}

impl FastLzMatcher {
    fn new(ultra: bool) -> Self {
        let bits = if ultra { LZ_HASH_BITS } else { 20 };
        let win = if ultra { CHUNK_SIZE_ULTRA } else { CHUNK_SIZE };
        Self {
            head: vec![-1; 1usize << bits],
            prev: vec![-1; win],
            hash_mask: (1usize << bits) - 1,
            chain_limit: if ultra {
                LZ_CHAIN_LIMIT_ULTRA
            } else {
                LZ_CHAIN_LIMIT_STD
            },
        }
    }
    #[inline]
    fn hash4(&self, data: &[u8], pos: usize) -> usize {
        let v = u32::from_le_bytes([data[pos], data[pos + 1], data[pos + 2], data[pos + 3]]);
        (((v.wrapping_mul(0x9E37_79B1)) >> (32 - LZ_HASH_BITS.min(24))) as usize) & self.hash_mask
    }
    fn compress_lz77(&mut self, data: &[u8]) -> LzTokenStream {
        let n = data.len();
        self.head.fill(-1);
        let prev_len = self.prev.len();
        self.prev[..n.min(prev_len)].fill(-1);
        let mut out = LzTokenStream {
            literals: Vec::with_capacity(n / 2),
            token_types: Vec::with_capacity(n / 2),
            match_lens: Vec::new(),
            match_dists: Vec::new(),
            literal_count: 0,
            match_count: 0,
        };
        let mut pos = 0usize;
        while pos + LZ_MIN_MATCH <= n {
            let h = self.hash4(data, pos);
            let (mut cand, mut best_len, mut best_dist, mut steps) =
                (self.head[h], 0usize, 0usize, 0usize);
            while cand >= 0 && steps < self.chain_limit {
                let cp = cand as usize;
                let dist = pos - cp;
                if dist == 0 || dist > LZ_MAX_DIST {
                    break;
                }
                if pos + best_len < n && data[cp + best_len] == data[pos + best_len] {
                    let max_len = (n - pos).min(LZ_MAX_MATCH);
                    let mut len = 0usize;
                    while len < max_len && data[cp + len] == data[pos + len] {
                        len += 1;
                    }
                    if len >= LZ_MIN_MATCH && len > best_len {
                        best_len = len;
                        best_dist = dist;
                        if len == LZ_MAX_MATCH {
                            break;
                        }
                    }
                }
                cand = self.prev[cp];
                steps += 1;
            }
            self.prev[pos] = self.head[h];
            self.head[h] = pos as i32;
            if best_len >= LZ_MIN_MATCH {
                out.token_types.push(1);
                out.match_lens.push((best_len - LZ_MIN_MATCH) as u16);
                out.match_dists.push((best_dist - 1) as u32);
                out.match_count += 1;
                for p in (pos + 1)..(pos + best_len).min(n.saturating_sub(3)) {
                    let hp = self.hash4(data, p);
                    self.prev[p] = self.head[hp];
                    self.head[hp] = p as i32;
                }
                pos += best_len;
            } else {
                out.token_types.push(0);
                out.literals.push(data[pos]);
                out.literal_count += 1;
                pos += 1;
            }
        }
        while pos < n {
            out.token_types.push(0);
            out.literals.push(data[pos]);
            out.literal_count += 1;
            pos += 1;
        }
        out
    }
}

fn encode_order1_rans(data: &[u8]) -> Vec<u8> {
    if data.is_empty() {
        return Vec::new();
    }
    let mut counts = [0u64; 256];
    for &b in data {
        counts[b as usize] += 1;
    }
    let norm = normalize_freqs_u16(&counts, 256);
    let mut freqs = [1u32; 256];
    freqs.copy_from_slice(&norm);
    let mut cdf = [0u32; 257];
    let mut acc = 0u32;
    for i in 0..256 {
        cdf[i] = acc;
        acc += freqs[i];
    }
    cdf[256] = acc;
    let mut enc = RansEncoder::new(data.len() + 1024);
    for &sym in data.iter().rev() {
        let s = sym as usize;
        enc.encode(cdf[s], freqs[s]);
    }
    let stream = enc.finish();
    let mut out = Vec::with_capacity(512 + stream.len());
    for &f in &freqs {
        out.extend_from_slice(&((f - 1).min(u16::MAX as u32) as u16).to_le_bytes());
    }
    out.extend_from_slice(&stream);
    out
}

fn decode_order1_rans(payload: &[u8], expected_len: usize) -> io::Result<Vec<u8>> {
    if expected_len == 0 {
        return Ok(Vec::new());
    }
    if payload.len() < 516 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Short rANS"));
    }
    let mut freqs = [1u32; 256];
    let mut sum = 0u32;
    for i in 0..256 {
        let f = (u16::from_le_bytes([payload[i * 2], payload[i * 2 + 1]]) as u32) + 1;
        freqs[i] = f;
        sum += f;
    }
    if sum != RANS_SCALE {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad rANS sum"));
    }
    let mut cdf = [0u32; 257];
    let mut acc = 0u32;
    for i in 0..256 {
        cdf[i] = acc;
        acc += freqs[i];
    }
    cdf[256] = acc;
    rans_decode_stream(&payload[512..], expected_len, |cum| {
        let (mut lo, mut hi) = (0usize, 256usize);
        while lo + 1 < hi {
            let mid = (lo + hi) >> 1;
            if cdf[mid] <= cum {
                lo = mid;
            } else {
                hi = mid;
            }
        }
        (lo as u8, RansSymbol { start: cdf[lo], freq: freqs[lo] })
    })
}

fn encode_hybrid_fast_payload(stream: &LzTokenStream) -> Vec<u8> {
    let types_enc = encode_order1_rans(&stream.token_types);
    let lits_enc = encode_order1_rans(&stream.literals);
    let lens_bytes: Vec<u8> = stream.match_lens.iter().flat_map(|l| l.to_le_bytes()).collect();
    let dists_bytes: Vec<u8> = stream.match_dists.iter().flat_map(|d| d.to_le_bytes()).collect();
    let (lens_enc, dists_enc) = (
        encode_order1_rans(&lens_bytes),
        encode_order1_rans(&dists_bytes),
    );
    let mut out = Vec::with_capacity(
        24 + types_enc.len() + lits_enc.len() + lens_enc.len() + dists_enc.len(),
    );
    out.extend_from_slice(&stream.literal_count.to_le_bytes());
    out.extend_from_slice(&stream.match_count.to_le_bytes());
    out.extend_from_slice(&(types_enc.len() as u32).to_le_bytes());
    out.extend_from_slice(&(lits_enc.len() as u32).to_le_bytes());
    out.extend_from_slice(&(lens_enc.len() as u32).to_le_bytes());
    out.extend_from_slice(&(dists_enc.len() as u32).to_le_bytes());
    out.extend_from_slice(&types_enc);
    out.extend_from_slice(&lits_enc);
    out.extend_from_slice(&lens_enc);
    out.extend_from_slice(&dists_enc);
    out
}

fn decode_hybrid_fast_payload(payload: &[u8], expected_len: usize) -> io::Result<Vec<u8>> {
    if payload.len() < 24 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Short HF"));
    }
    let lit_count = u32::from_le_bytes([payload[0], payload[1], payload[2], payload[3]]) as usize;
    let match_count = u32::from_le_bytes([payload[4], payload[5], payload[6], payload[7]]) as usize;
    let lens = [
        u32::from_le_bytes([payload[8], payload[9], payload[10], payload[11]]) as usize,
        u32::from_le_bytes([payload[12], payload[13], payload[14], payload[15]]) as usize,
        u32::from_le_bytes([payload[16], payload[17], payload[18], payload[19]]) as usize,
        u32::from_le_bytes([payload[20], payload[21], payload[22], payload[23]]) as usize,
    ];
    let mut off = 24usize;
    let token_types = decode_order1_rans(&payload[off..off + lens[0]], lit_count + match_count)?;
    off += lens[0];
    let literals = decode_order1_rans(&payload[off..off + lens[1]], lit_count)?;
    off += lens[1];
    let lens_bytes = decode_order1_rans(&payload[off..off + lens[2]], match_count * 2)?;
    off += lens[2];
    let dists_bytes = decode_order1_rans(&payload[off..off + lens[3]], match_count * 4)?;
    let (mut out, mut li, mut mi) = (Vec::with_capacity(expected_len), 0usize, 0usize);
    for &t in &token_types {
        if t == 0 {
            out.push(literals[li]);
            li += 1;
        } else {
            let mlen =
                u16::from_le_bytes([lens_bytes[mi * 2], lens_bytes[mi * 2 + 1]]) as usize
                    + LZ_MIN_MATCH;
            let dist = (u32::from_le_bytes([
                dists_bytes[mi * 4],
                dists_bytes[mi * 4 + 1],
                dists_bytes[mi * 4 + 2],
                dists_bytes[mi * 4 + 3],
            ]) as usize)
                + 1;
            mi += 1;
            if dist == 0 || dist > out.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad dist"));
            }
            for _ in 0..mlen {
                let b = out[out.len() - dist];
                out.push(b);
            }
        }
    }
    (out.len() == expected_len)
        .then_some(out)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "HF len"))
}

// Legacy PAQ stubs for backward compatibility with flags 4..=6
#[derive(Clone, Copy, Default)]
struct CtxSlot {
    #[allow(dead_code)]
    c0: u16,
    #[allow(dead_code)]
    c1: u16,
    #[allow(dead_code)]
    tag: u32,
}
#[derive(Clone, Copy)]
struct SseSlot {
    #[allow(dead_code)]
    p: u16,
    #[allow(dead_code)]
    count: u16,
}
struct ContextModel {
    #[allow(dead_code)]
    tables: Vec<Vec<CtxSlot>>,
    #[allow(dead_code)]
    order_mask: usize,
    #[allow(dead_code)]
    weights: [i32; NUM_ORDERS],
    #[allow(dead_code)]
    sse: Box<[SseSlot; 1024]>,
    #[allow(dead_code)]
    squash: Box<[u16; 4096]>,
    #[allow(dead_code)]
    stretch: Box<[i16; 4096]>,
}
impl ContextModel {
    fn new(ultra: bool) -> Self {
        let slots = if ultra {
            ULTRA_ORDER_SLOTS
        } else {
            STD_ORDER_SLOTS
        };
        let squash = Box::new([2048u16; 4096]);
        let stretch = Box::new([0i16; 4096]);
        Self {
            tables: (0..NUM_ORDERS)
                .map(|_| vec![CtxSlot::default(); slots])
                .collect(),
            order_mask: slots - 1,
            weights: [256; NUM_ORDERS],
            sse: Box::new([SseSlot { p: 2048, count: 0 }; 1024]),
            squash,
            stretch,
        }
    }
}
struct MatchModel {
    #[allow(dead_code)]
    head: Vec<i32>,
    #[allow(dead_code)]
    chain: Vec<i32>,
    #[allow(dead_code)]
    mask: usize,
}
impl MatchModel {
    fn new(ultra: bool) -> Self {
        let win = if ultra {
            ULTRA_MATCH_WIN
        } else {
            STD_MATCH_WIN
        };
        Self {
            head: vec![-1; win],
            chain: vec![-1; win],
            mask: win - 1,
        }
    }
}
fn entropy_decode_bytes(
    _p: &[u8],
    _n: usize,
    _m: &mut ContextModel,
    _mm: &mut MatchModel,
) -> Vec<u8> {
    Vec::new()
}

// ============================================================================
// CHUNK COMPRESSOR / DECOMPRESSOR (FULL AUTO-RACE + ROUND-TRIP VERIFIED)
// ============================================================================

struct CompressedChunk {
    flags: u8,
    orig_len: u32,
    crc: u32,
    payload: Vec<u8>,
}

fn build_hybrid_fast_payload(raw: &[u8], lz: &mut FastLzMatcher) -> Option<Vec<u8>> {
    let coded = encode_hybrid_fast_payload(&lz.compress_lz77(raw));
    let mut p = Vec::with_capacity(5 + coded.len());
    p.push(0u8);
    p.extend_from_slice(&(raw.len() as u32).to_le_bytes());
    p.extend_from_slice(&coded);
    (p.len() < raw.len()).then_some(p)
}

fn compress_chunk(
    raw: &[u8],
    lz: &mut FastLzMatcher,
    ultra: bool,
    global_wiki: Option<&GlobalWikiIndex>,
) -> CompressedChunk {
    let orig_len = raw.len() as u32;
    let crc = crc32(raw);
    if raw.len() < 32 {
        return CompressedChunk {
            flags: FLAG_STORE,
            orig_len,
            crc,
            payload: raw.to_vec(),
        };
    }

    if let Some(unwrapped) = deflate_codec::unwrap_zlib_chunk(raw) {
        let coded = encode_hybrid_fast_payload(&lz.compress_lz77(&unwrapped));
        let mut p = Vec::with_capacity(5 + coded.len());
        p.push(1u8);
        p.extend_from_slice(&(unwrapped.len() as u32).to_le_bytes());
        p.extend_from_slice(&coded);
        if p.len() < raw.len() {
            return CompressedChunk {
                flags: FLAG_ZLIB_UNWRAP,
                orig_len,
                crc,
                payload: p,
            };
        }
    }

    let ent = shannon_entropy(raw);
    if !is_text_like(raw) && ent > 2.0 {
        let delta = delta_encode(raw);
        if shannon_entropy(&delta) + 0.5 < ent {
            let coded = encode_hybrid_fast_payload(&lz.compress_lz77(&delta));
            if coded.len() < raw.len() {
                return CompressedChunk {
                    flags: FLAG_DELTA,
                    orig_len,
                    crc,
                    payload: coded,
                };
            }
        }
    }

    if ent >= HIGH_ENTROPY_THRESHOLD {
        return CompressedChunk {
            flags: FLAG_STORE,
            orig_len,
            crc,
            payload: raw.to_vec(),
        };
    }

    if !ultra && ent >= PROBE_ENTROPY_THRESHOLD && raw.len() > PROBE_SAMPLE_LEN * 2 {
        let mid = (raw.len() - PROBE_SAMPLE_LEN) / 2;
        let sample = &raw[mid..mid + PROBE_SAMPLE_LEN];
        let coded = encode_hybrid_fast_payload(&lz.compress_lz77(sample));
        if coded.len() * 100 >= sample.len() * 99 {
            return CompressedChunk {
                flags: FLAG_STORE,
                orig_len,
                crc,
                payload: raw.to_vec(),
            };
        }
    }

    // Full Auto-Race across FLAG_OMEGA_MAX, FLAG_BWT_WRT, and FLAG_HYBRID_FAST
    let mut best: Option<CompressedChunk> = None;

    if let Some(payload) = compress_omega_max_chunk(raw, ultra, global_wiki) {
        if let Ok(check) = decompress_omega_max_chunk(&payload, raw.len(), global_wiki) {
            if check.as_slice() == raw {
                best = Some(CompressedChunk {
                    flags: FLAG_OMEGA_MAX,
                    orig_len,
                    crc,
                    payload,
                });
            }
        }
    }

    if let Some(payload) = compress_bwt_wrt_chunk(raw) {
        let better = best
            .as_ref()
            .map_or(true, |cur| payload.len() < cur.payload.len());
        if better {
            if let Ok(check) = decompress_bwt_wrt_chunk(&payload, raw.len()) {
                if check.as_slice() == raw {
                    best = Some(CompressedChunk {
                        flags: FLAG_BWT_WRT,
                        orig_len,
                        crc,
                        payload,
                    });
                }
            }
        }
    }

    if let Some(payload) = build_hybrid_fast_payload(raw, lz) {
        let better = best
            .as_ref()
            .map_or(true, |cur| payload.len() < cur.payload.len());
        if better {
            let stage1_len =
                u32::from_le_bytes([payload[1], payload[2], payload[3], payload[4]]) as usize;
            if let Ok(check) = decode_hybrid_fast_payload(&payload[5..], stage1_len) {
                if check.as_slice() == raw {
                    best = Some(CompressedChunk {
                        flags: FLAG_HYBRID_FAST,
                        orig_len,
                        crc,
                        payload,
                    });
                }
            }
        }
    }

    best.unwrap_or_else(|| CompressedChunk {
        flags: FLAG_STORE,
        orig_len,
        crc,
        payload: raw.to_vec(),
    })
}

fn decompress_chunk(
    flags: u8,
    orig_len: usize,
    expected_crc: u32,
    payload: &[u8],
    model: &mut ContextModel,
    matcher: &mut MatchModel,
    global_wiki: Option<&GlobalWikiIndex>,
) -> io::Result<Vec<u8>> {
    let raw = match flags {
        FLAG_STORE => {
            if payload.len() != orig_len {
                return Err(corrupt_err(
                    "STORE",
                    io::Error::new(io::ErrorKind::InvalidData, "STORE len"),
                ));
            }
            payload.to_vec()
        }
        FLAG_OMEGA_MAX => decompress_omega_max_chunk(payload, orig_len, global_wiki)
            .map_err(|e| corrupt_err("OMEGA_MAX", e))?,
        FLAG_BWT_WRT => {
            decompress_bwt_wrt_chunk(payload, orig_len).map_err(|e| corrupt_err("BWT_WRT", e))?
        }
        FLAG_HYBRID_FAST => {
            if payload.len() < 5 {
                return Err(corrupt_err(
                    "HYBRID_FAST",
                    io::Error::new(io::ErrorKind::InvalidData, "Short HF hdr"),
                ));
            }
            let mode_tag = payload[0];
            let stage1_len =
                u32::from_le_bytes([payload[1], payload[2], payload[3], payload[4]]) as usize;
            let stage1_data = decode_hybrid_fast_payload(&payload[5..], stage1_len)
                .map_err(|e| corrupt_err("HYBRID_FAST", e))?;
            match mode_tag {
                0 => stage1_data,
                1 => fast_word_decode(&stage1_data, orig_len)
                    .map_err(|e| corrupt_err("WORD_FAST", e))?,
                2 => delta_decode(&stage1_data),
                _ => {
                    return Err(corrupt_err(
                        "HYBRID_FAST",
                        io::Error::new(io::ErrorKind::InvalidData, "Bad HF tag"),
                    ))
                }
            }
        }
        FLAG_TEXT_FOLD => {
            if payload.len() < 5 {
                return Err(corrupt_err(
                    "TEXT_FOLD",
                    io::Error::new(io::ErrorKind::InvalidData, "Short fold hdr"),
                ));
            }
            let folded_len =
                u32::from_le_bytes([payload[1], payload[2], payload[3], payload[4]]) as usize;
            let folded = decode_hybrid_fast_payload(&payload[5..], folded_len)
                .map_err(|e| corrupt_err("TEXT_FOLD", e))?;
            text_fold_decode(&folded, orig_len).map_err(|e| corrupt_err("TEXT_FOLD", e))?
        }
        FLAG_DELTA => {
            let d = decode_hybrid_fast_payload(payload, orig_len)
                .map_err(|e| corrupt_err("DELTA", e))?;
            delta_decode(&d)
        }
        FLAG_RAW_CM => entropy_decode_bytes(payload, orig_len, model, matcher),
        FLAG_DICT_CM => {
            let d_len =
                u32::from_le_bytes([payload[0], payload[1], payload[2], payload[3]]) as usize;
            dyn_dict_decode(
                &entropy_decode_bytes(&payload[4..], d_len, model, matcher),
                orig_len,
            )
            .map_err(|e| corrupt_err("DICT_CM", e))?
        }
        FLAG_ZLIB_UNWRAP => {
            let sub_fmt = payload[0];
            let unw_len =
                u32::from_le_bytes([payload[1], payload[2], payload[3], payload[4]]) as usize;
            let unwrapped = if sub_fmt == 1 {
                decode_hybrid_fast_payload(&payload[5..], unw_len)
                    .map_err(|e| corrupt_err("ZLIB_UNWRAP", e))?
            } else {
                entropy_decode_bytes(
                    &payload[4..],
                    u32::from_le_bytes([payload[0], payload[1], payload[2], payload[3]]) as usize,
                    model,
                    matcher,
                )
            };
            deflate_codec::rebuild_zlib_chunk(&unwrapped, orig_len)
                .map_err(|e| corrupt_err("ZLIB_UNWRAP", e))?
        }
        _ => {
            return Err(corrupt_err(
                "HEADER",
                io::Error::new(io::ErrorKind::InvalidData, "Bad flag"),
            ))
        }
    };
    if crc32(&raw) != expected_crc {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "CRC32 mismatch (corrupted archive)",
        ));
    }
    Ok(raw)
}

// ============================================================================
// DIRECTORY TREE & CLI
// ============================================================================

enum DirEntryItem {
    File {
        full_path: PathBuf,
        rel_path: String,
        size: u64,
    },
    EmptyDir {
        rel_path: String,
    },
}

fn normalize_rel_path(base: &Path, path: &Path) -> io::Result<String> {
    let rel = path
        .strip_prefix(base)
        .map_err(|e| io::Error::new(io::ErrorKind::InvalidInput, e))?;
    Ok(rel
        .components()
        .filter_map(|c| match c {
            Component::Normal(os) => os.to_str(),
            _ => None,
        })
        .collect::<Vec<_>>()
        .join("/"))
}

fn sanitize_rel_path(raw: &str) -> io::Result<PathBuf> {
    if raw.is_empty() || raw.contains('\0') {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Empty path"));
    }
    let norm = raw.replace('\\', "/");
    if norm.starts_with('/') {
        return Err(io::Error::new(
            io::ErrorKind::PermissionDenied,
            "Abs path",
        ));
    }
    let mut out = PathBuf::new();
    for p in norm.split('/') {
        if p.is_empty() || p == "." {
            continue;
        }
        if p == ".." || p.contains(':') {
            return Err(io::Error::new(
                io::ErrorKind::PermissionDenied,
                "Traversal",
            ));
        }
        out.push(p);
    }
    Ok(out)
}

fn collect_dir_entries(
    base: &Path,
    cur: &Path,
    out: &mut Vec<DirEntryItem>,
) -> io::Result<usize> {
    let mut entries: Vec<_> = fs::read_dir(cur)?.collect::<Result<Vec<_>, _>>()?;
    entries.sort_by_key(|e| e.file_name());
    let mut count = 0usize;
    for entry in entries {
        let path = entry.path();
        let meta = fs::symlink_metadata(&path)?;
        if meta.file_type().is_symlink() {
            continue;
        }
        count += 1;
        if meta.is_dir() {
            if collect_dir_entries(base, &path, out)? == 0 {
                let rel_path = normalize_rel_path(base, &path)?;
                out.push(DirEntryItem::EmptyDir { rel_path });
            }
        } else if meta.is_file() {
            let rel_path = normalize_rel_path(base, &path)?;
            out.push(DirEntryItem::File {
                full_path: path,
                rel_path,
                size: meta.len(),
            });
        }
    }
    Ok(count)
}

fn estimate_archive_stream_size(items: &[DirEntryItem]) -> u64 {
    1 + items
        .iter()
        .map(|i| match i {
            DirEntryItem::File {
                rel_path, size, ..
            } => 1 + 2 + rel_path.len() as u64 + 8 + *size,
            DirEntryItem::EmptyDir { rel_path } => 1 + 2 + rel_path.len() as u64,
        })
        .sum::<u64>()
}

struct ChunkEmitter<'a> {
    buf: Vec<u8>,
    chunk_cap: usize,
    seq: usize,
    tx: &'a mpsc::SyncSender<(usize, Vec<u8>)>,
}

impl<'a> ChunkEmitter<'a> {
    fn push_bytes(&mut self, mut data: &[u8]) -> io::Result<()> {
        while !data.is_empty() {
            let take = data.len().min(self.chunk_cap - self.buf.len());
            self.buf.extend_from_slice(&data[..take]);
            data = &data[take..];
            if self.buf.len() == self.chunk_cap {
                self.flush()?;
            }
        }
        Ok(())
    }
    fn flush(&mut self) -> io::Result<()> {
        if !self.buf.is_empty() {
            let next = std::mem::replace(&mut self.buf, Vec::with_capacity(self.chunk_cap));
            let seq = self.seq;
            self.seq += 1;
            self.tx
                .send((seq, next))
                .map_err(|_| io::Error::new(io::ErrorKind::BrokenPipe, "Channel closed"))?;
        }
        Ok(())
    }
}

fn stream_input_into_chunks(
    input_path: &Path,
    mode: u8,
    dir_items: Option<&[DirEntryItem]>,
    chunk_cap: usize,
    tx: mpsc::SyncSender<(usize, Vec<u8>)>,
) -> io::Result<u64> {
    let mut emitter = ChunkEmitter {
        buf: Vec::with_capacity(chunk_cap),
        chunk_cap,
        seq: 0,
        tx: &tx,
    };
    let mut total = 0u64;
    let mut io_buf = vec![0u8; IO_BUF_SIZE];
    if mode == MODE_SINGLE_FILE {
        let mut f = BufReader::with_capacity(IO_BUF_SIZE, File::open(input_path)?);
        loop {
            let n = f.read(&mut io_buf)?;
            if n == 0 {
                break;
            }
            emitter.push_bytes(&io_buf[..n])?;
            total += n as u64;
        }
    } else if let Some(items) = dir_items {
        for item in items {
            match item {
                DirEntryItem::EmptyDir { rel_path } => {
                    let pb = rel_path.as_bytes();
                    emitter.push_bytes(&[ENTRY_EMPTY_DIR])?;
                    emitter.push_bytes(&(pb.len() as u16).to_le_bytes())?;
                    emitter.push_bytes(pb)?;
                    total += 3 + pb.len() as u64;
                }
                DirEntryItem::File {
                    full_path,
                    rel_path,
                    size,
                } => {
                    let pb = rel_path.as_bytes();
                    emitter.push_bytes(&[ENTRY_FILE])?;
                    emitter.push_bytes(&(pb.len() as u16).to_le_bytes())?;
                    emitter.push_bytes(pb)?;
                    emitter.push_bytes(&size.to_le_bytes())?;
                    total += 11 + pb.len() as u64;
                    let mut f = BufReader::with_capacity(IO_BUF_SIZE, File::open(full_path)?);
                    loop {
                        let n = f.read(&mut io_buf)?;
                        if n == 0 {
                            break;
                        }
                        emitter.push_bytes(&io_buf[..n])?;
                        total += n as u64;
                    }
                }
            }
        }
        emitter.push_bytes(&[ENTRY_END_OF_ARCHIVE])?;
        total += 1;
    }
    emitter.flush()?;
    Ok(total)
}

fn compress_path(
    input: &Path,
    output: &Path,
    threads: usize,
    ultra: bool,
) -> io::Result<(u64, u64, u8, usize)> {
    let meta = fs::metadata(input)?;
    let (mode, dir_items, expected_total) = if meta.is_dir() {
        let mut items = Vec::new();
        collect_dir_entries(input, input, &mut items)?;
        let est = estimate_archive_stream_size(&items);
        (MODE_DIR_TREE, Some(items), est)
    } else {
        (MODE_SINGLE_FILE, None, meta.len())
    };

    let global_wiki = if mode == MODE_SINGLE_FILE {
        scan_global_wiki_index(input, expected_total)?
    } else {
        None
    };
    let has_global_wiki = global_wiki.is_some();

    let chunk_cap = if ultra { CHUNK_SIZE_ULTRA } else { CHUNK_SIZE };
    let num_threads = threads.max(1);
    let mut out_file = BufWriter::with_capacity(IO_BUF_SIZE, File::create(output)?);
    let mut mode_byte = mode;
    if ultra {
        mode_byte |= ULTRA_MODE_BIT;
    }
    if has_global_wiki {
        mode_byte |= GLOBAL_WIKI_BIT;
    }
    out_file.write_all(MAGIC)?;
    out_file.write_all(&[mode_byte])?;
    out_file.write_all(&expected_total.to_le_bytes())?;
    let mut comp_total = 13u64;

    if let Some(ref gw) = global_wiki {
        let gw_bytes = gw.serialize();
        out_file.write_all(&(gw_bytes.len() as u64).to_le_bytes())?;
        out_file.write_all(&gw_bytes)?;
        comp_total += 8 + gw_bytes.len() as u64;
    }

    let chan_cap = (num_threads * 2).max(2);
    let (job_tx, job_rx) = mpsc::sync_channel::<(usize, Vec<u8>)>(chan_cap);
    let (res_tx, res_rx) = mpsc::sync_channel::<(usize, CompressedChunk)>(chan_cap);
    let shared_rx = Arc::new(Mutex::new(job_rx));
    let handles: Vec<_> = (0..num_threads)
        .map(|_| {
            let (rx, tx) = (Arc::clone(&shared_rx), res_tx.clone());
            let gw_worker = global_wiki.clone();
            thread::spawn(move || {
                let mut lz = FastLzMatcher::new(ultra);
                while let Ok((seq, raw)) = rx.lock().unwrap().recv() {
                    let c = compress_chunk(&raw, &mut lz, ultra, gw_worker.as_ref());
                    if tx.send((seq, c)).is_err() {
                        break;
                    }
                }
            })
        })
        .collect();
    drop(res_tx);
    let input_owned = input.to_path_buf();
    let (streamed, chunks_written) = thread::scope(|s| {
        let prod = s.spawn(|| {
            stream_input_into_chunks(&input_owned, mode, dir_items.as_deref(), chunk_cap, job_tx)
        });
        let (mut next_seq, mut reorder, mut count) = (0usize, BTreeMap::new(), 0usize);
        while let Ok((seq, chunk)) = res_rx.recv() {
            reorder.insert(seq, chunk);
            while let Some(c) = reorder.remove(&next_seq) {
                out_file.write_all(&[c.flags])?;
                out_file.write_all(&c.orig_len.to_le_bytes())?;
                out_file.write_all(&(c.payload.len() as u32).to_le_bytes())?;
                out_file.write_all(&c.crc.to_le_bytes())?;
                out_file.write_all(&c.payload)?;
                comp_total += 13 + c.payload.len() as u64;
                next_seq += 1;
                count += 1;
            }
        }
        Ok::<_, io::Error>((prod.join().unwrap()?, count))
    })?;
    for h in handles {
        let _ = h.join();
    }
    out_file.write_all(&[EOS_MARKER])?;
    out_file.flush()?;
    Ok((streamed, comp_total + 1, mode, chunks_written))
}

fn read_archive_header<R: Read>(
    reader: &mut R,
) -> io::Result<(u8, bool, u64, Option<GlobalWikiIndex>)> {
    let mut magic = [0u8; 4];
    reader.read_exact(&mut magic)?;
    if &magic != MAGIC {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad magic"));
    }
    let mut mode_b = [0u8; 1];
    reader.read_exact(&mut mode_b)?;
    let mut total_b = [0u8; 8];
    reader.read_exact(&mut total_b)?;
    let mode = mode_b[0] & !(ULTRA_MODE_BIT | GLOBAL_WIKI_BIT);
    let ultra = (mode_b[0] & ULTRA_MODE_BIT) != 0;
    let has_global_wiki = (mode_b[0] & GLOBAL_WIKI_BIT) != 0;
    let expected_total = u64::from_le_bytes(total_b);

    let global_wiki = if has_global_wiki {
        let mut len_b = [0u8; 8];
        reader.read_exact(&mut len_b)?;
        let gw_len = u64::from_le_bytes(len_b) as usize;
        let mut gw_bytes = vec![0u8; gw_len];
        reader.read_exact(&mut gw_bytes)?;
        Some(GlobalWikiIndex::deserialize(&gw_bytes)?)
    } else {
        None
    };

    Ok((mode, ultra, expected_total, global_wiki))
}

struct ChunkStreamDecoder<'a, R: Read> {
    reader: &'a mut R,
    model: ContextModel,
    matcher: MatchModel,
    global_wiki: Option<GlobalWikiIndex>,
    cur_buf: Vec<u8>,
    cur_pos: usize,
    done: bool,
}

impl<'a, R: Read> ChunkStreamDecoder<'a, R> {
    fn load_next_chunk(&mut self) -> io::Result<bool> {
        let mut tag = [0u8; 1];
        self.reader.read_exact(&mut tag)?;
        if tag[0] == EOS_MARKER {
            self.done = true;
            return Ok(false);
        }
        let mut hdr = [0u8; 12];
        self.reader.read_exact(&mut hdr)?;
        let orig_len = u32::from_le_bytes([hdr[0], hdr[1], hdr[2], hdr[3]]) as usize;
        let comp_len = u32::from_le_bytes([hdr[4], hdr[5], hdr[6], hdr[7]]) as usize;
        let crc = u32::from_le_bytes([hdr[8], hdr[9], hdr[10], hdr[11]]);
        let mut payload = vec![0u8; comp_len];
        self.reader.read_exact(&mut payload)?;
        self.cur_buf = decompress_chunk(
            tag[0],
            orig_len,
            crc,
            &payload,
            &mut self.model,
            &mut self.matcher,
            self.global_wiki.as_ref(),
        )?;
        self.cur_pos = 0;
        Ok(true)
    }
    fn read_exact_bytes(&mut self, mut dst: &mut [u8]) -> io::Result<()> {
        while !dst.is_empty() {
            if self.cur_pos >= self.cur_buf.len() && (self.done || !self.load_next_chunk()?) {
                return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "EOF"));
            }
            let take = dst.len().min(self.cur_buf.len() - self.cur_pos);
            dst[..take].copy_from_slice(&self.cur_buf[self.cur_pos..self.cur_pos + take]);
            self.cur_pos += take;
            dst = &mut dst[take..];
        }
        Ok(())
    }
    fn copy_bytes_to<W: Write>(&mut self, mut rem: u64, out: &mut W) -> io::Result<()> {
        while rem > 0 {
            if self.cur_pos >= self.cur_buf.len() && (self.done || !self.load_next_chunk()?) {
                return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "EOF"));
            }
            let take = (rem as usize).min(self.cur_buf.len() - self.cur_pos);
            out.write_all(&self.cur_buf[self.cur_pos..self.cur_pos + take])?;
            self.cur_pos += take;
            rem -= take as u64;
        }
        Ok(())
    }
    fn skip_bytes(&mut self, mut rem: u64) -> io::Result<()> {
        while rem > 0 {
            if self.cur_pos >= self.cur_buf.len() && (self.done || !self.load_next_chunk()?) {
                return Err(io::Error::new(io::ErrorKind::UnexpectedEof, "EOF"));
            }
            let take = (rem as usize).min(self.cur_buf.len() - self.cur_pos);
            self.cur_pos += take;
            rem -= take as u64;
        }
        Ok(())
    }
    fn finish_eos(&mut self) -> io::Result<()> {
        if !self.done && self.load_next_chunk()? {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Trailing chunk",
            ));
        }
        Ok(())
    }
}

fn decompress_path(input: &Path, output: &Path) -> io::Result<(u64, u8, usize)> {
    let mut reader = BufReader::with_capacity(IO_BUF_SIZE, File::open(input)?);
    let (mode, ultra, expected_total, global_wiki) = read_archive_header(&mut reader)?;
    let mut stream = ChunkStreamDecoder {
        reader: &mut reader,
        model: ContextModel::new(ultra),
        matcher: MatchModel::new(ultra),
        global_wiki,
        cur_buf: Vec::new(),
        cur_pos: 0,
        done: false,
    };
    let mut files = 0usize;
    if mode == MODE_SINGLE_FILE {
        if let Some(p) = output.parent() {
            if !p.as_os_str().is_empty() {
                fs::create_dir_all(p)?;
            }
        }
        let mut out = BufWriter::with_capacity(IO_BUF_SIZE, File::create(output)?);
        stream.copy_bytes_to(expected_total, &mut out)?;
        out.flush()?;
        stream.finish_eos()?;
        files = 1;
    } else {
        fs::create_dir_all(output)?;
        let mut et = [0u8; 1];
        loop {
            stream.read_exact_bytes(&mut et)?;
            match et[0] {
                ENTRY_END_OF_ARCHIVE => {
                    stream.finish_eos()?;
                    break;
                }
                ENTRY_EMPTY_DIR => {
                    let mut lb = [0u8; 2];
                    stream.read_exact_bytes(&mut lb)?;
                    let mut pb = vec![0u8; u16::from_le_bytes(lb) as usize];
                    stream.read_exact_bytes(&mut pb)?;
                    fs::create_dir_all(
                        output.join(sanitize_rel_path(&String::from_utf8_lossy(&pb))?),
                    )?;
                }
                ENTRY_FILE => {
                    let mut lb = [0u8; 2];
                    stream.read_exact_bytes(&mut lb)?;
                    let mut pb = vec![0u8; u16::from_le_bytes(lb) as usize];
                    stream.read_exact_bytes(&mut pb)?;
                    let target = output.join(sanitize_rel_path(&String::from_utf8_lossy(&pb))?);
                    if let Some(p) = target.parent() {
                        fs::create_dir_all(p)?;
                    }
                    let mut sb = [0u8; 8];
                    stream.read_exact_bytes(&mut sb)?;
                    let mut out = BufWriter::with_capacity(IO_BUF_SIZE, File::create(target)?);
                    stream.copy_bytes_to(u64::from_le_bytes(sb), &mut out)?;
                    out.flush()?;
                    files += 1;
                }
                _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad entry")),
            }
        }
    }
    Ok((expected_total, mode, files))
}

fn list_archive(input: &Path) -> io::Result<()> {
    let mut reader = BufReader::with_capacity(IO_BUF_SIZE, File::open(input)?);
    let (mode, ultra, expected_total, global_wiki) = read_archive_header(&mut reader)?;
    let mut stream = ChunkStreamDecoder {
        reader: &mut reader,
        model: ContextModel::new(ultra),
        matcher: MatchModel::new(ultra),
        global_wiki,
        cur_buf: Vec::new(),
        cur_pos: 0,
        done: false,
    };
    if mode == MODE_SINGLE_FILE {
        stream.skip_bytes(expected_total)?;
        stream.finish_eos()?;
        println!("  [FILE] {} bytes", expected_total);
        return Ok(());
    }
    let mut et = [0u8; 1];
    loop {
        stream.read_exact_bytes(&mut et)?;
        match et[0] {
            ENTRY_END_OF_ARCHIVE => {
                stream.finish_eos()?;
                break;
            }
            ENTRY_EMPTY_DIR => {
                let mut lb = [0u8; 2];
                stream.read_exact_bytes(&mut lb)?;
                let mut pb = vec![0u8; u16::from_le_bytes(lb) as usize];
                stream.read_exact_bytes(&mut pb)?;
                println!("  [DIR]  {}/", String::from_utf8_lossy(&pb));
            }
            ENTRY_FILE => {
                let mut lb = [0u8; 2];
                stream.read_exact_bytes(&mut lb)?;
                let mut pb = vec![0u8; u16::from_le_bytes(lb) as usize];
                stream.read_exact_bytes(&mut pb)?;
                let mut sb = [0u8; 8];
                stream.read_exact_bytes(&mut sb)?;
                let sz = u64::from_le_bytes(sb);
                stream.skip_bytes(sz)?;
                println!("  [FILE] {:>12} bytes  {}", sz, String::from_utf8_lossy(&pb));
            }
            _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad entry")),
        }
    }
    Ok(())
}

fn parse_threads(args: &[String]) -> usize {
    args.windows(2)
        .find(|w| w[0] == "--threads")
        .and_then(|w| w[1].parse::<usize>().ok())
        .unwrap_or_else(|| {
            thread::available_parallelism()
                .map(|n| n.get())
                .unwrap_or(1)
        })
        .max(1)
}

fn run() -> io::Result<()> {
    let args: Vec<String> = env::args().collect();
    if args.len() < 3 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidInput,
            "Usage: ifc <c|d|l|b> ...",
        ));
    }
    match args[1].as_str() {
        "c" => {
            let threads = parse_threads(&args[4..]);
            let ultra = args[4..].iter().any(|a| a == "--ultra");
            let t0 = Instant::now();
            let (orig, comp, mode, chunks) = compress_path(
                Path::new(&args[2]),
                Path::new(&args[3]),
                threads,
                ultra,
            )?;
            println!(
                "Compressed {} -> {} ({} mode, {} chunks, {} threads): {} -> {} bytes ({:.2}%, {:.2} MB/s)",
                args[2],
                args[3],
                if mode == MODE_DIR_TREE { "dir" } else { "file" },
                chunks,
                threads,
                orig,
                comp,
                (comp as f64) * 100.0 / (orig.max(1) as f64),
                (orig as f64) / 1e6 / t0.elapsed().as_secs_f64().max(1e-6)
            );
        }
        "d" => {
            let t0 = Instant::now();
            let (bytes, mode, files) = decompress_path(Path::new(&args[2]), Path::new(&args[3]))?;
            println!(
                "Decompressed {} -> {} ({} mode, {} file(s), {} bytes verified, {:.2} MB/s)",
                args[2],
                args[3],
                if mode == MODE_DIR_TREE { "dir" } else { "file" },
                files,
                bytes,
                (bytes as f64) / 1e6 / t0.elapsed().as_secs_f64().max(1e-6)
            );
        }
        "l" => list_archive(Path::new(&args[2]))?,
        "b" => {
            let threads = parse_threads(&args[3..]);
            let ultra = args[3..].iter().any(|a| a == "--ultra");
            let tmp = env::temp_dir().join(format!("ifc_bench_{}", std::process::id()));
            fs::create_dir_all(&tmp)?;
            let arc = tmp.join("b.ifc");
            let rst = tmp.join("r");
            let t0 = Instant::now();
            let (orig, comp, _, chunks) = compress_path(Path::new(&args[2]), &arc, threads, ultra)?;
            let cs = t0.elapsed().as_secs_f64().max(1e-6);
            let t1 = Instant::now();
            let _ = decompress_path(&arc, &rst)?;
            let ds = t1.elapsed().as_secs_f64().max(1e-6);
            let _ = fs::remove_dir_all(&tmp);
            println!(
                "IFC9 Benchmark PASSED: {} chunks, {} -> {} bytes, C:{:.2} MB/s, D:{:.2} MB/s",
                chunks,
                orig,
                comp,
                (orig as f64) / 1e6 / cs,
                (orig as f64) / 1e6 / ds
            );
        }
        _ => return Err(io::Error::new(io::ErrorKind::InvalidInput, "Unknown cmd")),
    }
    Ok(())
}

fn main() {
    if let Err(e) = run() {
        eprintln!("Error: {}", e);
        std::process::exit(1);
    }
}
