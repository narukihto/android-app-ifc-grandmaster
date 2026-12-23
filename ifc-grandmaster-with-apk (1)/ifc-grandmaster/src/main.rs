mod deflate_codec;

use std::collections::{BTreeMap, HashMap};
use std::env;
use std::fs::{self, File};
use std::io::{self, BufReader, BufWriter, Read, Write};
use std::path::{Component, Path, PathBuf};
use std::sync::{mpsc, Arc, Condvar, Mutex};
use std::thread;
use std::time::Instant;

// ============================================================================
// FORMAT CONSTANTS (IFC9 + IFC-OMEGA + IFC-APOTHEOSIS, MOBILE-BOUNDED)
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
#[allow(dead_code)]
const FLAG_CM_V9: u8 = 9;
#[allow(dead_code)]
const FLAG_DICT_CM_V10: u8 = 10;
#[allow(dead_code)]
const FLAG_ZLIB_UNWRAP_V11: u8 = 11;
const FLAG_APOTHEOSIS: u8 = 12;
const FLAG_GRANDMASTER: u8 = 13;

const EOS_MARKER: u8 = 0xFF;

// Virtual Archive Entry Types
const ENTRY_FILE: u8 = 0;
const ENTRY_EMPTY_DIR: u8 = 1;
const ENTRY_END_OF_ARCHIVE: u8 = 2;

// Header Mode Bits
const ULTRA_MODE_BIT: u8 = 0x80;
const GLOBAL_WIKI_BIT: u8 = 0x40;
const APOTHEOSIS_BIT: u8 = 0x20;
const GRANDMASTER_MODE_BIT: u8 = 0x10;

// Chunking & RAM Caps (strict mobile heap budget)
const CHUNK_SIZE_STD: usize = 8 * 1024 * 1024;
const CHUNK_SIZE_ULTRA: usize = 32 * 1024 * 1024;
const CHUNK_SIZE_GRANDMASTER: usize = 32 * 1024 * 1024;
const BWT_BLOCK_SIZE_STD: usize = 8 * 1024 * 1024;
#[allow(dead_code)]
const BWT_BLOCK_SIZE_ULTRA: usize = 32 * 1024 * 1024;
const MAX_CONCURRENT_SAIS_WORKERS_STD: usize = 1;
const MAX_CONCURRENT_SAIS_WORKERS_ULTRA: usize = 2;
const IO_BUF_SIZE: usize = 256 * 1024;
const VERIFY_BUF_SIZE: usize = 256 * 1024;
const ESCAPE_BYTE: u8 = 0x1B;
const GM_DICT_MAX_ENTRIES: usize = 32_768;
const GM_DICT_SAMPLE_BYTES: usize = 64 * 1024 * 1024;
const GM_FREQ_CAP: usize = 1_500_000;
const GM_HEADER_SCAN_BYTES: usize = 128 * 1024 * 1024;
const GM_NEURAL_WEIGHTS_LEN: usize = 65_536;
const GM_TOKEN_MAX_CANDIDATES: usize = 16;
#[allow(dead_code)]
const GM_SIMHASH_WINDOW: usize = 1024;
const HIGH_ENTROPY_THRESHOLD: f64 = 7.65;
const ULTRA_HIGH_ENTROPY_THRESHOLD: f64 = 7.95;
const ULTRA_ENTROPY_BYPASS_MIN_BYTES: usize = 256 * 1024;
const PROBE_ENTROPY_THRESHOLD: f64 = 6.90;
const PROBE_SAMPLE_LEN: usize = 32 * 1024;

// Grandmaster Byte-Aligned Variable-Length Token Constants (100% Lossless)
const GM_ESC_BYTE: u8 = 0x1E;
const GM_TIER1_BASE: u8 = 0x80;
const GM_TIER1_COUNT: usize = 128;
const GM_TIER2_BASE: u8 = 0xC0;
const GM_TIER2_HIGH_SPAN: usize = 63;
const GM_TIER2_COUNT: usize = GM_TIER2_HIGH_SPAN * 256;
const GM_FOLD_TAG_TS: u8 = 0x01;
const GM_FOLD_TAG_ID: u8 = 0x02;
const GM_FOLD_MAX_SCAN: usize = 64;
const GM_LINK_MAX_SCAN: usize = 260;

// Apotheosis Index Limits (RAM-bounded for Android)
const APOTHEOSIS_MAX_TITLES: usize = 65_536;
const APOTHEOSIS_MAX_WORDS: usize = 16_384;
const APOTHEOSIS_ULTRA_MAX_WORDS: usize = 262_144;
const APOTHEOSIS_ULTRA_MAX_TITLES: usize = 262_144;
const GLOBAL_WIKI_MAX_TITLES: usize = 32_768;
const GLOBAL_WIKI_SCAN_BUF: usize = 1024 * 1024;

// Context Mixer Bounded Slot Counts
const MIXER_O1_SLOTS: usize = 256;
const MIXER_O2_SLOTS: usize = 4_096;
const MIXER_O6_SLOTS: usize = 8_192;
const MIXER_SKIP512_SLOTS: usize = 256;

// Apotheosis Structural Folding Opcodes (0x01..=0x16, escaped via 0x1B)
const OP_PAGE_OPEN: u8 = 0x01;
const OP_PAGE_CLOSE: u8 = 0x02;
const OP_REV_OPEN: u8 = 0x03;
const OP_REV_CLOSE: u8 = 0x04;
const OP_ID_OPEN: u8 = 0x05;
const OP_ID_CLOSE: u8 = 0x06;
const OP_TS_OPEN: u8 = 0x07;
const OP_TS_CLOSE: u8 = 0x08;
const OP_CONTRIB_OPEN: u8 = 0x09;
const OP_CONTRIB_CLOSE: u8 = 0x0A;
const OP_USER_OPEN: u8 = 0x0B;
const OP_USER_CLOSE: u8 = 0x0C;
const OP_TEXT_OPEN: u8 = 0x0D;
const OP_TEXT_CLOSE: u8 = 0x0E;
const OP_ARTICLE_LINK: u8 = 0x10;
const OP_TEMPLATE_FIELD: u8 = 0x11;
const OP_TRIGRAM_TOP1: u8 = 0x12;
const OP_TABLE_TRANSPOSE: u8 = 0x13;
const OP_TRIGRAM_TOP2: u8 = 0x14;
const OP_YEAR_DELTA: u8 = 0x15;
const OP_TS_DELTA: u8 = 0x16;

const TEMPLATE_FIELDS: &[&[u8]] = &[
    b"| title =",
    b"| url =",
    b"| date =",
    b"| author =",
    b"| publisher =",
    b"[[Category:",
    b"{{cite ",
    b"{{Infobox ",
];

const MORPH_PREFIXES: &[&[u8]] = &[b"inter-", b"un-", b"re-", b"dis-"];
const MORPH_SUFFIXES: &[&[u8]] = &[
    b"-tion", b"-ing", b"-ed", b"-ly", b"-ity", b"-ment", b"-ness",
];

// Layer 2: Zero-Escape Semantic VQ-WRT Constants
const VQ_TIER1_BASE: u8 = 0x80;
const VQ_TIER1_COUNT: usize = 96;
const VQ_TIER2_BASE: u8 = 0xE0;
const VQ_TIER2_PREFIXES: usize = 30;
const VQ_TIER2_COUNT: usize = VQ_TIER2_PREFIXES * 256;
const VQ_TIER3_BASE: u8 = 0xFE;
#[allow(dead_code)]
const VQ_MAX_TOKENS: usize = 16_384;
const VQ_ESC_BYTE: u8 = 0xFF;
#[allow(dead_code)]
const VQ_MIN_LEN: usize = 3;
#[allow(dead_code)]
const VQ_MAX_LEN: usize = 24;

// Legacy WRT / Dict Constants (Flags 5..=7)
const WRT_TIER1_BASE: u8 = 0x80;
const WRT_TIER1_COUNT: usize = 111;
const WRT_TIER2_BASE: u8 = 0xEF;
const WRT_ESC_BYTE: u8 = 0xFF;
const WORD_TIER1_MAX: usize = 127;
const DYN_DICT_TIER1: usize = 127;

// LZ77 Match Finder Constants
const LZ_HASH_BITS: usize = 20;
const LZ_MIN_MATCH: usize = 4;
const LZ_MAX_MATCH: usize = 273;
const LZ_MAX_DIST: usize = CHUNK_SIZE_ULTRA;
const LZ_CHAIN_LIMIT_STD: usize = 16;
const LZ_CHAIN_LIMIT_ULTRA: usize = 32;

// rANS Constants (Flags 6..=8)
const RANS_L: u32 = 1u32 << 23;
const RANS_SCALE_BITS: u32 = 12;
const RANS_SCALE: u32 = 1u32 << RANS_SCALE_BITS;
const MT_SUBBLOCK_SIZE: usize = 16 * 1024;
const BWT_NUM_TABLES: usize = 6;
const MT_ALPHABET_SIZE: usize = 258;
const OMEGA_ALPHA: usize = 258;
const OMEGA_SUBBLOCK: usize = 16_384;
const OMEGA_TABLES: usize = 6;

// RangeCoder64 + Fenwick258 Constants (FLAG_APOTHEOSIS & FLAG_GRANDMASTER)
const RC_ALPHA: usize = 258;
const RC_SCALE_BITS: u32 = 14;
const RC_SCALE: u32 = 1u32 << RC_SCALE_BITS;
const RC_BOTTOM: u64 = 1u64 << 48;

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

#[inline]
fn is_reserved_opcode(b: u8) -> bool {
    ((0x01..=0x1B).contains(&b) && !matches!(b, b'\t' | b'\n' | b'\r')) || b >= 0x80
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

#[inline]
fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h = 0xCBF2_9CE4_8422_2325u64;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0100_0000_01B3);
    }
    h
}

#[inline]
fn find_subslice(haystack: &[u8], needle: &[u8], start: usize) -> Option<usize> {
    if needle.is_empty() {
        return Some(start);
    }
    if start >= haystack.len() || haystack.len() - start < needle.len() {
        return None;
    }
    let first = needle[0];
    let end_limit = haystack.len() - needle.len();
    let mut pos = start;
    while pos <= end_limit {
        let rel = haystack[pos..=end_limit].iter().position(|&b| b == first)?;
        pos += rel;
        if &haystack[pos..pos + needle.len()] == needle {
            return Some(pos);
        }
        pos += 1;
    }
    None
}

#[inline]
fn find_subslice_bounded(
    haystack: &[u8],
    needle: &[u8],
    start: usize,
    max_scan: usize,
) -> Option<usize> {
    if needle.is_empty() {
        return Some(start);
    }
    if start >= haystack.len() || haystack.len() - start < needle.len() {
        return None;
    }
    let end_limit = (haystack.len() - needle.len()).min(start.saturating_add(max_scan));
    let first = needle[0];
    let mut pos = start;
    while pos <= end_limit {
        let rel = haystack[pos..=end_limit].iter().position(|&b| b == first)?;
        pos += rel;
        if &haystack[pos..pos + needle.len()] == needle {
            return Some(pos);
        }
        pos += 1;
    }
    None
}

// ============================================================================
// STRICT MOBILE RAM SEMAPHORE (1 IN STD, FULL NUM_THREADS IN ULTRA)
// ============================================================================

struct SaisSemaphore {
    active: Mutex<usize>,
    cvar: Condvar,
    max_active: usize,
}

impl SaisSemaphore {
    fn new(max_active: usize) -> Self {
        Self {
            active: Mutex::new(0),
            cvar: Condvar::new(),
            max_active: max_active.max(1),
        }
    }

    fn acquire(&self) -> SaisPermit<'_> {
        let mut guard = self.active.lock().unwrap();
        while *guard >= self.max_active {
            guard = self.cvar.wait(guard).unwrap();
        }
        *guard += 1;
        SaisPermit { sem: self }
    }
}

struct SaisPermit<'a> {
    sem: &'a SaisSemaphore,
}

impl<'a> Drop for SaisPermit<'a> {
    fn drop(&mut self) {
        let mut guard = self.sem.active.lock().unwrap();
        *guard = guard.saturating_sub(1);
        self.sem.cvar.notify_one();
    }
}

// ============================================================================
// GRANDMASTER GLOBAL DICTIONARY (4-BYTE INDEX + SHORT 2-3B INDEX + VAR-LEN)
// ============================================================================

#[derive(Clone)]
struct GrandmasterDict {
    entries: Arc<Vec<Vec<u8>>>,
    prefix4_index: Arc<HashMap<u32, Vec<u16>>>,
    short_index: Arc<HashMap<u32, Vec<u16>>>,
}

#[inline]
fn pack_prefix4(slice: &[u8]) -> u32 {
    let b0 = slice[0] as u32;
    let b1 = slice[1] as u32;
    let b2 = if slice.len() > 2 { slice[2] as u32 } else { 0 };
    let b3 = if slice.len() > 3 { slice[3] as u32 } else { 0 };
    (b0 << 24) | (b1 << 16) | (b2 << 8) | b3
}

impl GrandmasterDict {
    fn build(entries: Vec<Vec<u8>>) -> Self {
        let max_supported = GM_TIER1_COUNT + GM_TIER2_COUNT;
        let capped = entries.len().min(GM_DICT_MAX_ENTRIES).min(max_supported);
        let entries: Vec<Vec<u8>> = entries
            .into_iter()
            .take(capped)
            .filter(|w| w.len() >= 2 && w.len() <= 255)
            .collect();

        let mut prefix4_index: HashMap<u32, Vec<u16>> = HashMap::with_capacity(entries.len());
        let mut short_index: HashMap<u32, Vec<u16>> = HashMap::new();

        for (i, w) in entries.iter().enumerate() {
            if w.len() >= 4 {
                let key = pack_prefix4(w);
                prefix4_index.entry(key).or_default().push(i as u16);
            } else {
                let key = pack_prefix4(w);
                short_index.entry(key).or_default().push(i as u16);
            }
        }

        for bucket in prefix4_index.values_mut() {
            if bucket.len() > 1 {
                bucket.sort_unstable_by(|&a, &b| {
                    entries[b as usize]
                        .len()
                        .cmp(&entries[a as usize].len())
                        .then_with(|| a.cmp(&b))
                });
            }
            bucket.truncate(GM_TOKEN_MAX_CANDIDATES);
        }
        for bucket in short_index.values_mut() {
            if bucket.len() > 1 {
                bucket.sort_unstable_by(|&a, &b| {
                    entries[b as usize]
                        .len()
                        .cmp(&entries[a as usize].len())
                        .then_with(|| a.cmp(&b))
                });
            }
            bucket.truncate(GM_TOKEN_MAX_CANDIDATES);
        }

        Self {
            entries: Arc::new(entries),
            prefix4_index: Arc::new(prefix4_index),
            short_index: Arc::new(short_index),
        }
    }

    fn serialize(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(64 * 1024);
        out.extend_from_slice(b"GMDT");
        push_varint(&mut out, self.entries.len() as u64);
        for w in self.entries.iter() {
            out.push(w.len() as u8);
            out.extend_from_slice(w);
        }
        let c = crc32(&out);
        out.extend_from_slice(&c.to_le_bytes());
        out
    }

    fn deserialize(data: &[u8]) -> io::Result<Self> {
        if data.len() < 9 || &data[0..4] != b"GMDT" {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Bad GrandmasterDict header",
            ));
        }
        let body = &data[..data.len() - 4];
        let expected_crc = u32::from_le_bytes([
            data[data.len() - 4],
            data[data.len() - 3],
            data[data.len() - 2],
            data[data.len() - 1],
        ]);
        if crc32(body) != expected_crc {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "GrandmasterDict CRC32 mismatch",
            ));
        }
        let mut off = 4usize;
        let count = read_varint(body, &mut off)? as usize;
        if count > GM_DICT_MAX_ENTRIES {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "GrandmasterDict entry count overflow",
            ));
        }
        let mut entries = Vec::with_capacity(count);
        for _ in 0..count {
            if off >= body.len() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Truncated GrandmasterDict entry len",
                ));
            }
            let wlen = body[off] as usize;
            off += 1;
            if off + wlen > body.len() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Truncated GrandmasterDict entry bytes",
                ));
            }
            entries.push(body[off..off + wlen].to_vec());
            off += wlen;
        }
        Ok(Self::build(entries))
    }
}

#[inline]
fn insert_bounded_freq(freq: &mut HashMap<Vec<u8>, u32>, key: &[u8]) {
    if let Some(c) = freq.get_mut(key) {
        *c = c.saturating_add(1);
        return;
    }
    if freq.len() >= GM_FREQ_CAP {
        freq.retain(|_, &mut c| c > 1);
        if freq.len() >= GM_FREQ_CAP {
            return;
        }
    }
    freq.insert(key.to_vec(), 1);
}

fn scan_grandmaster_dict(path: &Path, file_size: u64) -> io::Result<Option<GrandmasterDict>> {
    eprintln!("[GM Init] Scanning dictionary...");
    let _ = io::stderr().flush();
    let t_dict = Instant::now();
    if file_size < 4096 {
        return Ok(None);
    }
    let mut stream = BufReader::with_capacity(GLOBAL_WIKI_SCAN_BUF, File::open(path)?);
    let mut freq: HashMap<Vec<u8>, u32> = HashMap::with_capacity(65_536);
    let mut chunk = vec![0u8; GLOBAL_WIKI_SCAN_BUF];
    let mut carry: Vec<u8> = Vec::with_capacity(8192);
    let mut sampled_bytes = 0usize;

    let seed_phrases: &[&[u8]] = &[
        b" of the ",
        b" in the ",
        b" and the ",
        b"[[Category:",
        b"</text>",
    ];

    loop {
        if sampled_bytes >= GM_DICT_SAMPLE_BYTES {
            break;
        }
        let to_read = chunk.len().min(GM_DICT_SAMPLE_BYTES - sampled_bytes);
        let n = stream.read(&mut chunk[..to_read])?;
        if n == 0 {
            break;
        }
        sampled_bytes += n;
        carry.extend_from_slice(&chunk[..n]);

        let mut word_spans: Vec<(usize, usize)> = Vec::with_capacity(2048);
        let mut i = 0usize;
        while i < carry.len() {
            if carry[i].is_ascii_alphanumeric() {
                let start = i;
                while i < carry.len() && (carry[i].is_ascii_alphanumeric() || carry[i] == b'_') {
                    i += 1;
                }
                let end = i;
                let tok = &carry[start..end];
                if tok.len() >= 3 && tok.len() <= 64 {
                    insert_bounded_freq(&mut freq, tok);
                }
                word_spans.push((start, end));
            } else {
                i += 1;
            }
        }

        let w_len = word_spans.len();
        for idx in 0..w_len {
            let base_start = word_spans[idx].0;
            let p_start = if base_start > 0 && carry[base_start - 1] == b' ' {
                base_start - 1
            } else {
                base_start
            };
            let max_span = (idx + 5).min(w_len);
            for end_idx in (idx + 1)..max_span {
                let raw_end = word_spans[end_idx].1;
                if raw_end - p_start > 128 {
                    break;
                }
                let p_end = if raw_end < carry.len() && carry[raw_end] == b' ' {
                    raw_end + 1
                } else {
                    raw_end
                };
                if p_end - p_start >= 6 && p_end - p_start <= 128 {
                    insert_bounded_freq(&mut freq, &carry[p_start..p_end]);
                }
            }
        }

        for &sp in seed_phrases {
            let mut pos = 0usize;
            while let Some(hit) = find_subslice(&carry, sp, pos) {
                insert_bounded_freq(&mut freq, sp);
                pos = hit + sp.len();
            }
        }

        if carry.len() > 512 {
            let keep = carry.len() - 512;
            carry.drain(..keep);
        }
    }

    freq.retain(|_, &mut c| c > 1);
    if freq.is_empty() {
        return Ok(None);
    }

    let mut ranked: Vec<(Vec<u8>, u32, usize)> = freq
        .into_iter()
        .map(|(w, c)| {
            let savings = (c as usize).saturating_mul(w.len().saturating_sub(2));
            (w, c, savings)
        })
        .collect();
    drop(carry);
    ranked.sort_unstable_by(|a, b| {
        b.2.cmp(&a.2)
            .then_with(|| b.1.cmp(&a.1))
            .then_with(|| b.0.len().cmp(&a.0.len()))
            .then_with(|| a.0.cmp(&b.0))
    });
    ranked.truncate(GM_TIER1_COUNT + GM_TIER2_COUNT);
    let entries: Vec<Vec<u8>> = ranked.into_iter().map(|(w, _, _)| w).collect();
    let dict = GrandmasterDict::build(entries);
    eprintln!(
        "[GM Init] Dictionary built ({} entries) in {:.2}s. Starting chunks...",
        dict.entries.len(),
        t_dict.elapsed().as_secs_f64()
    );
    let _ = io::stderr().flush();
    Ok(Some(dict))
}

#[allow(dead_code)]
#[inline]
fn is_gm_token_boundary(folded: &[u8], i: usize) -> bool {
    if i == 0 {
        return true;
    }
    let cur = folded[i];
    if matches!(cur, b'<' | b'[' | b'{') {
        return true;
    }
    let prev = folded[i - 1];
    prev.is_ascii_whitespace() || prev.is_ascii_punctuation()
}

// ============================================================================
// 2. FAST BOUNDED XML/TIMESTAMP FOLD (< 0.4s FOR 32 MiB, 100% REVERSIBLE)
// ============================================================================

#[allow(dead_code)]
fn gm_fast_fold_xml(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len());
    let mut last_ts: u64 = 0;
    let mut last_id: u64 = 0;
    let mut pos = 0usize;
    let n = raw.len();

    while pos < n {
        if raw[pos..].starts_with(b"<timestamp>") {
            let body_start = pos + b"<timestamp>".len();
            if let Some(end_rel) =
                find_subslice_bounded(raw, b"</timestamp>", body_start, GM_FOLD_MAX_SCAN)
            {
                let ts_bytes = &raw[body_start..end_rel];
                if let Some(epoch) = parse_iso_timestamp_epoch(ts_bytes) {
                    if format_iso_timestamp_epoch(epoch).as_slice() == ts_bytes {
                        let diff = epoch.wrapping_sub(last_ts);
                        last_ts = epoch;
                        out.extend_from_slice(b"<timestamp>");
                        out.push(GM_ESC_BYTE);
                        out.push(GM_FOLD_TAG_TS);
                        push_varint(&mut out, diff);
                        out.extend_from_slice(b"</timestamp>");
                        pos = end_rel + b"</timestamp>".len();
                        continue;
                    }
                }
            }
        } else if raw[pos..].starts_with(b"<id>") {
            let body_start = pos + b"<id>".len();
            if let Some(end_rel) =
                find_subslice_bounded(raw, b"</id>", body_start, GM_FOLD_MAX_SCAN)
            {
                let id_bytes = &raw[body_start..end_rel];
                if !id_bytes.is_empty() && id_bytes.iter().all(|b| b.is_ascii_digit()) {
                    if let Ok(s) = std::str::from_utf8(id_bytes) {
                        if let Ok(val) = s.parse::<u64>() {
                            let diff = val.wrapping_sub(last_id);
                            last_id = val;
                            out.extend_from_slice(b"<id>");
                            out.push(GM_ESC_BYTE);
                            out.push(GM_FOLD_TAG_ID);
                            push_varint(&mut out, diff);
                            out.extend_from_slice(b"</id>");
                            pos = end_rel + b"</id>".len();
                            continue;
                        }
                    }
                }
            }
        }

        let b = raw[pos];
        if b == GM_ESC_BYTE {
            out.push(GM_ESC_BYTE);
            out.push(GM_ESC_BYTE);
        } else {
            out.push(b);
        }
        pos += 1;
    }

    out
}

fn gm_fast_unfold_xml(folded: &[u8]) -> io::Result<Vec<u8>> {
    let mut out = Vec::with_capacity(folded.len() + 1024);
    let mut last_ts: u64 = 0;
    let mut last_id: u64 = 0;
    let mut pos = 0usize;
    let n = folded.len();

    while pos < n {
        let b = folded[pos];
        if b != GM_ESC_BYTE {
            out.push(b);
            pos += 1;
            continue;
        }
        pos += 1;
        if pos >= n {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Truncated GM XML fold escape",
            ));
        }
        let tag = folded[pos];
        pos += 1;
        match tag {
            GM_ESC_BYTE => out.push(GM_ESC_BYTE),
            GM_FOLD_TAG_TS => {
                let diff = read_varint(folded, &mut pos)?;
                last_ts = last_ts.wrapping_add(diff);
                out.extend_from_slice(&format_iso_timestamp_epoch(last_ts));
            }
            GM_FOLD_TAG_ID => {
                let diff = read_varint(folded, &mut pos)?;
                last_id = last_id.wrapping_add(diff);
                out.extend_from_slice(last_id.to_string().as_bytes());
            }
            _ => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Unknown GM XML fold tag",
                ));
            }
        }
    }

    Ok(out)
}

// ============================================================================
// 1. BYTE-ALIGNED VARIABLE-LENGTH TOKENS (100% LOSSLESS, LEGACY BACKCOMPAT)
// ============================================================================

#[allow(dead_code)]
fn grandmaster_tokenize(folded: &[u8], dict: Option<&GrandmasterDict>) -> Vec<u8> {
    let mut out = Vec::with_capacity(folded.len() / 2 + 1024);
    let mut i = 0usize;
    let n = folded.len();

    let p4_opt = dict.map(|d| d.prefix4_index.as_ref());
    let short_opt = dict.map(|d| d.short_index.as_ref());
    let entries_opt = dict.map(|d| d.entries.as_slice());

    while i < n {
        if let (Some(p4_index), Some(short_index), Some(entries)) =
            (p4_opt, short_opt, entries_opt)
        {
            if is_gm_token_boundary(folded, i) && i + 1 < n {
                let rem = &folded[i..];
                let mut matched: Option<usize> = None;

                if rem.len() >= 4 {
                    let key4 = pack_prefix4(rem);
                    if let Some(bucket) = p4_index.get(&key4) {
                        for &id in bucket.iter().take(GM_TOKEN_MAX_CANDIDATES) {
                            let idx = id as usize;
                            if idx < GM_TIER1_COUNT + GM_TIER2_COUNT {
                                let pat = &entries[idx];
                                if pat.len() <= rem.len() && rem.starts_with(pat) {
                                    matched = Some(idx);
                                    break;
                                }
                            }
                        }
                    }
                }

                if matched.is_none() {
                    let key_short = pack_prefix4(&rem[..rem.len().min(3)]);
                    if let Some(bucket) = short_index.get(&key_short) {
                        for &id in bucket.iter().take(GM_TOKEN_MAX_CANDIDATES) {
                            let idx = id as usize;
                            if idx < GM_TIER1_COUNT + GM_TIER2_COUNT {
                                let pat = &entries[idx];
                                if pat.len() <= rem.len() && rem.starts_with(pat) {
                                    matched = Some(idx);
                                    break;
                                }
                            }
                        }
                    }
                }

                if let Some(id) = matched {
                    let plen = entries[id].len();
                    if id < GM_TIER1_COUNT {
                        out.push(GM_TIER1_BASE | (id as u8));
                    } else {
                        let t2 = id - GM_TIER1_COUNT;
                        let hi = (t2 >> 8) as u8;
                        let lo = (t2 & 0xFF) as u8;
                        out.push(GM_TIER2_BASE + hi);
                        out.push(lo);
                    }
                    i += plen;
                    continue;
                }
            }
        }

        let b = folded[i];
        if b < 0x80 && b != GM_ESC_BYTE {
            out.push(b);
        } else {
            out.push(GM_ESC_BYTE);
            out.push(b);
        }
        i += 1;
    }

    out
}

fn grandmaster_untokenize(stream: &[u8], dict: Option<&GrandmasterDict>) -> io::Result<Vec<u8>> {
    let mut out = Vec::with_capacity(stream.len() + 1024);
    let mut i = 0usize;
    let n = stream.len();

    while i < n {
        let b = stream[i];
        if b < 0x80 {
            if b == GM_ESC_BYTE {
                i += 1;
                if i >= n {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "Truncated GM escape byte",
                    ));
                }
                out.push(stream[i]);
                i += 1;
            } else {
                out.push(b);
                i += 1;
            }
        } else if b < GM_TIER2_BASE {
            let id = (b - GM_TIER1_BASE) as usize;
            let d = dict.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Missing GrandmasterDict for Tier 1 token",
                )
            })?;
            let phrase = d.entries.get(id).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "Bad GM Tier 1 token ID")
            })?;
            out.extend_from_slice(phrase);
            i += 1;
        } else if b < 0xFF {
            let hi = (b - GM_TIER2_BASE) as usize;
            i += 1;
            if i >= n {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Truncated GM Tier 2 token",
                ));
            }
            let lo = stream[i] as usize;
            i += 1;
            let id = GM_TIER1_COUNT + (hi << 8) + lo;
            let d = dict.ok_or_else(|| {
                io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Missing GrandmasterDict for Tier 2 token",
                )
            })?;
            let phrase = d.entries.get(id).ok_or_else(|| {
                io::Error::new(io::ErrorKind::InvalidData, "Bad GM Tier 2 token ID")
            })?;
            out.extend_from_slice(phrase);
        } else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Reserved GM token byte 0xFF",
            ));
        }
    }

    Ok(out)
}

// ============================================================================
// STAGE 1: APOTHEOSIS HEADER (262K FRONT-CODED TITLES + 262K MORPH VQ-WRT)
// ============================================================================

#[derive(Clone)]
struct ApotheosisHeader {
    title_to_id: Arc<HashMap<Vec<u8>, u32>>,
    id_to_title: Arc<Vec<Vec<u8>>>,
    morph_vocab: Arc<Vec<Vec<u8>>>,
    word_to_id: Arc<HashMap<Vec<u8>, u16>>,
}

impl ApotheosisHeader {
    fn build(titles: Vec<Vec<u8>>, morph_vocab: Vec<Vec<u8>>) -> Self {
        let mut title_to_id =
            HashMap::with_capacity(titles.len().min(APOTHEOSIS_ULTRA_MAX_TITLES) * 2);
        for (i, t) in titles.iter().enumerate() {
            title_to_id.entry(t.clone()).or_insert(i as u32);
        }
        let mut word_to_id =
            HashMap::with_capacity(morph_vocab.len().min(APOTHEOSIS_ULTRA_MAX_WORDS) * 2);
        for (i, w) in morph_vocab.iter().enumerate() {
            word_to_id.entry(w.clone()).or_insert(i as u16);
        }
        Self {
            title_to_id: Arc::new(title_to_id),
            id_to_title: Arc::new(titles),
            morph_vocab: Arc::new(morph_vocab),
            word_to_id: Arc::new(word_to_id),
        }
    }

    fn serialize(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(256 * 1024);
        out.extend_from_slice(b"APTH");
        push_varint(&mut out, self.id_to_title.len() as u64);
        let mut prev: &[u8] = &[];
        for t in self.id_to_title.iter() {
            let max_p = prev.len().min(t.len()).min(255);
            let mut prefix = 0usize;
            while prefix < max_p && prev[prefix] == t[prefix] {
                prefix += 1;
            }
            let suffix = &t[prefix..];
            push_varint(&mut out, prefix as u64);
            push_varint(&mut out, suffix.len() as u64);
            out.extend_from_slice(suffix);
            prev = t.as_slice();
        }
        push_varint(&mut out, self.morph_vocab.len() as u64);
        for w in self.morph_vocab.iter() {
            push_varint(&mut out, w.len() as u64);
            out.extend_from_slice(w);
        }
        let c = crc32(&out);
        out.extend_from_slice(&c.to_le_bytes());
        out
    }

    fn deserialize(data: &[u8]) -> io::Result<Self> {
        if data.len() < 10 || &data[0..4] != b"APTH" {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Bad ApotheosisHeader",
            ));
        }
        let body = &data[..data.len() - 4];
        let expected_crc = u32::from_le_bytes([
            data[data.len() - 4],
            data[data.len() - 3],
            data[data.len() - 2],
            data[data.len() - 1],
        ]);
        if crc32(body) != expected_crc {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "ApotheosisHeader CRC32 mismatch",
            ));
        }
        let mut off = 4usize;
        let t_count = read_varint(body, &mut off)? as usize;
        if t_count > APOTHEOSIS_ULTRA_MAX_TITLES * 2 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Title count overflow",
            ));
        }
        let mut titles = Vec::with_capacity(t_count);
        let mut prev: Vec<u8> = Vec::new();
        for _ in 0..t_count {
            let prefix = read_varint(body, &mut off)? as usize;
            let suffix_len = read_varint(body, &mut off)? as usize;
            if prefix > prev.len() || off + suffix_len > body.len() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Corrupt front-coded title",
                ));
            }
            let mut cur = Vec::with_capacity(prefix + suffix_len);
            cur.extend_from_slice(&prev[..prefix]);
            cur.extend_from_slice(&body[off..off + suffix_len]);
            off += suffix_len;
            prev = cur.clone();
            titles.push(cur);
        }
        let w_count = read_varint(body, &mut off)? as usize;
        if w_count > APOTHEOSIS_ULTRA_MAX_WORDS * 2 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Morph vocab overflow",
            ));
        }
        let mut morph_vocab = Vec::with_capacity(w_count);
        for _ in 0..w_count {
            let wlen = read_varint(body, &mut off)? as usize;
            if off + wlen > body.len() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Corrupt morph word",
                ));
            }
            morph_vocab.push(body[off..off + wlen].to_vec());
            off += wlen;
        }
        Ok(Self::build(titles, morph_vocab))
    }
}

fn split_morphological_tokens<'a>(tok: &'a [u8], out: &mut Vec<&'a [u8]>) {
    let mut cur = tok;
    for &p in MORPH_PREFIXES {
        if cur.len() > p.len() + 2 && cur.starts_with(p) {
            out.push(p);
            cur = &cur[p.len()..];
            break;
        }
    }
    let mut suffix_hit: Option<&'a [u8]> = None;
    for &s in MORPH_SUFFIXES {
        if cur.len() > s.len() + 2 && cur.ends_with(s) {
            suffix_hit = Some(s);
            cur = &cur[..cur.len() - s.len()];
            break;
        }
    }
    out.push(cur);
    if let Some(s) = suffix_hit {
        out.push(s);
    }
}

#[inline]
fn insert_bounded_u32_freq(freq: &mut HashMap<Vec<u8>, u32>, key: &[u8]) {
    if let Some(c) = freq.get_mut(key) {
        *c = c.saturating_add(1);
        return;
    }
    if freq.len() >= GM_FREQ_CAP {
        freq.retain(|_, &mut c| c > 1);
        if freq.len() >= GM_FREQ_CAP {
            return;
        }
    }
    freq.insert(key.to_vec(), 1);
}

fn scan_apotheosis_header_bounded(
    path: &Path,
    file_size: u64,
    max_scan_bytes: usize,
) -> io::Result<Option<ApotheosisHeader>> {
    let t_hdr = Instant::now();
    eprintln!(
        "[GM Init] Scanning bounded ApotheosisHeader (cap={} MiB)...",
        max_scan_bytes / (1024 * 1024)
    );
    let _ = io::stderr().flush();

    if file_size < 1024 * 1024 {
        return Ok(None);
    }
    let max_titles = APOTHEOSIS_ULTRA_MAX_TITLES;
    let max_words = APOTHEOSIS_ULTRA_MAX_WORDS;

    let mut reader = BufReader::with_capacity(GLOBAL_WIKI_SCAN_BUF, File::open(path)?);
    let mut probe = vec![0u8; 64 * 1024];
    let pn = reader.read(&mut probe)?;
    if !is_wiki_xml_chunk(&probe[..pn]) {
        return Ok(None);
    }

    let mut stream = BufReader::with_capacity(GLOBAL_WIKI_SCAN_BUF, File::open(path)?);
    let mut title_freq: HashMap<Vec<u8>, u32> = HashMap::with_capacity(65_536);
    let mut word_freq: HashMap<Vec<u8>, u32> = HashMap::with_capacity(65_536);
    let mut word_simhash: HashMap<Vec<u8>, u64> = HashMap::with_capacity(65_536);

    let mut chunk = vec![0u8; GLOBAL_WIKI_SCAN_BUF];
    let mut carry: Vec<u8> = Vec::with_capacity(16_384);
    let mut prev_tok_h = 0u64;
    let mut scanned = 0usize;

    loop {
        if scanned >= max_scan_bytes {
            break;
        }
        let to_read = chunk.len().min(max_scan_bytes - scanned);
        let n = stream.read(&mut chunk[..to_read])?;
        if n == 0 {
            break;
        }
        scanned += n;
        carry.extend_from_slice(&chunk[..n]);

        let mut pos = 0usize;
        while let Some(start) = find_subslice(&carry, b"<title>", pos) {
            let after = start + 7;
            if let Some(end) = find_subslice_bounded(&carry, b"</title>", after, 512) {
                let title = &carry[after..end];
                if !title.is_empty() && title.len() <= 256 {
                    insert_bounded_u32_freq(&mut title_freq, title);
                }
                pos = end + 8;
            } else {
                break;
            }
        }

        let mut i = 0usize;
        let mut parts: Vec<&[u8]> = Vec::with_capacity(3);
        while i < carry.len() {
            if carry[i].is_ascii_alphanumeric() {
                let start = i;
                while i < carry.len() && (carry[i].is_ascii_alphanumeric() || carry[i] == b'-') {
                    i += 1;
                }
                let raw_tok = &carry[start..i];
                if raw_tok.len() >= 3 && raw_tok.len() <= 32 {
                    parts.clear();
                    split_morphological_tokens(raw_tok, &mut parts);
                    for p in parts.iter() {
                        let h = fnv1a_64(p);
                        let ctx = h ^ prev_tok_h.rotate_left(13);
                        prev_tok_h = h;
                        let existed = word_freq.contains_key(*p);
                        insert_bounded_u32_freq(&mut word_freq, p);
                        if existed || word_freq.len() < GM_FREQ_CAP {
                            let sh = word_simhash.entry(p.to_vec()).or_insert(0);
                            *sh ^= ctx;
                        }
                    }
                }
            } else {
                i += 1;
            }
        }

        if carry.len() > 4096 {
            let keep = carry.len() - 4096;
            carry.drain(..keep);
        }
    }

    drop(carry);
    drop(chunk);

    if title_freq.len() < 8 {
        return Ok(None);
    }

    title_freq.retain(|_, &mut c| c > 1);
    let mut ranked_titles: Vec<(Vec<u8>, u32)> = title_freq.into_iter().collect();
    ranked_titles.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    ranked_titles.truncate(max_titles);
    let mut titles: Vec<Vec<u8>> = ranked_titles.into_iter().map(|(t, _)| t).collect();
    titles.sort_unstable();
    drop(ranked_titles);

    word_freq.retain(|_, &mut c| c > 1);
    let mut ranked_words: Vec<(u64, u32, Vec<u8>)> = word_freq
        .into_iter()
        .map(|(w, c)| {
            let sh = word_simhash.get(&w).copied().unwrap_or(0);
            (sh, c, w)
        })
        .collect();
    drop(word_simhash);
    ranked_words.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.2.cmp(&b.2)));
    ranked_words.truncate(max_words);
    ranked_words.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)));
    let morph_vocab: Vec<Vec<u8>> = ranked_words.into_iter().map(|(_, _, w)| w).collect();
    drop(ranked_words);

    let hdr = ApotheosisHeader::build(titles, morph_vocab);
    eprintln!(
        "[GM Init] ApotheosisHeader built ({} titles, {} words) in {:.2}s",
        hdr.id_to_title.len(),
        hdr.morph_vocab.len(),
        t_hdr.elapsed().as_secs_f64()
    );
    let _ = io::stderr().flush();
    Ok(Some(hdr))
}

fn scan_apotheosis_header(
    path: &Path,
    file_size: u64,
    ultra: bool,
) -> io::Result<Option<ApotheosisHeader>> {
    if file_size < 1024 * 1024 {
        return Ok(None);
    }
    let max_titles = if ultra {
        APOTHEOSIS_ULTRA_MAX_TITLES
    } else {
        APOTHEOSIS_MAX_TITLES
    };
    let max_words = if ultra {
        APOTHEOSIS_ULTRA_MAX_WORDS
    } else {
        APOTHEOSIS_MAX_WORDS
    };

    let mut reader = BufReader::with_capacity(GLOBAL_WIKI_SCAN_BUF, File::open(path)?);
    let mut probe = vec![0u8; 64 * 1024];
    let pn = reader.read(&mut probe)?;
    if !is_wiki_xml_chunk(&probe[..pn]) {
        return Ok(None);
    }

    let mut stream = BufReader::with_capacity(GLOBAL_WIKI_SCAN_BUF, File::open(path)?);
    let mut title_freq: HashMap<Vec<u8>, u32> = HashMap::with_capacity(max_titles);
    let mut word_freq: HashMap<Vec<u8>, u32> = HashMap::with_capacity(max_words);
    let mut word_simhash: HashMap<Vec<u8>, u64> = HashMap::with_capacity(max_words);

    let mut chunk = vec![0u8; GLOBAL_WIKI_SCAN_BUF];
    let mut carry: Vec<u8> = Vec::with_capacity(16_384);
    let mut prev_tok_h = 0u64;

    loop {
        let n = stream.read(&mut chunk)?;
        if n == 0 {
            break;
        }
        carry.extend_from_slice(&chunk[..n]);
        let mut pos = 0usize;
        while let Some(start) = find_subslice(&carry, b"<title>", pos) {
            let after = start + 7;
            if let Some(end) = find_subslice(&carry, b"</title>", after) {
                let title = &carry[after..end];
                if !title.is_empty() && title.len() <= 256 {
                    if title_freq.len() < max_titles * 2 || title_freq.contains_key(title) {
                        *title_freq.entry(title.to_vec()).or_insert(0) += 1;
                    }
                }
                pos = end + 8;
            } else {
                break;
            }
        }

        let mut i = 0usize;
        let mut parts: Vec<&[u8]> = Vec::with_capacity(3);
        while i < carry.len() {
            if carry[i].is_ascii_alphanumeric() {
                let start = i;
                while i < carry.len() && (carry[i].is_ascii_alphanumeric() || carry[i] == b'-') {
                    i += 1;
                }
                let raw_tok = &carry[start..i];
                if raw_tok.len() >= 3 && raw_tok.len() <= 32 {
                    parts.clear();
                    split_morphological_tokens(raw_tok, &mut parts);
                    for p in parts.iter() {
                        let h = fnv1a_64(p);
                        let ctx = h ^ prev_tok_h.rotate_left(13);
                        prev_tok_h = h;
                        if word_freq.len() < max_words * 2 || word_freq.contains_key(*p) {
                            *word_freq.entry(p.to_vec()).or_insert(0) += 1;
                            let sh = word_simhash.entry(p.to_vec()).or_insert(0);
                            *sh ^= ctx;
                        }
                    }
                }
            } else {
                i += 1;
            }
        }

        if carry.len() > 4096 {
            let keep = carry.len() - 4096;
            carry.drain(..keep);
        }
    }

    if title_freq.len() < 8 {
        return Ok(None);
    }

    let mut ranked_titles: Vec<(Vec<u8>, u32)> = title_freq.into_iter().collect();
    ranked_titles.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    ranked_titles.truncate(max_titles);
    let mut titles: Vec<Vec<u8>> = ranked_titles.into_iter().map(|(t, _)| t).collect();
    titles.sort_unstable();

    let mut ranked_words: Vec<(u64, u32, Vec<u8>)> = word_freq
        .into_iter()
        .filter(|(_, c)| *c >= 2)
        .map(|(w, c)| {
            let sh = word_simhash.get(&w).copied().unwrap_or(0);
            (sh, c, w)
        })
        .collect();
    ranked_words.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.2.cmp(&b.2)));
    ranked_words.truncate(max_words);
    ranked_words.sort_unstable_by(|a, b| a.0.cmp(&b.0).then_with(|| b.1.cmp(&a.1)));
    let morph_vocab: Vec<Vec<u8>> = ranked_words.into_iter().map(|(_, _, w)| w).collect();

    Ok(Some(ApotheosisHeader::build(titles, morph_vocab)))
}

#[derive(Clone)]
#[allow(dead_code)]
struct GlobalWikiIndex {
    title_to_id: Arc<HashMap<Vec<u8>, u32>>,
    id_to_title: Arc<Vec<Vec<u8>>>,
}

#[allow(dead_code)]
impl GlobalWikiIndex {
    fn from_titles(titles: Vec<Vec<u8>>) -> Self {
        let mut map = HashMap::with_capacity(titles.len().min(GLOBAL_WIKI_MAX_TITLES) * 2);
        for (i, t) in titles.iter().enumerate() {
            map.entry(t.clone()).or_insert(i as u32);
        }
        Self {
            title_to_id: Arc::new(map),
            id_to_title: Arc::new(titles),
        }
    }
    fn serialize(&self) -> Vec<u8> {
        let mut out = Vec::new();
        push_varint(&mut out, self.id_to_title.len() as u64);
        for t in self.id_to_title.iter() {
            push_varint(&mut out, t.len() as u64);
            out.extend_from_slice(t);
        }
        out.extend_from_slice(&crc32(&out).to_le_bytes());
        out
    }
    fn deserialize(data: &[u8]) -> io::Result<Self> {
        if data.len() < 5 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Short GlobalWikiIndex",
            ));
        }
        let body = &data[..data.len() - 4];
        let expected_crc = u32::from_le_bytes([
            data[data.len() - 4],
            data[data.len() - 3],
            data[data.len() - 2],
            data[data.len() - 1],
        ]);
        if crc32(body) != expected_crc {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "GlobalWikiIndex CRC32 mismatch",
            ));
        }
        let mut off = 0usize;
        let count = read_varint(body, &mut off)? as usize;
        let mut titles = Vec::with_capacity(count);
        for _ in 0..count {
            let tlen = read_varint(body, &mut off)? as usize;
            if off + tlen > body.len() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Truncated title",
                ));
            }
            titles.push(body[off..off + tlen].to_vec());
            off += tlen;
        }
        Ok(Self::from_titles(titles))
    }
}

fn is_wiki_xml_chunk(data: &[u8]) -> bool {
    if data.len() < 256 {
        return false;
    }
    let sample = &data[..data.len().min(64 * 1024)];
    let has_page = sample.windows(6).any(|w| w == b"<page>");
    let has_title = sample.windows(7).any(|w| w == b"<title>");
    let has_text = sample.windows(5).any(|w| w == b"<text");
    has_page && (has_title || has_text)
}

// ============================================================================
// STAGE 2: TOPIC-CLUSTERED ARTICLE REORDERING + LOSSLESS FOLDING
// ============================================================================

#[derive(Clone, Copy)]
struct PageSpan {
    orig_idx: u16,
    start: usize,
    end: usize,
    simhash: u64,
}

fn compute_simhash_64(slice: &[u8]) -> u64 {
    let mut acc = [0i32; 64];
    let step = if slice.len() > 65_536 {
        (slice.len() / 16_384).max(4)
    } else {
        4
    };
    let mut i = 0usize;
    while i + 4 <= slice.len() {
        let h = fnv1a_64(&slice[i..i + 4]);
        for bit in 0..64 {
            if ((h >> bit) & 1) != 0 {
                acc[bit] += 1;
            } else {
                acc[bit] -= 1;
            }
        }
        i += step;
    }
    let mut out = 0u64;
    for bit in 0..64 {
        if acc[bit] >= 0 {
            out |= 1u64 << bit;
        }
    }
    out
}

fn reorder_pages_in_chunk(raw: &[u8]) -> (Vec<u8>, Option<Vec<u16>>) {
    let (out, perm, _) = reorder_pages_in_chunk_zero_copy(raw);
    (out, perm)
}

fn reorder_pages_in_chunk_zero_copy(raw: &[u8]) -> (Vec<u8>, Option<Vec<u16>>, usize) {
    let mut spans: Vec<PageSpan> = Vec::new();
    let mut cursor = 0usize;
    while let Some(p_start) = find_subslice(raw, b"<page>", cursor) {
        if let Some(p_end_rel) = find_subslice(raw, b"</page>", p_start + 6) {
            let p_end = p_end_rel + 7;
            if spans.len() > u16::MAX as usize {
                return (raw.to_vec(), None, spans.len() + 1);
            }
            let simhash = compute_simhash_64(&raw[p_start..p_end]);
            spans.push(PageSpan {
                orig_idx: spans.len() as u16,
                start: p_start,
                end: p_end,
                simhash,
            });
            cursor = p_end;
        } else {
            break;
        }
    }

    let page_count = spans.len();
    if page_count < 2 || page_count > u16::MAX as usize {
        return (raw.to_vec(), None, page_count);
    }

    spans.sort_unstable_by_key(|p| p.simhash);

    let mut out = Vec::with_capacity(raw.len());
    let mut perm = Vec::with_capacity(page_count);
    let mut prev_end = 0usize;
    for span in &spans {
        if span.start > prev_end {
            out.extend_from_slice(&raw[prev_end..span.start]);
        }
        out.extend_from_slice(&raw[span.start..span.end]);
        perm.push(span.orig_idx);
        prev_end = span.end;
    }
    if prev_end < raw.len() {
        out.extend_from_slice(&raw[prev_end..]);
    }
    if out.len() != raw.len() {
        return (raw.to_vec(), None, page_count);
    }
    (out, Some(perm), page_count)
}

fn restore_pages_order(reordered: &[u8], perm: &[u16]) -> io::Result<Vec<u8>> {
    let mut pages: Vec<(usize, usize)> = Vec::new();
    let mut cursor = 0usize;
    while let Some(p_start) = find_subslice(reordered, b"<page>", cursor) {
        if let Some(p_end_rel) = find_subslice(reordered, b"</page>", p_start + 6) {
            let p_end = p_end_rel + 7;
            pages.push((p_start, p_end));
            cursor = p_end;
        } else {
            break;
        }
    }
    if pages.len() != perm.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Page permutation count mismatch",
        ));
    }
    let mut slots: Vec<Option<&[u8]>> = vec![None; perm.len()];
    for (slot_idx, &(s, e)) in pages.iter().enumerate() {
        let orig_idx = perm[slot_idx] as usize;
        if orig_idx >= slots.len() || slots[orig_idx].is_some() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Invalid page permutation index",
            ));
        }
        slots[orig_idx] = Some(&reordered[s..e]);
    }

    let mut out = Vec::with_capacity(reordered.len());
    let mut prev_end = 0usize;
    for (slot_idx, &(s, e)) in pages.iter().enumerate() {
        if s > prev_end {
            out.extend_from_slice(&reordered[prev_end..s]);
        }
        let orig_slice = slots[slot_idx].ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "Missing reordered page")
        })?;
        out.extend_from_slice(orig_slice);
        prev_end = e;
    }
    if prev_end < reordered.len() {
        out.extend_from_slice(&reordered[prev_end..]);
    }
    Ok(out)
}

const FOLD_TAGS: &[(&[u8], u8)] = &[
    (b"<page>", OP_PAGE_OPEN),
    (b"</page>", OP_PAGE_CLOSE),
    (b"<revision>", OP_REV_OPEN),
    (b"</revision>", OP_REV_CLOSE),
    (b"<id>", OP_ID_OPEN),
    (b"</id>", OP_ID_CLOSE),
    (b"<timestamp>", OP_TS_OPEN),
    (b"</timestamp>", OP_TS_CLOSE),
    (b"<contributor>", OP_CONTRIB_OPEN),
    (b"</contributor>", OP_CONTRIB_CLOSE),
    (b"<username>", OP_USER_OPEN),
    (b"</username>", OP_USER_CLOSE),
    (b"<text xml:space=\"preserve\">", OP_TEXT_OPEN),
    (b"</text>", OP_TEXT_CLOSE),
];

fn apotheosis_fold_fast(input: &[u8], header: Option<&ApotheosisHeader>) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len());
    let mut last_ts = 0u64;
    let mut pos = 0usize;
    let n = input.len();

    while pos < n {
        let mut tag_hit = None;
        for &(tag, op) in FOLD_TAGS {
            if input[pos..].starts_with(tag) {
                tag_hit = Some((tag, op));
                break;
            }
        }
        if let Some((tag, op)) = tag_hit {
            out.push(ESCAPE_BYTE);
            out.push(op);
            pos += tag.len();

            if op == OP_TS_OPEN {
                let scan_slice = &input[pos..n.min(pos + GM_FOLD_MAX_SCAN)];
                if let Some(end_rel) = scan_slice
                    .windows(b"</timestamp>".len())
                    .position(|w| w == b"</timestamp>")
                {
                    let end_ts = pos + end_rel;
                    let ts_slice = &input[pos..end_ts];
                    if let Some(epoch) = parse_iso_timestamp_epoch(ts_slice) {
                        if format_iso_timestamp_epoch(epoch).as_slice() == ts_slice {
                            let diff = epoch.wrapping_sub(last_ts);
                            last_ts = epoch;
                            out.push(ESCAPE_BYTE);
                            out.push(OP_TS_DELTA);
                            push_varint(&mut out, diff);
                            pos = end_ts;
                            continue;
                        }
                    }
                }
            }
            continue;
        }

        if let Some(hdr) = header {
            if input[pos..].starts_with(b"[[") {
                let link_start = pos + 2;
                let scan_slice = &input[link_start..n.min(link_start + GM_LINK_MAX_SCAN)];
                if let Some(end_rel) = scan_slice.windows(2).position(|w| w == b"]]") {
                    let end_link = link_start + end_rel;
                    let inner = &input[link_start..end_link];
                    if inner.len() <= 256 && !inner.contains(&b'\n') && !inner.contains(&b'|') {
                        if let Some(&aid) = hdr.title_to_id.get(inner) {
                            out.push(ESCAPE_BYTE);
                            out.push(OP_ARTICLE_LINK);
                            push_varint(&mut out, aid as u64);
                            pos = end_link + 2;
                            continue;
                        }
                    }
                }
            }
        }

        let mut tpl_hit = None;
        for (idx, &tpl) in TEMPLATE_FIELDS.iter().enumerate() {
            if input[pos..].starts_with(tpl) {
                tpl_hit = Some((tpl, idx as u8));
                break;
            }
        }
        if let Some((tpl, fid)) = tpl_hit {
            out.push(ESCAPE_BYTE);
            out.push(OP_TEMPLATE_FIELD);
            out.push(fid);
            pos += tpl.len();
            continue;
        }

        if pos + 4 <= n
            && input[pos..pos + 4].iter().all(|b| b.is_ascii_digit())
            && (pos == 0 || !input[pos - 1].is_ascii_alphanumeric())
            && (pos + 4 == n || !input[pos + 4].is_ascii_alphanumeric())
        {
            if let Ok(s) = std::str::from_utf8(&input[pos..pos + 4]) {
                if let Ok(y) = s.parse::<u16>() {
                    if (1800..=2055).contains(&y) {
                        out.push(ESCAPE_BYTE);
                        out.push(OP_YEAR_DELTA);
                        out.push((y - 1800) as u8);
                        pos += 4;
                        continue;
                    }
                }
            }
        }

        let b = input[pos];
        if b == ESCAPE_BYTE || is_reserved_opcode(b) {
            out.push(ESCAPE_BYTE);
            out.push(b);
        } else {
            out.push(b);
        }
        pos += 1;
    }

    out
}

fn apotheosis_fold(input: &[u8], header: Option<&ApotheosisHeader>) -> Vec<u8> {
    apotheosis_fold_fast(input, header)
}

fn apotheosis_unfold(input: &[u8], header: Option<&ApotheosisHeader>) -> io::Result<Vec<u8>> {
    let mut out = Vec::with_capacity(input.len() + 1024);
    let mut last_ts = 0u64;
    let mut pos = 0usize;

    while pos < input.len() {
        let b = input[pos];
        if b != ESCAPE_BYTE {
            out.push(b);
            pos += 1;
            continue;
        }
        pos += 1;
        if pos >= input.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated escape"));
        }
        let op = input[pos];
        pos += 1;

        match op {
            OP_PAGE_OPEN => out.extend_from_slice(b"<page>"),
            OP_PAGE_CLOSE => out.extend_from_slice(b"</page>"),
            OP_REV_OPEN => out.extend_from_slice(b"<revision>"),
            OP_REV_CLOSE => out.extend_from_slice(b"</revision>"),
            OP_ID_OPEN => out.extend_from_slice(b"<id>"),
            OP_ID_CLOSE => out.extend_from_slice(b"</id>"),
            OP_TS_OPEN => out.extend_from_slice(b"<timestamp>"),
            OP_TS_CLOSE => out.extend_from_slice(b"</timestamp>"),
            OP_CONTRIB_OPEN => out.extend_from_slice(b"<contributor>"),
            OP_CONTRIB_CLOSE => out.extend_from_slice(b"</contributor>"),
            OP_USER_OPEN => out.extend_from_slice(b"<username>"),
            OP_USER_CLOSE => out.extend_from_slice(b"</username>"),
            OP_TEXT_OPEN => out.extend_from_slice(b"<text xml:space=\"preserve\">"),
            OP_TEXT_CLOSE => out.extend_from_slice(b"</text>"),
            OP_TS_DELTA => {
                let diff = read_varint(input, &mut pos)?;
                last_ts = last_ts.wrapping_add(diff);
                out.extend_from_slice(&format_iso_timestamp_epoch(last_ts));
            }
            OP_YEAR_DELTA => {
                if pos >= input.len() {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated year"));
                }
                let y = 1800u16 + (input[pos] as u16);
                pos += 1;
                out.extend_from_slice(y.to_string().as_bytes());
            }
            OP_TEMPLATE_FIELD => {
                if pos >= input.len() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "Truncated template",
                    ));
                }
                let fid = input[pos] as usize;
                pos += 1;
                let tpl = TEMPLATE_FIELDS
                    .get(fid)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad template id"))?;
                out.extend_from_slice(tpl);
            }
            OP_ARTICLE_LINK => {
                let aid = read_varint(input, &mut pos)? as usize;
                let hdr = header.ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "Missing ApotheosisHeader")
                })?;
                let title = hdr
                    .id_to_title
                    .get(aid)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad article ID"))?;
                out.extend_from_slice(b"[[");
                out.extend_from_slice(title);
                out.extend_from_slice(b"]]");
            }
            OP_TABLE_TRANSPOSE => {
                if pos + 3 > input.len() {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "Truncated table hdr",
                    ));
                }
                let rows = u16::from_le_bytes([input[pos], input[pos + 1]]) as usize;
                let cols = input[pos + 2] as usize;
                pos += 3;
                let total_cells = rows.checked_mul(cols).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "Table size overflow")
                })?;
                let mut cells = vec![Vec::new(); total_cells];
                for c in 0..cols {
                    for r in 0..rows {
                        let clen = read_varint(input, &mut pos)? as usize;
                        if pos + clen > input.len() {
                            return Err(io::Error::new(
                                io::ErrorKind::InvalidData,
                                "Truncated table cell",
                            ));
                        }
                        cells[r * cols + c] = input[pos..pos + clen].to_vec();
                        pos += clen;
                    }
                }
                out.extend_from_slice(b"{|\n");
                for r in 0..rows {
                    for c in 0..cols {
                        if c > 0 {
                            out.push(b'|');
                        }
                        out.extend_from_slice(&cells[r * cols + c]);
                    }
                    if r + 1 < rows {
                        out.push(b'\n');
                    }
                }
                out.extend_from_slice(b"\n|}");
            }
            _ => {
                out.push(op);
            }
        }
    }

    Ok(out)
}

// ============================================================================
// STAGE 3: DETERMINISTIC PER-CHUNK WORD-TRIGRAM PREDICTIVE GATE
// ============================================================================

struct WordTrigramGate {
    table: Vec<(u16, u16)>,
    w_prev2: u16,
    w_prev1: u16,
}

impl WordTrigramGate {
    fn new() -> Self {
        Self {
            table: vec![(u16::MAX, u16::MAX); 65_536],
            w_prev2: 0,
            w_prev1: 0,
        }
    }

    #[inline]
    fn slot(&self) -> usize {
        let h = (self.w_prev2 as usize).wrapping_mul(265_443_576_1usize)
            ^ ((self.w_prev1 as usize).wrapping_mul(40_503usize));
        h & 0xFFFF
    }

    #[inline]
    fn predict(&self) -> (u16, u16) {
        self.table[self.slot()]
    }

    #[inline]
    fn update(&mut self, word_id: u16) {
        let slot = self.slot();
        let (top1, top2) = self.table[slot];
        if top1 == word_id {
        } else if top2 == word_id {
            self.table[slot] = (word_id, top1);
        } else {
            self.table[slot] = (top1, word_id);
        }
        self.w_prev2 = self.w_prev1;
        self.w_prev1 = word_id;
    }
}

fn apply_trigram_gate(input: &[u8], header: Option<&ApotheosisHeader>) -> Vec<u8> {
    let Some(hdr) = header else {
        return input.to_vec();
    };
    if hdr.word_to_id.is_empty() {
        return input.to_vec();
    }
    let mut gate = WordTrigramGate::new();
    let mut out = Vec::with_capacity(input.len());
    let mut i = 0usize;

    while i < input.len() {
        if input[i] == ESCAPE_BYTE && i + 1 < input.len() {
            out.push(input[i]);
            out.push(input[i + 1]);
            i += 2;
            continue;
        }
        if input[i].is_ascii_alphanumeric() {
            let start = i;
            while i < input.len() && (input[i].is_ascii_alphanumeric() || input[i] == b'-') {
                i += 1;
            }
            let tok = &input[start..i];
            if let Some(&wid) = hdr.word_to_id.get(tok) {
                let (top1, top2) = gate.predict();
                if top1 != u16::MAX && top1 == wid {
                    out.push(ESCAPE_BYTE);
                    out.push(OP_TRIGRAM_TOP1);
                } else if top2 != u16::MAX && top2 == wid {
                    out.push(ESCAPE_BYTE);
                    out.push(OP_TRIGRAM_TOP2);
                } else {
                    out.extend_from_slice(tok);
                }
                gate.update(wid);
                continue;
            }
            out.extend_from_slice(tok);
        } else {
            out.push(input[i]);
            i += 1;
        }
    }
    out
}

fn revert_trigram_gate(input: &[u8], header: Option<&ApotheosisHeader>) -> io::Result<Vec<u8>> {
    let Some(hdr) = header else {
        return Ok(input.to_vec());
    };
    if hdr.word_to_id.is_empty() {
        return Ok(input.to_vec());
    }
    let mut gate = WordTrigramGate::new();
    let mut out = Vec::with_capacity(input.len() + 1024);
    let mut i = 0usize;

    while i < input.len() {
        if input[i] == ESCAPE_BYTE && i + 1 < input.len() {
            let op = input[i + 1];
            if op == OP_TRIGRAM_TOP1 || op == OP_TRIGRAM_TOP2 {
                let (top1, top2) = gate.predict();
                let wid = if op == OP_TRIGRAM_TOP1 { top1 } else { top2 };
                if wid == u16::MAX {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "Unseeded trigram slot",
                    ));
                }
                let word = hdr.morph_vocab.get(wid as usize).ok_or_else(|| {
                    io::Error::new(io::ErrorKind::InvalidData, "Bad trigram word_id")
                })?;
                out.extend_from_slice(word);
                gate.update(wid);
                i += 2;
                continue;
            }
            out.push(input[i]);
            out.push(op);
            i += 2;
            continue;
        }
        if input[i].is_ascii_alphanumeric() {
            let start = i;
            while i < input.len() && (input[i].is_ascii_alphanumeric() || input[i] == b'-') {
                i += 1;
            }
            let tok = &input[start..i];
            out.extend_from_slice(tok);
            if let Some(&wid) = hdr.word_to_id.get(tok) {
                gate.update(wid);
            }
        } else {
            out.push(input[i]);
            i += 1;
        }
    }
    Ok(out)
}

// ============================================================================
// STAGE 4: SA-IS LINEAR-TIME SUFFIX ARRAY BWT + MTF (LEGACY) + WFC (LEGACY)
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
    drop(sa);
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
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "MTF length mismatch",
        ));
    }
    Ok(out)
}

// ============================================================================
// STAGE 5: 4-HEAD & 6-HEAD CONTEXT MIXER + DIRECT NEURAL + APM + FENWICK258
// ============================================================================

struct Fenwick258 {
    tree: [u32; RC_ALPHA + 1],
    freqs: [u32; RC_ALPHA],
    total: u32,
}

impl Fenwick258 {
    fn new() -> Self {
        let mut fw = Self {
            tree: [0; RC_ALPHA + 1],
            freqs: [0; RC_ALPHA],
            total: 0,
        };
        for s in 0..RC_ALPHA {
            fw.add(s, 1);
        }
        fw
    }

    fn reset_from_scaled(&mut self, scaled: &[u32; RC_ALPHA]) {
        self.tree = [0; RC_ALPHA + 1];
        self.freqs = *scaled;
        self.total = RC_SCALE;
        for s in 0..RC_ALPHA {
            let mut i = s + 1;
            let v = scaled[s];
            while i <= RC_ALPHA {
                self.tree[i] = self.tree[i].saturating_add(v);
                i += i & (!i + 1);
            }
        }
    }

    #[inline]
    fn add(&mut self, sym: usize, delta: u32) {
        self.freqs[sym] = self.freqs[sym].saturating_add(delta);
        self.total = self.total.saturating_add(delta);
        let mut i = sym + 1;
        while i <= RC_ALPHA {
            self.tree[i] = self.tree[i].saturating_add(delta);
            i += i & (!i + 1);
        }
    }

    #[inline]
    fn prefix_sum(&self, sym: usize) -> u32 {
        let mut sum = 0u32;
        let mut i = sym;
        while i > 0 {
            sum += self.tree[i];
            i &= i - 1;
        }
        sum
    }

    #[inline]
    fn find_by_cum(&self, cum: u32) -> (usize, u32, u32) {
        let mut idx = 0usize;
        let mut bit_mask = 1usize << 8;
        let mut acc = 0u32;
        while bit_mask > 0 {
            let next = idx + bit_mask;
            if next <= RC_ALPHA && acc + self.tree[next] <= cum {
                acc += self.tree[next];
                idx = next;
            }
            bit_mask >>= 1;
        }
        let sym = idx.min(RC_ALPHA - 1);
        (sym, acc, self.freqs[sym].max(1))
    }

    #[inline]
    fn prob_scaled(&self, sym: usize) -> u32 {
        let t = self.total.max(1) as u64;
        (((self.freqs[sym].max(1) as u64) * (RC_SCALE as u64)) / t).max(1) as u32
    }
}

struct OnlineByteNeuralPredictor {
    weights: Vec<i32>,
    scores_buf: [i32; RC_ALPHA],
    probs_buf: [u32; RC_ALPHA],
    in_xml_tag: bool,
    xml_depth: u8,
}

impl OnlineByteNeuralPredictor {
    fn new() -> Self {
        Self {
            weights: vec![0i32; GM_NEURAL_WEIGHTS_LEN],
            scores_buf: [0i32; RC_ALPHA],
            probs_buf: [1u32; RC_ALPHA],
            in_xml_tag: false,
            xml_depth: 0,
        }
    }

    #[inline]
    fn direct_feature_idx(&self, history: &[u8; 520], hist_pos: usize, sym: usize) -> usize {
        let prev = |back: usize| history[(hist_pos + 520 - back) % 520] as usize;
        let b1 = prev(1);
        let b2 = prev(2);
        let b3 = prev(3);
        let b4 = prev(4);
        let xml_flag = if self.in_xml_tag { 1usize } else { 0usize };
        let ctx = ((b1 << 8) ^ (b2 << 4) ^ b3 ^ (b4 << 1))
            .wrapping_add((self.xml_depth as usize) << 12)
            .wrapping_add(xml_flag << 15);
        ((ctx.wrapping_mul(37)) ^ sym) & (GM_NEURAL_WEIGHTS_LEN - 1)
    }

    fn predict_probs(&mut self, history: &[u8; 520], hist_pos: usize) -> &[u32; RC_ALPHA] {
        let mut min_s = i32::MAX;
        for sym in 0..RC_ALPHA {
            let idx = self.direct_feature_idx(history, hist_pos, sym);
            let s = self.weights[idx] >> 4;
            self.scores_buf[sym] = s;
            if s < min_s {
                min_s = s;
            }
        }

        let mut sum_w = 0u64;
        for sym in 0..RC_ALPHA {
            let shifted = (self.scores_buf[sym].saturating_sub(min_s)).clamp(0, 4096) as u64;
            let w = 1u64 + (shifted >> 3);
            self.probs_buf[sym] = w as u32;
            sum_w += w;
        }

        let denom = sum_w.max(1);
        let mut acc = 0u32;
        for sym in 0..RC_ALPHA {
            let p = (((self.probs_buf[sym] as u64) * (RC_SCALE as u64)) / denom).max(1) as u32;
            self.probs_buf[sym] = p;
            acc = acc.saturating_add(p);
        }
        let mut k = 0usize;
        while acc < RC_SCALE {
            self.probs_buf[k % RC_ALPHA] += 1;
            acc += 1;
            k += 1;
        }
        while acc > RC_SCALE {
            let i = k % RC_ALPHA;
            if self.probs_buf[i] > 1 {
                self.probs_buf[i] -= 1;
                acc -= 1;
            }
            k += 1;
        }
        &self.probs_buf
    }

    fn update(&mut self, history: &[u8; 520], hist_pos: usize, target_sym: usize) {
        let target_p = self.probs_buf[target_sym] as i32;
        let avg_p = (RC_SCALE as i32) / (RC_ALPHA as i32);
        let err = ((target_p - avg_p) >> 4).clamp(-64, 64);

        let t_idx = self.direct_feature_idx(history, hist_pos, target_sym);
        self.weights[t_idx] = self.weights[t_idx]
            .saturating_add(err + 2)
            .clamp(-65536, 65536);

        let b = (target_sym & 0xFF) as u8;
        if b == b'<' {
            self.in_xml_tag = true;
            self.xml_depth = self.xml_depth.saturating_add(1).min(15);
        } else if b == b'>' {
            self.in_xml_tag = false;
        } else if b == b'/' && self.in_xml_tag {
            self.xml_depth = self.xml_depth.saturating_sub(1);
        }
    }
}

struct ContextMixer4Head {
    order1: Vec<Fenwick258>,
    order2: Vec<Fenwick258>,
    order6: Vec<Fenwick258>,
    skip512: Vec<Fenwick258>,
    mixed_fw: Fenwick258,
    scaled_buf: [u32; RC_ALPHA],
    weights: [i8; 4],
    history: [u8; 520],
    hist_pos: usize,
}

impl ContextMixer4Head {
    fn new() -> Self {
        Self {
            order1: (0..MIXER_O1_SLOTS).map(|_| Fenwick258::new()).collect(),
            order2: (0..MIXER_O2_SLOTS).map(|_| Fenwick258::new()).collect(),
            order6: (0..MIXER_O6_SLOTS).map(|_| Fenwick258::new()).collect(),
            skip512: (0..MIXER_SKIP512_SLOTS).map(|_| Fenwick258::new()).collect(),
            mixed_fw: Fenwick258::new(),
            scaled_buf: [1u32; RC_ALPHA],
            weights: [32, 32, 32, 32],
            history: [0u8; 520],
            hist_pos: 0,
        }
    }

    #[inline]
    fn prev_byte(&self, back: usize) -> u8 {
        self.history[(self.hist_pos + 520 - back) % 520]
    }

    #[inline]
    fn ctx_indices(&self) -> (usize, usize, usize, usize) {
        let b1 = self.prev_byte(1) as usize;
        let b2 = self.prev_byte(2) as usize;
        let o1 = b1 % MIXER_O1_SLOTS;
        let o2 = ((b2 << 8) | b1) & (MIXER_O2_SLOTS - 1);
        let mut h6 = 0x811C_9DC5u32;
        for k in 1..=6 {
            h6 ^= self.prev_byte(k) as u32;
            h6 = h6.wrapping_mul(0x0100_0193);
        }
        let o6 = (h6 as usize) & (MIXER_O6_SLOTS - 1);
        let s512 = (self.prev_byte(512) as usize) % MIXER_SKIP512_SLOTS;
        (o1, o2, o6, s512)
    }

    fn prepare_mixed_fenwick(&mut self) {
        let (o1, o2, o6, s512) = self.ctx_indices();
        let w0 = ((self.weights[0] as i64) >> 5).max(1);
        let w1 = ((self.weights[1] as i64) >> 5).max(1);
        let w2 = ((self.weights[2] as i64) >> 5).max(1);
        let w3 = ((self.weights[3] as i64) >> 5).max(1);
        let w_sum = (w0 + w1 + w2 + w3).max(1);

        let mut freqs = [1u32; RC_ALPHA];
        let mut acc_freqs = 0u32;
        for s in 0..RC_ALPHA {
            let p0 = self.order1[o1].prob_scaled(s) as i64;
            let p1 = self.order2[o2].prob_scaled(s) as i64;
            let p2 = self.order6[o6].prob_scaled(s) as i64;
            let p3 = self.skip512[s512].prob_scaled(s) as i64;
            let mixed = ((p0 * w0 + p1 * w1 + p2 * w2 + p3 * w3) / w_sum) as u32;
            let f = mixed.max(1);
            freqs[s] = f;
            acc_freqs += f;
        }

        let mut sum = 0u32;
        let avail = (RC_SCALE - (RC_ALPHA as u32)) as u64;
        let denom = (acc_freqs as u64).max(1);
        for s in 0..RC_ALPHA {
            let f = (((freqs[s] as u64) * avail) / denom) as u32 + 1;
            self.scaled_buf[s] = f;
            sum += f;
        }
        let mut idx = 0usize;
        while sum < RC_SCALE {
            self.scaled_buf[idx % RC_ALPHA] += 1;
            sum += 1;
            idx += 1;
        }
        while sum > RC_SCALE {
            let i = idx % RC_ALPHA;
            if self.scaled_buf[i] > 1 {
                self.scaled_buf[i] -= 1;
                sum -= 1;
            }
            idx += 1;
        }

        self.mixed_fw.reset_from_scaled(&self.scaled_buf);
    }

    fn update(&mut self, sym: usize) {
        let (o1, o2, o6, s512) = self.ctx_indices();
        let p = [
            self.order1[o1].prob_scaled(sym) as i32,
            self.order2[o2].prob_scaled(sym) as i32,
            self.order6[o6].prob_scaled(sym) as i32,
            self.skip512[s512].prob_scaled(sym) as i32,
        ];
        let avg = (p[0] + p[1] + p[2] + p[3]) >> 2;
        for h in 0..4 {
            let err = (p[h] - avg) >> 8;
            let next = (self.weights[h] as i32 + err).clamp(32, 127) as i8;
            self.weights[h] = next;
        }

        self.order1[o1].add(sym, 8);
        self.order2[o2].add(sym, 8);
        self.order6[o6].add(sym, 8);
        self.skip512[s512].add(sym, 4);

        if self.order1[o1].total > 65536 {
            self.order1[o1] = Fenwick258::new();
            self.order1[o1].add(sym, 8);
        }
        if self.order2[o2].total > 32768 {
            self.order2[o2] = Fenwick258::new();
            self.order2[o2].add(sym, 8);
        }
        if self.order6[o6].total > 16384 {
            self.order6[o6] = Fenwick258::new();
            self.order6[o6].add(sym, 8);
        }

        self.history[self.hist_pos] = (sym & 0xFF) as u8;
        self.hist_pos = (self.hist_pos + 1) % 520;
    }
}

struct ContextMixer6Head {
    order0: Fenwick258,
    order1: Vec<Fenwick258>,
    order2: Vec<Fenwick258>,
    order3: Vec<Fenwick258>,
    order4: Vec<Fenwick258>,
    skip512: Vec<Fenwick258>,
    neural: OnlineByteNeuralPredictor,
    apm_bias: [i16; 64],
    mixed_fw: Fenwick258,
    scaled_buf: [u32; RC_ALPHA],
    weights: [i32; 7],
    history: [u8; 520],
    hist_pos: usize,
}

impl ContextMixer6Head {
    fn new() -> Self {
        Self {
            order0: Fenwick258::new(),
            order1: (0..MIXER_O1_SLOTS).map(|_| Fenwick258::new()).collect(),
            order2: (0..MIXER_O2_SLOTS).map(|_| Fenwick258::new()).collect(),
            order3: (0..MIXER_O2_SLOTS).map(|_| Fenwick258::new()).collect(),
            order4: (0..MIXER_O6_SLOTS).map(|_| Fenwick258::new()).collect(),
            skip512: (0..MIXER_SKIP512_SLOTS).map(|_| Fenwick258::new()).collect(),
            neural: OnlineByteNeuralPredictor::new(),
            apm_bias: [0i16; 64],
            mixed_fw: Fenwick258::new(),
            scaled_buf: [1u32; RC_ALPHA],
            weights: [32, 32, 32, 32, 32, 32, 32],
            history: [0u8; 520],
            hist_pos: 0,
        }
    }

    #[inline]
    fn prev_byte(&self, back: usize) -> u8 {
        self.history[(self.hist_pos + 520 - back) % 520]
    }

    #[inline]
    fn ctx_indices(&self) -> (usize, usize, usize, usize, usize) {
        let b1 = self.prev_byte(1) as usize;
        let b2 = self.prev_byte(2) as usize;
        let b3 = self.prev_byte(3) as usize;
        let b4 = self.prev_byte(4) as usize;
        let o1 = b1 % MIXER_O1_SLOTS;
        let o2 = ((b2 << 8) | b1) & (MIXER_O2_SLOTS - 1);
        let o3 = (((b3 << 16) | (b2 << 8) | b1).wrapping_mul(265_443_576_1usize))
            & (MIXER_O2_SLOTS - 1);
        let h4 = ((b4 << 24) | (b3 << 16) | (b2 << 8) | b1).wrapping_mul(0x9E37_79B1usize);
        let o4 = h4 & (MIXER_O6_SLOTS - 1);
        let s512 = (self.prev_byte(512) as usize) % MIXER_SKIP512_SLOTS;
        (o1, o2, o3, o4, s512)
    }

    fn prepare_mixed_fenwick(&mut self) {
        let (o1, o2, o3, o4, s512) = self.ctx_indices();
        let w = [
            (self.weights[0] >> 5).max(1) as i64,
            (self.weights[1] >> 5).max(1) as i64,
            (self.weights[2] >> 5).max(1) as i64,
            (self.weights[3] >> 5).max(1) as i64,
            (self.weights[4] >> 5).max(1) as i64,
            (self.weights[5] >> 5).max(1) as i64,
            (self.weights[6] >> 5).max(1) as i64,
        ];
        let w_sum = (w[0] + w[1] + w[2] + w[3] + w[4] + w[5] + w[6]).max(1);

        let neural_probs = *self.neural.predict_probs(&self.history, self.hist_pos);

        let mut freqs = [1u32; RC_ALPHA];
        let mut acc_freqs = 0u32;
        for s in 0..RC_ALPHA {
            let p0 = self.order0.prob_scaled(s) as i64;
            let p1 = self.order1[o1].prob_scaled(s) as i64;
            let p2 = self.order2[o2].prob_scaled(s) as i64;
            let p3 = self.order3[o3].prob_scaled(s) as i64;
            let p4 = self.order4[o4].prob_scaled(s) as i64;
            let p5 = self.skip512[s512].prob_scaled(s) as i64;
            let pn = neural_probs[s] as i64;
            let mut mixed = (p0 * w[0]
                + p1 * w[1]
                + p2 * w[2]
                + p3 * w[3]
                + p4 * w[4]
                + p5 * w[5]
                + pn * w[6])
                / w_sum;
            let bucket = ((mixed * 63) / (RC_SCALE as i64)).clamp(0, 63) as usize;
            mixed = (mixed + (self.apm_bias[bucket] as i64)).max(1);
            let f = mixed as u32;
            freqs[s] = f;
            acc_freqs += f;
        }

        let mut sum = 0u32;
        let avail = (RC_SCALE - (RC_ALPHA as u32)) as u64;
        let denom = (acc_freqs as u64).max(1);
        for s in 0..RC_ALPHA {
            let f = (((freqs[s] as u64) * avail) / denom) as u32 + 1;
            self.scaled_buf[s] = f;
            sum += f;
        }
        let mut idx = 0usize;
        while sum < RC_SCALE {
            self.scaled_buf[idx % RC_ALPHA] += 1;
            sum += 1;
            idx += 1;
        }
        while sum > RC_SCALE {
            let i = idx % RC_ALPHA;
            if self.scaled_buf[i] > 1 {
                self.scaled_buf[i] -= 1;
                sum -= 1;
            }
            idx += 1;
        }

        self.mixed_fw.reset_from_scaled(&self.scaled_buf);
    }

    fn update(&mut self, sym: usize) {
        let (o1, o2, o3, o4, s512) = self.ctx_indices();
        let pn = self.neural.probs_buf[sym] as i32;
        let p = [
            self.order0.prob_scaled(sym) as i32,
            self.order1[o1].prob_scaled(sym) as i32,
            self.order2[o2].prob_scaled(sym) as i32,
            self.order3[o3].prob_scaled(sym) as i32,
            self.order4[o4].prob_scaled(sym) as i32,
            self.skip512[s512].prob_scaled(sym) as i32,
            pn,
        ];
        let avg = (p[0] + p[1] + p[2] + p[3] + p[4] + p[5] + p[6]) / 7;
        for h in 0..7 {
            let err = (p[h] - avg) >> 8;
            self.weights[h] = (self.weights[h] + err).clamp(32, 4096);
        }

        let bucket = (((avg.max(0) as i64) * 63) / (RC_SCALE as i64)).clamp(0, 63) as usize;
        let target_bias = (((p[4] - avg) >> 6) as i16).clamp(-256, 256);
        self.apm_bias[bucket] =
            ((self.apm_bias[bucket] as i32 * 7 + target_bias as i32) >> 3) as i16;

        self.neural.update(&self.history, self.hist_pos, sym);

        self.order0.add(sym, 4);
        self.order1[o1].add(sym, 8);
        self.order2[o2].add(sym, 8);
        self.order3[o3].add(sym, 8);
        self.order4[o4].add(sym, 8);
        self.skip512[s512].add(sym, 4);

        if self.order0.total > 131_072 {
            self.order0 = Fenwick258::new();
            self.order0.add(sym, 4);
        }
        if self.order1[o1].total > 65_536 {
            self.order1[o1] = Fenwick258::new();
            self.order1[o1].add(sym, 8);
        }
        if self.order2[o2].total > 32_768 {
            self.order2[o2] = Fenwick258::new();
            self.order2[o2].add(sym, 8);
        }
        if self.order3[o3].total > 32_768 {
            self.order3[o3] = Fenwick258::new();
            self.order3[o3].add(sym, 8);
        }
        if self.order4[o4].total > 16_384 {
            self.order4[o4] = Fenwick258::new();
            self.order4[o4].add(sym, 8);
        }

        self.history[self.hist_pos] = (sym & 0xFF) as u8;
        self.hist_pos = (self.hist_pos + 1) % 520;
    }
}

struct RangeEncoder64 {
    low: u64,
    range: u64,
    out: Vec<u8>,
}

impl RangeEncoder64 {
    fn new() -> Self {
        Self {
            low: 0,
            range: u64::MAX,
            out: Vec::new(),
        }
    }

    #[inline]
    fn encode(&mut self, cum: u32, freq: u32) {
        let step = (self.range / (RC_SCALE as u64)).max(1);
        let new_low = self.low.wrapping_add(step * (cum as u64));
        if new_low < self.low {
            let mut i = self.out.len();
            while i > 0 {
                i -= 1;
                if self.out[i] != 0xFF {
                    self.out[i] += 1;
                    break;
                }
                self.out[i] = 0;
            }
        }
        self.low = new_low;
        self.range = step * (freq as u64);
        while self.range < RC_BOTTOM {
            self.out.push((self.low >> 56) as u8);
            self.low <<= 8;
            self.range = (self.range << 8).max(RC_SCALE as u64);
        }
    }

    fn finish(mut self) -> Vec<u8> {
        for _ in 0..8 {
            self.out.push((self.low >> 56) as u8);
            self.low <<= 8;
        }
        self.out
    }
}

struct RangeDecoder64<'a> {
    low: u64,
    range: u64,
    code: u64,
    buf: &'a [u8],
    pos: usize,
}

impl<'a> RangeDecoder64<'a> {
    fn new(buf: &'a [u8]) -> io::Result<Self> {
        if buf.len() < 8 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Short RangeCoder64",
            ));
        }
        let mut code = 0u64;
        for &b in &buf[..8] {
            code = (code << 8) | (b as u64);
        }
        Ok(Self {
            low: 0,
            range: u64::MAX,
            code,
            buf,
            pos: 8,
        })
    }

    #[inline]
    fn decode_sym_fenwick(&mut self, fw: &Fenwick258) -> (usize, u32, u32) {
        let step = (self.range / (RC_SCALE as u64)).max(1);
        let offset = self.code.wrapping_sub(self.low);
        let cum = ((offset / step) as u32).min(RC_SCALE - 1);
        fw.find_by_cum(cum)
    }

    #[inline]
    fn update_range(&mut self, cum: u32, freq: u32) {
        let step = (self.range / (RC_SCALE as u64)).max(1);
        self.low = self.low.wrapping_add(step * (cum as u64));
        self.range = step * (freq as u64);
        while self.range < RC_BOTTOM {
            let next_b = if self.pos < self.buf.len() {
                let v = self.buf[self.pos];
                self.pos += 1;
                v
            } else {
                0
            };
            self.low <<= 8;
            self.range = (self.range << 8).max(RC_SCALE as u64);
            self.code = (self.code << 8) | (next_b as u64);
        }
    }
}

fn apotheosis_range_encode_bwt(bwt_col: &[u8]) -> Vec<u8> {
    let mut mixer = ContextMixer4Head::new();
    let mut enc = RangeEncoder64::new();
    for &b in bwt_col {
        mixer.prepare_mixed_fenwick();
        let sym = b as usize;
        enc.encode(mixer.mixed_fw.prefix_sum(sym), mixer.mixed_fw.freqs[sym]);
        mixer.update(sym);
    }
    mixer.prepare_mixed_fenwick();
    enc.encode(
        mixer.mixed_fw.prefix_sum(256),
        mixer.mixed_fw.freqs[256],
    );
    drop(mixer);
    enc.finish()
}

fn apotheosis_range_decode_bwt(payload: &[u8], expected_len: usize) -> io::Result<Vec<u8>> {
    let mut mixer = ContextMixer4Head::new();
    let mut dec = RangeDecoder64::new(payload)?;
    let mut out = Vec::with_capacity(expected_len);
    let mut hit_eof = false;
    for _ in 0..expected_len {
        mixer.prepare_mixed_fenwick();
        let (sym, cum, freq) = dec.decode_sym_fenwick(&mixer.mixed_fw);
        dec.update_range(cum, freq);
        if sym == 256 {
            hit_eof = true;
            break;
        }
        out.push((sym & 0xFF) as u8);
        mixer.update(sym);
    }
    drop(mixer);
    if hit_eof || out.len() < expected_len {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Truncated APOTHEOSIS range stream",
        ));
    }
    Ok(out)
}

fn grandmaster_range_encode_6head(bwt_col: &[u8], mixer: &mut ContextMixer6Head) -> Vec<u8> {
    let mut enc = RangeEncoder64::new();
    for (i, &b) in bwt_col.iter().enumerate() {
        if i > 0 && i % 5_000_000 == 0 {
            eprintln!(
                "   -> Encoding progress: {}/{} bytes ({:.1}%)",
                i,
                bwt_col.len(),
                (i as f64 / bwt_col.len() as f64) * 100.0
            );
            let _ = io::stderr().flush();
        }
        mixer.prepare_mixed_fenwick();
        let sym = b as usize;
        enc.encode(mixer.mixed_fw.prefix_sum(sym), mixer.mixed_fw.freqs[sym]);
        mixer.update(sym);
    }
    mixer.prepare_mixed_fenwick();
    enc.encode(
        mixer.mixed_fw.prefix_sum(256),
        mixer.mixed_fw.freqs[256],
    );
    enc.finish()
}

fn grandmaster_range_decode_6head(
    payload: &[u8],
    expected_len: usize,
    mixer: &mut ContextMixer6Head,
) -> io::Result<Vec<u8>> {
    let mut dec = RangeDecoder64::new(payload)?;
    let mut out = Vec::with_capacity(expected_len);
    let mut hit_eof = false;
    for _ in 0..expected_len {
        mixer.prepare_mixed_fenwick();
        let (sym, cum, freq) = dec.decode_sym_fenwick(&mixer.mixed_fw);
        dec.update_range(cum, freq);
        if sym == 256 {
            hit_eof = true;
            break;
        }
        out.push((sym & 0xFF) as u8);
        mixer.update(sym);
    }
    if hit_eof || out.len() < expected_len {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Truncated GRANDMASTER range stream",
        ));
    }
    Ok(out)
}

fn compress_grandmaster_chunk(
    chunk_idx: usize,
    raw: &[u8],
    header: Option<&ApotheosisHeader>,
    sais_sem: &SaisSemaphore,
    mixer: &mut ContextMixer6Head,
) -> CompressedChunk {
    eprintln!(
        "[GM Chunk {}] Starting chunk of {} bytes...",
        chunk_idx,
        raw.len()
    );
    let _ = io::stderr().flush();
    let t_total = Instant::now();
    let orig_len = raw.len() as u32;
    let crc = crc32(raw);

    // 1. إعادة ترتيب الصفحات السريع (0.34s zero-copy SimHash)
    let t_reorder = Instant::now();
    eprintln!("[GM Step 1/5] Reordering pages (zero-copy SimHash)...");
    let _ = io::stderr().flush();
    let (reordered, perm, page_count) = reorder_pages_in_chunk_zero_copy(raw);
    eprintln!(
        "[GM Step 1/5] Reordered {} pages (perm={}) in {:.2}s",
        page_count,
        perm.as_ref().map(|p| p.len()).unwrap_or(0),
        t_reorder.elapsed().as_secs_f64()
    );
    let _ = io::stderr().flush();

    // 2. الطي السريع للوسوم والتواريخ وروابط [[...]] عبر title_to_id
    let t_fold = Instant::now();
    eprintln!("[GM Step 2/5] Folding XML/timestamps/links (apotheosis_fold_fast)...");
    let _ = io::stderr().flush();
    let folded = apotheosis_fold_fast(&reordered, header);
    drop(reordered);
    eprintln!(
        "[GM Step 2/5] Folded to {} bytes in {:.2}s",
        folded.len(),
        t_fold.elapsed().as_secs_f64()
    );
    let _ = io::stderr().flush();

    // 3. بوابة التوقع الثلاثي للكلمات (TOP1/TOP2)
    let t_gate = Instant::now();
    eprintln!("[GM Step 3/5] Applying trigram gate...");
    let _ = io::stderr().flush();
    let gated = apply_trigram_gate(&folded, header);
    drop(folded);
    let gated_len = gated.len() as u32;
    eprintln!(
        "[GM Step 3/5] Gated to {} bytes in {:.2}s",
        gated_len,
        t_gate.elapsed().as_secs_f64()
    );
    let _ = io::stderr().flush();

    // 4. BWT -> MTF/RLE0
    let t_bwt = Instant::now();
    eprintln!("[GM Step 4/5] BWT -> MTF/RLE0 on {} bytes...", gated.len());
    let _ = io::stderr().flush();
    let (bwt_col, primary_idx) = {
        let _permit = sais_sem.acquire();
        bwt_encode(&gated)
    };
    drop(gated);

    let rle = mtf_rle0_encode(&bwt_col);
    drop(bwt_col);
    let mut rle_bytes = Vec::with_capacity(rle.len() * 2);
    for s in &rle {
        rle_bytes.extend_from_slice(&s.to_le_bytes());
    }
    drop(rle);
    eprintln!(
        "[GM Step 4/5] RLE0 bytes={} in {:.2}s",
        rle_bytes.len(),
        t_bwt.elapsed().as_secs_f64()
    );
    let _ = io::stderr().flush();

    // 5. ContextMixer6Head (مع Neural + APM وحالة مستمرة)
    let t_rc = Instant::now();
    eprintln!("[GM Step 5/5] ContextMixer6Head range encoding...");
    let _ = io::stderr().flush();
    let rle_byte_len = rle_bytes.len() as u32;
    let coded = grandmaster_range_encode_6head(&rle_bytes, mixer);
    drop(rle_bytes);
    let comp_len = coded.len();
    eprintln!(
        "[GM Step 5/5] Coded {} bytes in {:.2}s",
        comp_len,
        t_rc.elapsed().as_secs_f64()
    );
    let _ = io::stderr().flush();

    let perm_bytes = perm.as_ref().map(|p| 4 + p.len() * 2).unwrap_or(0);
    let mut payload = Vec::with_capacity(18 + perm_bytes + coded.len());
    payload.push(4u8); // version 4: full APOTHEOSIS + fast fold + trigram gate + BWT + MTF/RLE0 + ContextMixer6Head
    payload.push(if perm.is_some() { 1u8 } else { 0u8 });
    payload.extend_from_slice(&gated_len.to_le_bytes());
    payload.extend_from_slice(&primary_idx.to_le_bytes());
    if let Some(ref p) = perm {
        payload.extend_from_slice(&(p.len() as u32).to_le_bytes());
        for idx in p {
            payload.extend_from_slice(&idx.to_le_bytes());
        }
    }
    payload.extend_from_slice(&rle_byte_len.to_le_bytes());
    payload.extend_from_slice(&(coded.len() as u32).to_le_bytes());
    payload.extend_from_slice(&coded);
    let total_payload_len = payload.len();
    drop(coded);

    eprintln!(
        "[GM Chunk {}] raw={}B -> gated={}B -> payload={}B ({:.2} MB, {:.2}s)",
        chunk_idx,
        raw.len(),
        gated_len,
        total_payload_len,
        (total_payload_len as f64) / (1024.0 * 1024.0),
        t_total.elapsed().as_secs_f64()
    );
    let _ = io::stderr().flush();

    if payload.len() >= raw.len() {
        return CompressedChunk {
            flags: FLAG_STORE,
            orig_len,
            crc,
            payload: raw.to_vec(),
        };
    }

    CompressedChunk {
        flags: FLAG_GRANDMASTER,
        orig_len,
        crc,
        payload,
    }
}

fn decompress_grandmaster_chunk(
    payload: &[u8],
    orig_len: usize,
    header: Option<&ApotheosisHeader>,
    gm_dict: Option<&GrandmasterDict>,
    mixer: &mut ContextMixer6Head,
) -> io::Result<Vec<u8>> {
    if payload.len() < 10 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Short GRANDMASTER hdr",
        ));
    }
    let version = payload[0];

    if version == 4 {
        let has_perm = payload[1] != 0;
        let gated_len =
            u32::from_le_bytes([payload[2], payload[3], payload[4], payload[5]]) as usize;
        let primary_idx = u32::from_le_bytes([payload[6], payload[7], payload[8], payload[9]]);
        let mut off = 10usize;

        let perm = if has_perm {
            if off + 4 > payload.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Short perm len"));
            }
            let plen = u32::from_le_bytes([
                payload[off],
                payload[off + 1],
                payload[off + 2],
                payload[off + 3],
            ]) as usize;
            off += 4;
            if off + plen * 2 > payload.len() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Short perm table",
                ));
            }
            let mut p = Vec::with_capacity(plen);
            for _ in 0..plen {
                p.push(u16::from_le_bytes([payload[off], payload[off + 1]]));
                off += 2;
            }
            Some(p)
        } else {
            None
        };

        if off + 8 > payload.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Short GRANDMASTER v4 lengths",
            ));
        }
        let rle_byte_len = u32::from_le_bytes([
            payload[off],
            payload[off + 1],
            payload[off + 2],
            payload[off + 3],
        ]) as usize;
        let coded_len = u32::from_le_bytes([
            payload[off + 4],
            payload[off + 5],
            payload[off + 6],
            payload[off + 7],
        ]) as usize;
        off += 8;

        if off + coded_len > payload.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Truncated GRANDMASTER v4 payload",
            ));
        }
        if (rle_byte_len & 1) != 0 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Odd GM RLE byte length",
            ));
        }

        let mut rle_bytes =
            grandmaster_range_decode_6head(&payload[off..off + coded_len], rle_byte_len, mixer)?;
        rle_bytes.truncate(rle_byte_len);
        let rle: Vec<u16> = rle_bytes
            .chunks_exact(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect();
        drop(rle_bytes);
        let bwt_col = mtf_rle0_decode(&rle, gated_len)?;
        drop(rle);
        let gated = bwt_decode(&bwt_col, primary_idx)?;
        drop(bwt_col);

        let folded = revert_trigram_gate(&gated, header)?;
        drop(gated);
        let reordered = apotheosis_unfold(&folded, header)?;
        drop(folded);
        let restored = if let Some(p) = perm {
            restore_pages_order(&reordered, &p)?
        } else {
            reordered
        };

        if restored.len() != orig_len {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "GRANDMASTER length mismatch",
            ));
        }
        return Ok(restored);
    }

    if version == 3 {
        let has_perm = payload[1] != 0;
        let folded_len =
            u32::from_le_bytes([payload[2], payload[3], payload[4], payload[5]]) as usize;
        let primary_idx = u32::from_le_bytes([payload[6], payload[7], payload[8], payload[9]]);
        let mut off = 10usize;

        let perm = if has_perm {
            if off + 4 > payload.len() {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Short perm len"));
            }
            let plen = u32::from_le_bytes([
                payload[off],
                payload[off + 1],
                payload[off + 2],
                payload[off + 3],
            ]) as usize;
            off += 4;
            if off + plen * 2 > payload.len() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Short perm table",
                ));
            }
            let mut p = Vec::with_capacity(plen);
            for _ in 0..plen {
                p.push(u16::from_le_bytes([payload[off], payload[off + 1]]));
                off += 2;
            }
            Some(p)
        } else {
            None
        };

        if off + 8 > payload.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Short GRANDMASTER v3 lengths",
            ));
        }
        let rle_byte_len = u32::from_le_bytes([
            payload[off],
            payload[off + 1],
            payload[off + 2],
            payload[off + 3],
        ]) as usize;
        let coded_len = u32::from_le_bytes([
            payload[off + 4],
            payload[off + 5],
            payload[off + 6],
            payload[off + 7],
        ]) as usize;
        off += 8;

        if off + coded_len > payload.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Truncated GRANDMASTER v3 payload",
            ));
        }
        let mut rle_bytes =
            apotheosis_range_decode_bwt(&payload[off..off + coded_len], rle_byte_len)?;
        rle_bytes.truncate(rle_byte_len);
        let rle: Vec<u16> = rle_bytes
            .chunks_exact(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect();
        drop(rle_bytes);
        let bwt_col = mtf_rle0_decode(&rle, folded_len)?;
        drop(rle);
        let folded = bwt_decode(&bwt_col, primary_idx)?;
        drop(bwt_col);
        let reordered = gm_fast_unfold_xml(&folded)?;
        drop(folded);
        let restored = if let Some(p) = perm {
            restore_pages_order(&reordered, &p)?
        } else {
            reordered
        };
        if restored.len() != orig_len {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "GRANDMASTER length mismatch",
            ));
        }
        return Ok(restored);
    }

    // توافق خلفي مع v0/v1/v2
    if payload.len() < 13 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Short GRANDMASTER legacy hdr",
        ));
    }
    let tok_byte_len = u32::from_le_bytes([payload[1], payload[2], payload[3], payload[4]]) as usize;
    let primary_idx = u32::from_le_bytes([payload[5], payload[6], payload[7], payload[8]]);
    let mut off = 9usize;
    if version == 1 {
        if off + 4 > payload.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Short perm len"));
        }
        let plen = u32::from_le_bytes([
            payload[off],
            payload[off + 1],
            payload[off + 2],
            payload[off + 3],
        ]) as usize;
        off += 4 + plen * 2;
    }
    let rle_byte_len = if version == 2 {
        let v = u32::from_le_bytes([
            payload[off],
            payload[off + 1],
            payload[off + 2],
            payload[off + 3],
        ]) as usize;
        off += 4;
        v
    } else {
        0
    };
    let coded_len = u32::from_le_bytes([
        payload[off],
        payload[off + 1],
        payload[off + 2],
        payload[off + 3],
    ]) as usize;
    off += 4;
    if off + coded_len > payload.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Truncated GRANDMASTER payload",
        ));
    }
    let tok_bytes = if version == 2 {
        let mut rle_bytes =
            apotheosis_range_decode_bwt(&payload[off..off + coded_len], rle_byte_len)?;
        rle_bytes.truncate(rle_byte_len);
        let rle: Vec<u16> = rle_bytes
            .chunks_exact(2)
            .map(|c| u16::from_le_bytes([c[0], c[1]]))
            .collect();
        drop(rle_bytes);
        let bwt_col = mtf_rle0_decode(&rle, tok_byte_len)?;
        drop(rle);
        let decoded = bwt_decode(&bwt_col, primary_idx)?;
        drop(bwt_col);
        decoded
    } else {
        let mut bwt_col =
            grandmaster_range_decode_6head(&payload[off..off + coded_len], tok_byte_len, mixer)?;
        bwt_col.truncate(tok_byte_len);
        let decoded = bwt_decode(&bwt_col, primary_idx)?;
        drop(bwt_col);
        decoded
    };
    let folded = grandmaster_untokenize(&tok_bytes, gm_dict)?;
    drop(tok_bytes);
    let restored = gm_fast_unfold_xml(&folded)?;
    drop(folded);
    if restored.len() != orig_len {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "GRANDMASTER length mismatch",
        ));
    }
    Ok(restored)
}

fn compress_apotheosis_chunk(
    raw: &[u8],
    header: Option<&ApotheosisHeader>,
    sais_sem: &SaisSemaphore,
) -> Option<Vec<u8>> {
    let (reordered, perm) = reorder_pages_in_chunk(raw);
    let folded = apotheosis_fold(&reordered, header);
    drop(reordered);
    let gated = apply_trigram_gate(&folded, header);
    drop(folded);

    let gated_len = gated.len() as u32;
    let (bwt_col, primary_idx) = {
        let _permit = sais_sem.acquire();
        bwt_encode(&gated)
    };
    drop(gated);

    let rle = mtf_rle0_encode(&bwt_col);
    drop(bwt_col);
    let mut rle_bytes = Vec::with_capacity(rle.len() * 2);
    for s in &rle {
        rle_bytes.extend_from_slice(&s.to_le_bytes());
    }
    drop(rle);

    let rle_byte_len = rle_bytes.len() as u32;
    let coded = apotheosis_range_encode_bwt(&rle_bytes);
    drop(rle_bytes);

    let perm_bytes = perm.as_ref().map(|p| 4 + p.len() * 2).unwrap_or(0);
    let mut out = Vec::with_capacity(17 + perm_bytes + coded.len());
    out.push(if perm.is_some() { 1u8 } else { 0u8 });
    out.extend_from_slice(&gated_len.to_le_bytes());
    out.extend_from_slice(&primary_idx.to_le_bytes());

    if let Some(p) = perm {
        out.extend_from_slice(&(p.len() as u32).to_le_bytes());
        for idx in p {
            out.extend_from_slice(&idx.to_le_bytes());
        }
    }
    out.extend_from_slice(&rle_byte_len.to_le_bytes());
    out.extend_from_slice(&(coded.len() as u32).to_le_bytes());
    out.extend_from_slice(&coded);
    (out.len() < raw.len()).then_some(out)
}

fn decompress_apotheosis_chunk(
    payload: &[u8],
    orig_len: usize,
    header: Option<&ApotheosisHeader>,
) -> io::Result<Vec<u8>> {
    if payload.len() < 9 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Short APOTHEOSIS hdr",
        ));
    }
    let has_perm = payload[0] != 0;
    let gated_len = u32::from_le_bytes([payload[1], payload[2], payload[3], payload[4]]) as usize;
    let primary_idx = u32::from_le_bytes([payload[5], payload[6], payload[7], payload[8]]);
    let mut off = 9usize;

    let perm = if has_perm {
        if off + 4 > payload.len() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Short perm len"));
        }
        let plen = u32::from_le_bytes([
            payload[off],
            payload[off + 1],
            payload[off + 2],
            payload[off + 3],
        ]) as usize;
        off += 4;
        if off + plen * 2 > payload.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Short perm table",
            ));
        }
        let mut p = Vec::with_capacity(plen);
        for _ in 0..plen {
            p.push(u16::from_le_bytes([payload[off], payload[off + 1]]));
            off += 2;
        }
        Some(p)
    } else {
        None
    };

    if off + 8 > payload.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Short APOTHEOSIS lengths",
        ));
    }
    let rle_byte_len = u32::from_le_bytes([
        payload[off],
        payload[off + 1],
        payload[off + 2],
        payload[off + 3],
    ]) as usize;
    let coded_len = u32::from_le_bytes([
        payload[off + 4],
        payload[off + 5],
        payload[off + 6],
        payload[off + 7],
    ]) as usize;
    off += 8;

    if off + coded_len > payload.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Truncated APOTHEOSIS payload",
        ));
    }
    if (rle_byte_len & 1) != 0 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Odd RLE byte length",
        ));
    }

    let mut rle_bytes = apotheosis_range_decode_bwt(&payload[off..off + coded_len], rle_byte_len)?;
    if rle_bytes.len() < rle_byte_len {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Truncated decoded RLE stream",
        ));
    }
    rle_bytes.truncate(rle_byte_len);

    let rle: Vec<u16> = rle_bytes
        .chunks_exact(2)
        .map(|c| u16::from_le_bytes([c[0], c[1]]))
        .collect();
    let bwt_col = mtf_rle0_decode(&rle, gated_len)?;
    let gated = bwt_decode(&bwt_col, primary_idx)?;
    let folded = revert_trigram_gate(&gated, header)?;
    let reordered = apotheosis_unfold(&folded, header)?;
    let restored = if let Some(p) = perm {
        restore_pages_order(&reordered, &p)?
    } else {
        reordered
    };
    if restored.len() != orig_len {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "APOTHEOSIS length mismatch",
        ));
    }
    Ok(restored)
}

// ============================================================================
// LEGACY FLAG 8 (OMEGA_MAX) & LEGACY DECODERS (0..=11)
// ============================================================================

fn omega_rans_encode(symbols: &[u16]) -> Vec<u8> {
    if symbols.is_empty() {
        return Vec::new();
    }
    let num_subblocks = (symbols.len() + OMEGA_SUBBLOCK - 1) / OMEGA_SUBBLOCK;
    let num_tables = OMEGA_TABLES.min(num_subblocks.max(1));
    let mut table_counts = vec![vec![0u64; OMEGA_ALPHA]; num_tables];
    let mut selectors = vec![0u8; num_subblocks];
    for (sb, sel) in selectors.iter_mut().enumerate() {
        let t = (sb * num_tables) / num_subblocks;
        *sel = t as u8;
        let (s, e) = (
            sb * OMEGA_SUBBLOCK,
            ((sb + 1) * OMEGA_SUBBLOCK).min(symbols.len()),
        );
        for &sym in &symbols[s..e] {
            table_counts[t][(sym as usize).min(OMEGA_ALPHA - 1)] += 1;
        }
    }
    let table_freqs: Vec<Vec<u32>> = table_counts
        .iter()
        .map(|c| normalize_freqs_u16(c, OMEGA_ALPHA))
        .collect();
    let table_cdfs: Vec<Vec<u32>> = table_freqs.iter().map(|f| build_cdf_vec(f)).collect();

    let mut enc = RansEncoder::new(symbols.len() + 2048);
    for idx in (0..symbols.len()).rev() {
        let t = selectors[idx / OMEGA_SUBBLOCK] as usize;
        let s = (symbols[idx] as usize).min(OMEGA_ALPHA - 1);
        enc.encode(table_cdfs[t][s], table_freqs[t][s]);
    }
    let stream = enc.finish();

    let mut out = Vec::with_capacity(
        9 + selectors.len() + num_tables * OMEGA_ALPHA * 2 + stream.len(),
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

fn omega_rans_decode(payload: &[u8]) -> io::Result<Vec<u16>> {
    multi_table_rans_decode_with_max(payload, OMEGA_TABLES)
}

fn encode_bwt_mtf_rle0_rans(
    data: &[u8],
    bwt_block_size: usize,
    sais_sem: &SaisSemaphore,
) -> Vec<u8> {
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
        let (bwt_col, primary_idx) = {
            let _permit = sais_sem.acquire();
            bwt_encode(block)
        };
        let rle = mtf_rle0_encode(&bwt_col);
        drop(bwt_col);
        let coded = omega_rans_encode(&rle);
        drop(rle);
        out.extend_from_slice(&(block.len() as u32).to_le_bytes());
        out.extend_from_slice(&primary_idx.to_le_bytes());
        out.extend_from_slice(&(coded.len() as u32).to_le_bytes());
        out.extend_from_slice(&coded);
    }
    out
}

fn decode_bwt_mtf_rle0_rans(payload: &[u8]) -> io::Result<Vec<u8>> {
    if payload.len() < 8 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Short stream hdr",
        ));
    }
    let expected_len = u32::from_le_bytes([payload[0], payload[1], payload[2], payload[3]]) as usize;
    let num_blocks = u32::from_le_bytes([payload[4], payload[5], payload[6], payload[7]]) as usize;
    let mut off = 8usize;
    let mut out = Vec::with_capacity(expected_len);
    for _ in 0..num_blocks {
        if off + 12 > payload.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Short stream blk",
            ));
        }
        let block_len = u32::from_le_bytes([
            payload[off],
            payload[off + 1],
            payload[off + 2],
            payload[off + 3],
        ]) as usize;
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
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Short stream payload",
            ));
        }
        let rle = omega_rans_decode(&payload[off..off + coded_len])?;
        off += coded_len;
        let bwt_col = mtf_rle0_decode(&rle, block_len)?;
        drop(rle);
        let decoded = bwt_decode(&bwt_col, primary_idx)?;
        drop(bwt_col);
        out.extend_from_slice(&decoded);
    }
    if out.len() != expected_len {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Stream len mismatch",
        ));
    }
    Ok(out)
}

fn compress_omega_max_chunk(
    raw: &[u8],
    global_wiki: Option<&GlobalWikiIndex>,
    sais_sem: &SaisSemaphore,
) -> Option<Vec<u8>> {
    let wiki_active = global_wiki.is_some();
    let (stage1_tag, stage1_data) = if is_text_like(raw) || wiki_active {
        (0u8, raw.to_vec())
    } else {
        let ent = shannon_entropy(raw);
        let delta = delta_encode(raw);
        if ent > 2.0 && shannon_entropy(&delta) + 0.15 < ent {
            (2u8, delta)
        } else {
            (0u8, raw.to_vec())
        }
    };
    let encoded = encode_bwt_mtf_rle0_rans(&stage1_data, BWT_BLOCK_SIZE_STD, sais_sem);
    drop(stage1_data);
    let mut out = Vec::with_capacity(5 + encoded.len());
    out.push(stage1_tag);
    out.extend_from_slice(&(encoded.len() as u32).to_le_bytes());
    out.extend_from_slice(&encoded);
    (out.len() < raw.len()).then_some(out)
}

fn decompress_omega_max_chunk(payload: &[u8], orig_len: usize) -> io::Result<Vec<u8>> {
    if payload.len() < 5 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Short OMEGA hdr",
        ));
    }
    let stage1_tag = payload[0];
    let encoded_len = u32::from_le_bytes([payload[1], payload[2], payload[3], payload[4]]) as usize;
    if 5 + encoded_len > payload.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Truncated OMEGA payload",
        ));
    }
    let stage1_data = decode_bwt_mtf_rle0_rans(&payload[5..5 + encoded_len])?;
    match stage1_tag {
        0 => Ok(stage1_data),
        1 => vq_wrt_decode(&stage1_data, orig_len),
        2 => Ok(delta_decode(&stage1_data)),
        _ => Err(io::Error::new(io::ErrorKind::InvalidData, "Bad OMEGA tag")),
    }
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
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Truncated VQ dict",
            ));
        }
        let len = data[off] as usize;
        off += 1;
        if off + len > data.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Truncated VQ tok",
            ));
        }
        dict.push(&data[off..off + len]);
        off += len;
    }
    if off + 4 > data.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Truncated VQ len",
        ));
    }
    let body_len =
        u32::from_le_bytes([data[off], data[off + 1], data[off + 2], data[off + 3]]) as usize;
    off += 4;
    if off + body_len > data.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Truncated VQ body",
        ));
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
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Truncated VQ esc",
                ));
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
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Truncated VQ tier2",
                ));
            }
            let idx = VQ_TIER1_COUNT + (hi << 8) + (body[i] as usize);
            out.extend_from_slice(
                dict.get(idx)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad VQ tier2"))?,
            );
            i += 1;
        } else if b == VQ_TIER3_BASE {
            if i + 2 >= body.len() {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Truncated VQ tier3",
                ));
            }
            let idx = tier2_limit + ((body[i + 1] as usize) << 8) + (body[i + 2] as usize);
            out.extend_from_slice(
                dict.get(idx)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad VQ tier3"))?,
            );
            i += 3;
        } else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Reserved VQ byte",
            ));
        }
    }
    if out.len() != expected_len {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "VQ length mismatch",
        ));
    }
    Ok(out)
}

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
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Short MT tables",
        ));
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

fn wrt_decode(data: &[u8], expected_len: usize) -> io::Result<Vec<u8>> {
    if data.len() < 2 {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Empty WRT payload",
        ));
    }
    let count = u16::from_le_bytes([data[0], data[1]]) as usize;
    let mut off = 2usize;
    let mut dict: Vec<&[u8]> = Vec::with_capacity(count);
    for _ in 0..count {
        if off >= data.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Truncated WRT dict",
            ));
        }
        let len = data[off] as usize;
        off += 1;
        if off + len > data.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Truncated WRT token",
            ));
        }
        dict.push(&data[off..off + len]);
        off += len;
    }
    if off + 4 > data.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Truncated WRT body len",
        ));
    }
    let body_len =
        u32::from_le_bytes([data[off], data[off + 1], data[off + 2], data[off + 3]]) as usize;
    off += 4;
    if off + body_len > data.len() {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Truncated WRT body",
        ));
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
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Truncated WRT escape",
                ));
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
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Truncated WRT tier2",
                ));
            }
            let idx = WRT_TIER1_COUNT + (hi << 8) + (body[i] as usize);
            out.extend_from_slice(
                dict.get(idx)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad WRT tier2"))?,
            );
            i += 1;
        } else {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Reserved WRT byte",
            ));
        }
    }
    if out.len() != expected_len {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "WRT length mismatch",
        ));
    }
    Ok(out)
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
        let block_len = u32::from_le_bytes([
            payload[off],
            payload[off + 1],
            payload[off + 2],
            payload[off + 3],
        ]) as usize;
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
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Short BWT payload",
            ));
        }
        let rle = multi_table_rans_decode_with_max(&payload[off..off + coded_len], BWT_NUM_TABLES)?;
        off += coded_len;
        let bwt_col = mtf_rle0_decode(&rle, block_len)?;
        drop(rle);
        let decoded = bwt_decode(&bwt_col, primary_idx)?;
        drop(bwt_col);
        stage1_data.extend_from_slice(&decoded);
    }
    if stage1_data.len() != stage1_len {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Stage1 len",
        ));
    }
    match stage1_tag {
        0 => Ok(stage1_data),
        1 => wrt_decode(&stage1_data, orig_len),
        2 => Ok(delta_decode(&stage1_data)),
        _ => Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Bad stage1 tag",
        )),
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
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Empty WORD_FAST",
        ));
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
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Empty DICT_CM",
        ));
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
        let bits = if ultra { LZ_HASH_BITS } else { 18 };
        let win = CHUNK_SIZE_ULTRA;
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
        (
            lo as u8,
            RansSymbol {
                start: cdf[lo],
                freq: freqs[lo],
            },
        )
    })
}

fn encode_hybrid_fast_payload(stream: &LzTokenStream) -> Vec<u8> {
    let types_enc = encode_order1_rans(&stream.token_types);
    let lits_enc = encode_order1_rans(&stream.literals);
    let lens_bytes: Vec<u8> = stream
        .match_lens
        .iter()
        .flat_map(|l| l.to_le_bytes())
        .collect();
    let dists_bytes: Vec<u8> = stream
        .match_dists
        .iter()
        .flat_map(|d| d.to_le_bytes())
        .collect();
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

// ============================================================================
// CHUNK COMPRESSOR & DECOMPRESSOR (FLAG_GRANDMASTER = 13 + LEGACY 0..=12)
// ============================================================================

struct CompressedChunk {
    flags: u8,
    orig_len: u32,
    crc: u32,
    payload: Vec<u8>,
}

#[inline]
fn effective_high_entropy_threshold(ultra: bool, raw_len: usize) -> f64 {
    if ultra && raw_len > ULTRA_ENTROPY_BYPASS_MIN_BYTES {
        ULTRA_HIGH_ENTROPY_THRESHOLD
    } else {
        HIGH_ENTROPY_THRESHOLD
    }
}

fn compress_chunk(
    raw: &[u8],
    lz: &mut FastLzMatcher,
    ultra: bool,
    grandmaster: bool,
    global_wiki: Option<&GlobalWikiIndex>,
    apotheosis_hdr: Option<&ApotheosisHeader>,
    _gm_dict: Option<&GrandmasterDict>,
    sais_sem: &SaisSemaphore,
    gm_mixer: Option<&mut ContextMixer6Head>,
    chunk_idx: usize,
) -> CompressedChunk {
    if grandmaster {
        let m = gm_mixer.expect("grandmaster mixer required");
        return compress_grandmaster_chunk(chunk_idx, raw, apotheosis_hdr, sais_sem, m);
    }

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
    let ent = shannon_entropy(raw);
    let text_like = is_text_like(raw) || is_wiki_xml_chunk(raw);
    let entropy_threshold = effective_high_entropy_threshold(ultra, raw.len());

    if ent >= entropy_threshold && text_like {
        return CompressedChunk {
            flags: FLAG_STORE,
            orig_len,
            crc,
            payload: raw.to_vec(),
        };
    }

    if let Some(unwrapped) = deflate_codec::unwrap_zlib_chunk(raw) {
        let coded = encode_hybrid_fast_payload(&lz.compress_lz77(&unwrapped));
        let unw_len = unwrapped.len() as u32;
        drop(unwrapped);
        let mut p = Vec::with_capacity(5 + coded.len());
        p.push(1u8);
        p.extend_from_slice(&unw_len.to_le_bytes());
        p.extend_from_slice(&coded);
        drop(coded);
        if p.len() < raw.len() {
            return CompressedChunk {
                flags: FLAG_ZLIB_UNWRAP,
                orig_len,
                crc,
                payload: p,
            };
        }
    }

    if !text_like {
        let delta = delta_encode(raw);
        let delta_ent = shannon_entropy(&delta);

        if delta_ent + 0.15 < ent {
            let delta_rans = encode_order1_rans(&delta);
            if delta_rans.len() + 4 < raw.len() {
                let mut p = Vec::with_capacity(4 + delta_rans.len());
                p.extend_from_slice(b"DLTR");
                p.extend_from_slice(&delta_rans);
                return CompressedChunk {
                    flags: FLAG_DELTA,
                    orig_len,
                    crc,
                    payload: p,
                };
            }
        }

        let coded = encode_hybrid_fast_payload(&lz.compress_lz77(&delta));
        if coded.len() < raw.len() {
            return CompressedChunk {
                flags: FLAG_DELTA,
                orig_len,
                crc,
                payload: coded,
            };
        }
        drop(coded);

        let delta_rans = encode_order1_rans(&delta);
        drop(delta);
        if delta_rans.len() + 4 < raw.len() {
            let mut p = Vec::with_capacity(4 + delta_rans.len());
            p.extend_from_slice(b"DLTR");
            p.extend_from_slice(&delta_rans);
            return CompressedChunk {
                flags: FLAG_DELTA,
                orig_len,
                crc,
                payload: p,
            };
        }
    }

    if ent >= entropy_threshold {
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
        let ratio_ok = coded.len() * 100 < sample.len() * 99;
        drop(coded);
        if !ratio_ok {
            return CompressedChunk {
                flags: FLAG_STORE,
                orig_len,
                crc,
                payload: raw.to_vec(),
            };
        }
    }

    if text_like {
        if ultra || apotheosis_hdr.is_some() {
            if let Some(payload) = compress_apotheosis_chunk(raw, apotheosis_hdr, sais_sem) {
                return CompressedChunk {
                    flags: FLAG_APOTHEOSIS,
                    orig_len,
                    crc,
                    payload,
                };
            }
        }
        if let Some(payload) = compress_omega_max_chunk(raw, global_wiki, sais_sem) {
            return CompressedChunk {
                flags: FLAG_OMEGA_MAX,
                orig_len,
                crc,
                payload,
            };
        }
    }

    let coded = encode_hybrid_fast_payload(&lz.compress_lz77(raw));
    if coded.len() + 5 < raw.len() {
        let mut p = Vec::with_capacity(5 + coded.len());
        p.push(0u8);
        p.extend_from_slice(&orig_len.to_le_bytes());
        p.extend_from_slice(&coded);
        drop(coded);
        return CompressedChunk {
            flags: FLAG_HYBRID_FAST,
            orig_len,
            crc,
            payload: p,
        };
    }
    drop(coded);

    CompressedChunk {
        flags: FLAG_STORE,
        orig_len,
        crc,
        payload: raw.to_vec(),
    }
}

fn decompress_chunk(
    flags: u8,
    orig_len: usize,
    expected_crc: u32,
    payload: &[u8],
    apotheosis_hdr: Option<&ApotheosisHeader>,
    gm_dict: Option<&GrandmasterDict>,
    gm_mixer: &mut ContextMixer6Head,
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
        FLAG_GRANDMASTER => {
            decompress_grandmaster_chunk(payload, orig_len, apotheosis_hdr, gm_dict, gm_mixer)
                .map_err(|e| corrupt_err("GRANDMASTER", e))?
        }
        FLAG_APOTHEOSIS => decompress_apotheosis_chunk(payload, orig_len, apotheosis_hdr)
            .map_err(|e| corrupt_err("APOTHEOSIS", e))?,
        FLAG_OMEGA_MAX => decompress_omega_max_chunk(payload, orig_len)
            .map_err(|e| corrupt_err("OMEGA_MAX", e))?,
        FLAG_BWT_WRT => decompress_bwt_wrt_chunk(payload, orig_len)
            .map_err(|e| corrupt_err("BWT_WRT", e))?,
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
            let d = if payload.starts_with(b"DLTR") {
                decode_order1_rans(&payload[4..], orig_len)
                    .map_err(|e| corrupt_err("DELTA_RANS", e))?
            } else {
                decode_hybrid_fast_payload(payload, orig_len)
                    .map_err(|e| corrupt_err("DELTA", e))?
            };
            delta_decode(&d)
        }
        FLAG_DICT_CM | FLAG_DICT_CM_V10 => dyn_dict_decode(payload, orig_len)
            .map_err(|e| corrupt_err("DICT_CM", e))?,
        FLAG_ZLIB_UNWRAP | FLAG_ZLIB_UNWRAP_V11 => {
            if payload.len() < 5 {
                return Err(corrupt_err(
                    "ZLIB_UNWRAP",
                    io::Error::new(io::ErrorKind::InvalidData, "Short zlib hdr"),
                ));
            }
            let sub_fmt = payload[0];
            let unw_len =
                u32::from_le_bytes([payload[1], payload[2], payload[3], payload[4]]) as usize;
            if sub_fmt != 1 {
                return Err(corrupt_err(
                    "ZLIB_UNWRAP",
                    io::Error::new(
                        io::ErrorKind::InvalidData,
                        "Unsupported legacy zlib format",
                    ),
                ));
            }
            let unwrapped = decode_hybrid_fast_payload(&payload[5..], unw_len)
                .map_err(|e| corrupt_err("ZLIB_UNWRAP", e))?;
            deflate_codec::rebuild_zlib_chunk(&unwrapped, orig_len)
                .map_err(|e| corrupt_err("ZLIB_UNWRAP", e))?
        }
        FLAG_RAW_CM | FLAG_CM_V9 => {
            return Err(corrupt_err(
                "LEGACY_CM",
                io::Error::new(io::ErrorKind::InvalidData, "Legacy CM stream not supported"),
            ))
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
// STREAMING VERIFICATION HELPERS (256 KB BufReader, ZERO FULL-FILE READS)
// ============================================================================

fn verify_files_equal_streaming(a: &Path, b: &Path) -> io::Result<bool> {
    let ma = fs::metadata(a)?;
    let mb = fs::metadata(b)?;
    if ma.len() != mb.len() {
        return Ok(false);
    }
    let mut ra = BufReader::with_capacity(VERIFY_BUF_SIZE, File::open(a)?);
    let mut rb = BufReader::with_capacity(VERIFY_BUF_SIZE, File::open(b)?);
    let mut ba = vec![0u8; VERIFY_BUF_SIZE];
    let mut bb = vec![0u8; VERIFY_BUF_SIZE];
    loop {
        let na = ra.read(&mut ba)?;
        let nb = rb.read(&mut bb)?;
        if na != nb {
            return Ok(false);
        }
        if na == 0 {
            return Ok(true);
        }
        if ba[..na] != bb[..nb] {
            return Ok(false);
        }
    }
}

fn verify_dirs_equal_streaming(a: &Path, b: &Path) -> io::Result<bool> {
    let mut items_a = Vec::new();
    let mut items_b = Vec::new();
    collect_dir_entries(a, a, &mut items_a)?;
    collect_dir_entries(b, b, &mut items_b)?;
    if items_a.len() != items_b.len() {
        return Ok(false);
    }
    for (ia, ib) in items_a.iter().zip(items_b.iter()) {
        match (ia, ib) {
            (
                DirEntryItem::EmptyDir { rel_path: pa },
                DirEntryItem::EmptyDir { rel_path: pb },
            ) => {
                if pa != pb {
                    return Ok(false);
                }
            }
            (
                DirEntryItem::File {
                    full_path: fa,
                    rel_path: pa,
                    size: sa,
                },
                DirEntryItem::File {
                    full_path: fb,
                    rel_path: pb,
                    size: sb,
                },
            ) => {
                if pa != pb || sa != sb || !verify_files_equal_streaming(fa, fb)? {
                    return Ok(false);
                }
            }
            _ => return Ok(false),
        }
    }
    Ok(true)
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
        return Err(io::Error::new(io::ErrorKind::PermissionDenied, "Abs path"));
    }
    let mut out = PathBuf::new();
    for p in norm.split('/') {
        if p.is_empty() || p == "." {
            continue;
        }
        if p == ".." || p.contains(':') {
            return Err(io::Error::new(io::ErrorKind::PermissionDenied, "Traversal"));
        }
        out.push(p);
    }
    Ok(out)
}

fn collect_dir_entries(base: &Path, cur: &Path, out: &mut Vec<DirEntryItem>) -> io::Result<usize> {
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
    grandmaster: bool,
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

    let apotheosis_hdr = if grandmaster && mode == MODE_SINGLE_FILE {
        scan_apotheosis_header_bounded(input, expected_total, GM_HEADER_SCAN_BYTES)?
    } else if !grandmaster && mode == MODE_SINGLE_FILE {
        scan_apotheosis_header(input, expected_total, ultra)?
    } else {
        None
    };
    let gm_dict: Option<GrandmasterDict> = None;
    let global_wiki: Option<GlobalWikiIndex> = None;

    let chunk_cap = if grandmaster {
        CHUNK_SIZE_GRANDMASTER
    } else if ultra {
        CHUNK_SIZE_ULTRA
    } else {
        CHUNK_SIZE_STD
    };
    let num_threads = if grandmaster { 1 } else { threads.max(1) };
    let mut out_file = BufWriter::with_capacity(IO_BUF_SIZE, File::create(output)?);
    let mut mode_byte = mode;
    if ultra {
        mode_byte |= ULTRA_MODE_BIT;
    }
    if apotheosis_hdr.is_some() {
        mode_byte |= APOTHEOSIS_BIT;
    }
    if grandmaster {
        mode_byte |= GRANDMASTER_MODE_BIT;
    }
    out_file.write_all(MAGIC)?;
    out_file.write_all(&[mode_byte])?;
    out_file.write_all(&expected_total.to_le_bytes())?;
    let mut comp_total = 13u64;

    if let Some(ref ah) = apotheosis_hdr {
        let ah_bytes = ah.serialize();
        out_file.write_all(&(ah_bytes.len() as u64).to_le_bytes())?;
        out_file.write_all(&ah_bytes)?;
        comp_total += 8 + ah_bytes.len() as u64;
        drop(ah_bytes);
    }

    let max_sais_workers = if grandmaster {
        1
    } else if ultra {
        num_threads
    } else {
        MAX_CONCURRENT_SAIS_WORKERS_STD
    };
    let sais_sem = Arc::new(SaisSemaphore::new(max_sais_workers));

    if grandmaster {
        let mut gm_mixer = ContextMixer6Head::new();
        let (job_tx, job_rx) = mpsc::sync_channel::<(usize, Vec<u8>)>(1);
        let input_owned = input.to_path_buf();
        let hdr_ref = apotheosis_hdr.as_ref();
        let (streamed, chunks_written) = thread::scope(|s| {
            let prod = s.spawn(|| {
                stream_input_into_chunks(
                    &input_owned,
                    mode,
                    dir_items.as_deref(),
                    chunk_cap,
                    job_tx,
                )
            });
            let mut count = 0usize;
            while let Ok((seq, raw)) = job_rx.recv() {
                let c = compress_grandmaster_chunk(seq, &raw, hdr_ref, &sais_sem, &mut gm_mixer);
                drop(raw);
                out_file.write_all(&[c.flags])?;
                out_file.write_all(&c.orig_len.to_le_bytes())?;
                out_file.write_all(&(c.payload.len() as u32).to_le_bytes())?;
                out_file.write_all(&c.crc.to_le_bytes())?;
                out_file.write_all(&c.payload)?;
                out_file.flush()?;
                comp_total += 13 + c.payload.len() as u64;
                count += 1;
            }
            Ok::<_, io::Error>((prod.join().unwrap()?, count))
        })?;
        drop(gm_mixer);
        out_file.write_all(&[EOS_MARKER])?;
        out_file.flush()?;
        return Ok((streamed, comp_total + 1, mode, chunks_written));
    }

    let chan_cap = 1usize;
    let (job_tx, job_rx) = mpsc::sync_channel::<(usize, Vec<u8>)>(chan_cap);
    let (res_tx, res_rx) = mpsc::sync_channel::<(usize, CompressedChunk)>(chan_cap);
    let shared_rx = Arc::new(Mutex::new(job_rx));
    let handles: Vec<_> = (0..num_threads)
        .map(|_| {
            let (rx, tx) = (Arc::clone(&shared_rx), res_tx.clone());
            let gw_worker = global_wiki.clone();
            let ah_worker = apotheosis_hdr.clone();
            let gd_worker = gm_dict.clone();
            let sem_worker = Arc::clone(&sais_sem);
            thread::spawn(move || {
                let mut lz = FastLzMatcher::new(ultra);
                while let Ok((seq, raw)) = rx.lock().unwrap().recv() {
                    let c = compress_chunk(
                        &raw,
                        &mut lz,
                        ultra,
                        false,
                        gw_worker.as_ref(),
                        ah_worker.as_ref(),
                        gd_worker.as_ref(),
                        &sem_worker,
                        None,
                        seq,
                    );
                    drop(raw);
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
) -> io::Result<(
    u8,
    u64,
    Option<ApotheosisHeader>,
    Option<GrandmasterDict>,
)> {
    let mut magic = [0u8; 4];
    reader.read_exact(&mut magic)?;
    if &magic != MAGIC {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad magic"));
    }
    let mut mode_b = [0u8; 1];
    reader.read_exact(&mut mode_b)?;
    let mut total_b = [0u8; 8];
    reader.read_exact(&mut total_b)?;
    let mode = mode_b[0]
        & !(ULTRA_MODE_BIT | GLOBAL_WIKI_BIT | APOTHEOSIS_BIT | GRANDMASTER_MODE_BIT);
    let has_grandmaster = (mode_b[0] & GRANDMASTER_MODE_BIT) != 0;
    let has_global_wiki = (mode_b[0] & GLOBAL_WIKI_BIT) != 0;
    let has_apotheosis = (mode_b[0] & APOTHEOSIS_BIT) != 0;
    let expected_total = u64::from_le_bytes(total_b);

    let mut gm_dict: Option<GrandmasterDict> = None;
    let apotheosis_hdr = if has_apotheosis {
        let mut len_b = [0u8; 8];
        reader.read_exact(&mut len_b)?;
        let ah_len = u64::from_le_bytes(len_b) as usize;
        let mut ah_bytes = vec![0u8; ah_len];
        reader.read_exact(&mut ah_bytes)?;
        Some(ApotheosisHeader::deserialize(&ah_bytes)?)
    } else if has_grandmaster {
        let mut len_b = [0u8; 8];
        reader.read_exact(&mut len_b)?;
        let gd_len = u64::from_le_bytes(len_b) as usize;
        let mut gd_bytes = vec![0u8; gd_len];
        reader.read_exact(&mut gd_bytes)?;
        gm_dict = Some(GrandmasterDict::deserialize(&gd_bytes)?);
        None
    } else if has_global_wiki {
        let mut len_b = [0u8; 8];
        reader.read_exact(&mut len_b)?;
        let gw_len = u64::from_le_bytes(len_b) as usize;
        let mut gw_bytes = vec![0u8; gw_len];
        reader.read_exact(&mut gw_bytes)?;
        let _gw = GlobalWikiIndex::deserialize(&gw_bytes)?;
        None
    } else {
        None
    };

    Ok((mode, expected_total, apotheosis_hdr, gm_dict))
}

struct ChunkStreamDecoder<'a, R: Read> {
    reader: &'a mut R,
    apotheosis_hdr: Option<ApotheosisHeader>,
    gm_dict: Option<GrandmasterDict>,
    gm_mixer: ContextMixer6Head,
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
            self.apotheosis_hdr.as_ref(),
            self.gm_dict.as_ref(),
            &mut self.gm_mixer,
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
    let (mode, expected_total, apotheosis_hdr, gm_dict) = read_archive_header(&mut reader)?;
    let mut stream = ChunkStreamDecoder {
        reader: &mut reader,
        apotheosis_hdr,
        gm_dict,
        gm_mixer: ContextMixer6Head::new(),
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
    let (mode, expected_total, apotheosis_hdr, gm_dict) = read_archive_header(&mut reader)?;
    let mut stream = ChunkStreamDecoder {
        reader: &mut reader,
        apotheosis_hdr,
        gm_dict,
        gm_mixer: ContextMixer6Head::new(),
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
            let grandmaster = args[4..].iter().any(|a| a == "--grandmaster");
            let t0 = Instant::now();
            let (orig, comp, mode, chunks) = compress_path(
                Path::new(&args[2]),
                Path::new(&args[3]),
                threads,
                ultra,
                grandmaster,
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
            let src = Path::new(&args[2]);
            let threads = parse_threads(&args[3..]);
            let ultra = args[3..].iter().any(|a| a == "--ultra");
            let grandmaster = args[3..].iter().any(|a| a == "--grandmaster");
            let tmp = env::temp_dir().join(format!("ifc_bench_{}", std::process::id()));
            fs::create_dir_all(&tmp)?;
            let arc = tmp.join("b.ifc");
            let rst = tmp.join("r");
            let t0 = Instant::now();
            let (orig, comp, _, chunks) =
                compress_path(src, &arc, threads, ultra, grandmaster)?;
            let cs = t0.elapsed().as_secs_f64().max(1e-6);
            let t1 = Instant::now();
            let (_, mode, _) = decompress_path(&arc, &rst)?;
            let ds = t1.elapsed().as_secs_f64().max(1e-6);
            let equal = if mode == MODE_DIR_TREE {
                verify_dirs_equal_streaming(src, &rst)?
            } else {
                verify_files_equal_streaming(src, &rst)?
            };
            let _ = fs::remove_dir_all(&tmp);
            if !equal {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "Benchmark verification mismatch",
                ));
            }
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
