//! Zero-dependency RFC 1951 (zlib / PDF FlateDecode) lossless stream unwrapper & exact rebuilder.
//!
//! Separates embedded zlib/DEFLATE streams into structured, byte-aligned sub-streams
//! (literal bytes, length/distance tokens, block headers, and gap bytes) so the IFC9 v2.0
//! PAQ-style Context Mixer can compress beyond standard order-0 Huffman inside PDFs/ZIPs/PNGs.
//! Every unwrapped stream is verified for 100% bit-exact round-trip equality before acceptance.

use std::io;

const MAGIC_ZUNW: &[u8; 4] = b"ZUN1";

const LEN_BASE: [u16; 29] = [
    3, 4, 5, 6, 7, 8, 9, 10, 11, 13, 15, 17, 19, 23, 27, 31, 35, 43, 51, 59, 67, 83, 99, 115,
    131, 163, 195, 227, 258,
];
const LEN_EXTRA: [u8; 29] = [
    0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 3, 4, 4, 4, 4, 5, 5, 5, 5, 0,
];
const DIST_BASE: [u16; 30] = [
    1, 2, 3, 4, 5, 7, 9, 13, 17, 25, 33, 49, 65, 97, 129, 193, 257, 385, 513, 769, 1025, 1537,
    2049, 3073, 4097, 6145, 8193, 12289, 16385, 24577,
];
const DIST_EXTRA: [u8; 30] = [
    0, 0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 11, 11, 12, 12, 13,
    13,
];
const CL_ORDER: [usize; 19] = [
    16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15,
];

// ============================================================================
// LSB-FIRST BITSTREAM READER / WRITER (RFC 1951)
// ============================================================================

struct DeflateBitReader<'a> {
    data: &'a [u8],
    byte_pos: usize,
    bit_buf: u64,
    bits_in_buf: u32,
}

impl<'a> DeflateBitReader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self {
            data,
            byte_pos: 0,
            bit_buf: 0,
            bits_in_buf: 0,
        }
    }

    #[inline]
    fn fill(&mut self) {
        while self.bits_in_buf <= 56 && self.byte_pos < self.data.len() {
            self.bit_buf |= (self.data[self.byte_pos] as u64) << self.bits_in_buf;
            self.byte_pos += 1;
            self.bits_in_buf += 8;
        }
    }

    #[inline]
    fn read_bits(&mut self, n: u32) -> Option<u32> {
        if n == 0 {
            return Some(0);
        }
        self.fill();
        if self.bits_in_buf < n {
            return None;
        }
        let mask = (1u64 << n) - 1;
        let val = (self.bit_buf & mask) as u32;
        self.bit_buf >>= n;
        self.bits_in_buf -= n;
        Some(val)
    }

    #[inline]
    fn align_byte(&mut self) {
        let skip = self.bits_in_buf & 7;
        if skip > 0 {
            self.bit_buf >>= skip;
            self.bits_in_buf -= skip;
        }
    }

    #[inline]
    fn read_aligned_bytes(&mut self, count: usize) -> Option<Vec<u8>> {
        self.align_byte();
        let mut out = Vec::with_capacity(count);
        while out.len() < count {
            let b = self.read_bits(8)? as u8;
            out.push(b);
        }
        Some(out)
    }

    #[inline]
    fn bytes_consumed(&self) -> usize {
        self.byte_pos - (self.bits_in_buf / 8) as usize
    }
}

struct DeflateBitWriter {
    buf: Vec<u8>,
    bit_buf: u64,
    bits_in_buf: u32,
}

impl DeflateBitWriter {
    fn with_capacity(cap: usize) -> Self {
        Self {
            buf: Vec::with_capacity(cap),
            bit_buf: 0,
            bits_in_buf: 0,
        }
    }

    #[inline]
    fn write_bits_lsb(&mut self, val: u32, n: u32) {
        if n == 0 {
            return;
        }
        self.bit_buf |= (val as u64) << self.bits_in_buf;
        self.bits_in_buf += n;
        while self.bits_in_buf >= 8 {
            self.buf.push((self.bit_buf & 0xFF) as u8);
            self.bit_buf >>= 8;
            self.bits_in_buf -= 8;
        }
    }

    #[inline]
    fn write_huff(&mut self, code: u32, len: u8) {
        // Canonical Huffman codes are stored MSB-first in RFC 1951 bitstreams
        let mut rev = 0u32;
        let mut c = code;
        for _ in 0..len {
            rev = (rev << 1) | (c & 1);
            c >>= 1;
        }
        self.write_bits_lsb(rev, len as u32);
    }

    #[inline]
    fn align_byte(&mut self) {
        let rem = self.bits_in_buf & 7;
        if rem > 0 {
            self.write_bits_lsb(0, 8 - rem);
        }
    }

    #[inline]
    fn write_aligned_bytes(&mut self, bytes: &[u8]) {
        self.align_byte();
        self.buf.extend_from_slice(bytes);
    }

    fn finish(mut self) -> Vec<u8> {
        self.align_byte();
        self.buf
    }
}

// ============================================================================
// CANONICAL HUFFMAN CODEC
// ============================================================================

struct HuffTable {
    codes: Vec<u32>,
    lengths: Vec<u8>,
    max_len: u8,
    bl_count: [u32; 16],
    first_code: [u32; 16],
    first_sym: [usize; 16],
    sorted_syms: Vec<u16>,
}

impl HuffTable {
    fn from_lengths(lengths: &[u8]) -> Option<Self> {
        let mut bl_count = [0u32; 16];
        let mut max_len = 0u8;
        for &l in lengths {
            if l > 15 {
                return None;
            }
            if l > 0 {
                bl_count[l as usize] += 1;
                if l > max_len {
                    max_len = l;
                }
            }
        }
        let mut next_code = [0u32; 16];
        let mut first_code = [0u32; 16];
        let mut code = 0u32;
        for bits in 1..=15 {
            code = (code + bl_count[bits - 1]) << 1;
            next_code[bits] = code;
            first_code[bits] = code;
        }
        let mut first_sym = [0usize; 16];
        let mut total = 0usize;
        for bits in 1..=15 {
            first_sym[bits] = total;
            total += bl_count[bits] as usize;
        }
        let mut sorted_syms = vec![0u16; total];
        let mut insert_pos = first_sym;
        let mut codes = vec![0u32; lengths.len()];
        for (sym, &l) in lengths.iter().enumerate() {
            if l > 0 {
                let b = l as usize;
                codes[sym] = next_code[b];
                next_code[b] += 1;
                sorted_syms[insert_pos[b]] = sym as u16;
                insert_pos[b] += 1;
            }
        }
        Some(Self {
            codes,
            lengths: lengths.to_vec(),
            max_len,
            bl_count,
            first_code,
            first_sym,
            sorted_syms,
        })
    }

    #[inline]
    fn decode(&self, r: &mut DeflateBitReader<'_>) -> Option<u16> {
        let mut code = 0u32;
        for len in 1..=(self.max_len as usize) {
            let bit = r.read_bits(1)?;
            code = (code << 1) | bit;
            let cnt = self.bl_count[len];
            if cnt > 0 && code >= self.first_code[len] && code < self.first_code[len] + cnt {
                let idx = self.first_sym[len] + (code - self.first_code[len]) as usize;
                return Some(self.sorted_syms[idx]);
            }
        }
        None
    }
}

fn fixed_lit_lengths() -> Vec<u8> {
    let mut lens = vec![0u8; 288];
    for i in 0..=143 {
        lens[i] = 8;
    }
    for i in 144..=255 {
        lens[i] = 9;
    }
    for i in 256..=279 {
        lens[i] = 7;
    }
    for i in 280..=287 {
        lens[i] = 8;
    }
    lens
}

fn fixed_dist_lengths() -> Vec<u8> {
    vec![5u8; 32]
}

fn read_dynamic_lengths(
    r: &mut DeflateBitReader<'_>,
    meta_out: &mut Vec<u8>,
) -> Option<(Vec<u8>, Vec<u8>)> {
    let hlit = r.read_bits(5)? as usize + 257;
    let hdist = r.read_bits(5)? as usize + 1;
    let hclen = r.read_bits(4)? as usize + 4;
    if hlit > 286 || hdist > 30 {
        return None;
    }
    meta_out.push((hlit - 257) as u8);
    meta_out.push((hdist - 1) as u8);
    meta_out.push((hclen - 4) as u8);

    let mut cl_lens = [0u8; 19];
    for i in 0..hclen {
        let v = r.read_bits(3)? as u8;
        cl_lens[CL_ORDER[i]] = v;
        meta_out.push(v);
    }
    let cl_table = HuffTable::from_lengths(&cl_lens)?;
    let total = hlit + hdist;
    let mut lens = Vec::with_capacity(total);
    while lens.len() < total {
        let sym = cl_table.decode(r)?;
        meta_out.push(sym as u8);
        match sym {
            0..=15 => lens.push(sym as u8),
            16 => {
                let prev = *lens.last()?;
                let extra = r.read_bits(2)? as usize;
                meta_out.push(extra as u8);
                let rep = 3 + extra;
                for _ in 0..rep {
                    lens.push(prev);
                }
            }
            17 => {
                let extra = r.read_bits(3)? as usize;
                meta_out.push(extra as u8);
                let rep = 3 + extra;
                for _ in 0..rep {
                    lens.push(0);
                }
            }
            18 => {
                let extra = r.read_bits(7)? as usize;
                meta_out.push(extra as u8);
                let rep = 11 + extra;
                for _ in 0..rep {
                    lens.push(0);
                }
            }
            _ => return None,
        }
        if lens.len() > total {
            return None;
        }
    }
    let lit_lens = lens[..hlit].to_vec();
    let dist_lens = lens[hlit..].to_vec();
    Some((lit_lens, dist_lens))
}

fn write_dynamic_lengths(
    w: &mut DeflateBitWriter,
    meta: &mut &[u8],
) -> io::Result<(Vec<u8>, Vec<u8>)> {
    if meta.len() < 3 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated zlib dynamic header"));
    }
    let hlit = meta[0] as usize + 257;
    let hdist = meta[1] as usize + 1;
    let hclen = meta[2] as usize + 4;
    *meta = &meta[3..];
    w.write_bits_lsb((hlit - 257) as u32, 5);
    w.write_bits_lsb((hdist - 1) as u32, 5);
    w.write_bits_lsb((hclen - 4) as u32, 4);

    if meta.len() < hclen {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated zlib cl_lens"));
    }
    let mut cl_lens = [0u8; 19];
    for i in 0..hclen {
        let v = meta[i];
        cl_lens[CL_ORDER[i]] = v;
        w.write_bits_lsb(v as u32, 3);
    }
    *meta = &meta[hclen..];
    let cl_table = HuffTable::from_lengths(&cl_lens)
        .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Invalid cl_table"))?;

    let total = hlit + hdist;
    let mut lens = Vec::with_capacity(total);
    while lens.len() < total {
        if meta.is_empty() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated zlib code lengths"));
        }
        let sym = meta[0] as usize;
        *meta = &meta[1..];
        w.write_huff(cl_table.codes[sym], cl_table.lengths[sym]);
        match sym {
            0..=15 => lens.push(sym as u8),
            16 => {
                if meta.is_empty() { return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated CL 16 extra")); }
                let extra = meta[0] as usize;
                *meta = &meta[1..];
                w.write_bits_lsb(extra as u32, 2);
                let prev = *lens.last().unwrap_or(&0);
                for _ in 0..(3 + extra) {
                    lens.push(prev);
                }
            }
            17 => {
                if meta.is_empty() { return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated CL 17 extra")); }
                let extra = meta[0] as usize;
                *meta = &meta[1..];
                w.write_bits_lsb(extra as u32, 3);
                for _ in 0..(3 + extra) {
                    lens.push(0);
                }
            }
            18 => {
                if meta.is_empty() { return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated CL 18 extra")); }
                let extra = meta[0] as usize;
                *meta = &meta[1..];
                w.write_bits_lsb(extra as u32, 7);
                for _ in 0..(11 + extra) {
                    lens.push(0);
                }
            }
            _ => {
                return Err(io::Error::new(io::ErrorKind::InvalidData, "Invalid CL symbol"));
            }
        }
    }
    Ok((lens[..hlit].to_vec(), lens[hlit..].to_vec()))
}

struct ParsedZlib {
    consumed: usize,
    meta: Vec<u8>,
    literals: Vec<u8>,
    lens: Vec<u8>,
    dists: Vec<u8>,
    extra: Vec<u8>,
}

fn adler32(data: &[u8]) -> u32 {
    const MOD_ADLER: u32 = 65521;
    let mut a = 1u32;
    let mut b = 0u32;
    for &byte in data {
        a = (a + byte as u32) % MOD_ADLER;
        b = (b + a) % MOD_ADLER;
    }
    (b << 16) | a
}

fn parse_zlib_stream(input: &[u8]) -> Option<ParsedZlib> {
    if input.len() < 8 {
        return None;
    }
    let cmf = input[0];
    let flg = input[1];
    if cmf != 0x78 || ((cmf as u16) * 256 + (flg as u16)) % 31 != 0 || (flg & 0x20) != 0 {
        return None;
    }

    let mut r = DeflateBitReader::new(&input[2..]);
    let mut meta = Vec::new();
    let mut literals = Vec::new();
    let mut lens = Vec::new();
    let mut dists = Vec::new();
    let mut extra = Vec::new();
    let mut window = Vec::new();

    // Record exact 2-byte zlib header
    meta.push(cmf);
    meta.push(flg);

    loop {
        let bfinal = r.read_bits(1)?;
        let btype = r.read_bits(2)?;
        meta.push(((bfinal << 2) | btype) as u8);

        match btype {
            0 => {
                // Stored block
                let hdr = r.read_aligned_bytes(4)?;
                let len = u16::from_le_bytes([hdr[0], hdr[1]]) as usize;
                let nlen = u16::from_le_bytes([hdr[2], hdr[3]]);
                if (len as u16) ^ nlen != 0xFFFF {
                    return None;
                }
                let raw_blk = r.read_aligned_bytes(len)?;
                meta.extend_from_slice(&hdr);
                meta.extend_from_slice(&raw_blk);
                window.extend_from_slice(&raw_blk);
            }
            1 | 2 => {
                let (lit_lens, dist_lens) = if btype == 1 {
                    (fixed_lit_lengths(), fixed_dist_lengths())
                } else {
                    read_dynamic_lengths(&mut r, &mut meta)?
                };
                let lit_tab = HuffTable::from_lengths(&lit_lens)?;
                let dist_tab = HuffTable::from_lengths(&dist_lens)?;
                loop {
                    let sym = lit_tab.decode(&mut r)?;
                    if sym < 256 {
                        literals.push(sym as u8);
                        lens.push(0); // 0 = literal marker
                        window.push(sym as u8);
                    } else if sym == 256 {
                        lens.push(255); // 255 = end-of-block marker
                        break;
                    } else if sym <= 285 {
                        let l_idx = (sym - 257) as usize;
                        let lex = LEN_EXTRA[l_idx];
                        let l_extra = r.read_bits(lex as u32)? as u8;
                        let match_len = LEN_BASE[l_idx] as usize + l_extra as usize;

                        let d_sym = dist_tab.decode(&mut r)? as usize;
                        if d_sym >= 30 {
                            return None;
                        }
                        let dex = DIST_EXTRA[d_sym];
                        let d_extra = r.read_bits(dex as u32)? as u16;
                        let match_dist = DIST_BASE[d_sym] as usize + d_extra as usize;
                        if match_dist == 0 || match_dist > window.len() {
                            return None;
                        }

                        lens.push((l_idx + 1) as u8); // 1..=29
                        dists.push(d_sym as u8);
                        if lex > 0 {
                            extra.push(l_extra);
                        }
                        if dex > 0 {
                            extra.extend_from_slice(&d_extra.to_le_bytes());
                        }

                        for _ in 0..match_len {
                            let b = window[window.len() - match_dist];
                            window.push(b);
                        }
                    } else {
                        return None;
                    }
                }
            }
            _ => return None,
        }

        if bfinal == 1 {
            break;
        }
    }

    r.align_byte();
    let deflate_bytes = r.bytes_consumed();
    let total_end = 2 + deflate_bytes + 4;
    if total_end > input.len() {
        return None;
    }
    let expected_adler = u32::from_be_bytes([
        input[2 + deflate_bytes],
        input[2 + deflate_bytes + 1],
        input[2 + deflate_bytes + 2],
        input[2 + deflate_bytes + 3],
    ]);
    if adler32(&window) != expected_adler {
        return None;
    }
    meta.extend_from_slice(&expected_adler.to_be_bytes());

    Some(ParsedZlib {
        consumed: total_end,
        meta,
        literals,
        lens,
        dists,
        extra,
    })
}

fn rebuild_zlib_stream(
    meta: &mut &[u8],
    literals: &mut &[u8],
    lens: &mut &[u8],
    dists: &mut &[u8],
    extra: &mut &[u8],
) -> io::Result<Vec<u8>> {
    if meta.len() < 2 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated zlib header"));
    }
    let cmf = meta[0];
    let flg = meta[1];
    *meta = &meta[2..];

    let mut w = DeflateBitWriter::with_capacity(literals.len() + 64);

    loop {
        if meta.is_empty() {
            return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated zlib block flag"));
        }
        let bf_bt = meta[0];
        *meta = &meta[1..];
        let bfinal = (bf_bt >> 2) & 1;
        let btype = bf_bt & 3;
        w.write_bits_lsb(bfinal as u32, 1);
        w.write_bits_lsb(btype as u32, 2);

        match btype {
            0 => {
                if meta.len() < 4 {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated stored len"));
                }
                let len = u16::from_le_bytes([meta[0], meta[1]]) as usize;
                let hdr = &meta[..4];
                *meta = &meta[4..];
                if meta.len() < len {
                    return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated stored blk"));
                }
                let raw_blk = &meta[..len];
                *meta = &meta[len..];
                w.write_aligned_bytes(hdr);
                w.buf.extend_from_slice(raw_blk);
            }
            1 | 2 => {
                let (lit_lens, dist_lens) = if btype == 1 {
                    (fixed_lit_lengths(), fixed_dist_lengths())
                } else {
                    write_dynamic_lengths(&mut w, meta)?
                };
                let lit_tab = HuffTable::from_lengths(&lit_lens)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad lit table"))?;
                let dist_tab = HuffTable::from_lengths(&dist_lens)
                    .ok_or_else(|| io::Error::new(io::ErrorKind::InvalidData, "Bad dist table"))?;
                loop {
                    if lens.is_empty() {
                        return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated lens"));
                    }
                    let tag = lens[0];
                    *lens = &lens[1..];
                    if tag == 0 {
                        if literals.is_empty() {
                            return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated lits"));
                        }
                        let sym = literals[0] as usize;
                        *literals = &literals[1..];
                        w.write_huff(lit_tab.codes[sym], lit_tab.lengths[sym]);
                    } else if tag == 255 {
                        w.write_huff(lit_tab.codes[256], lit_tab.lengths[256]);
                        break;
                    } else {
                        let l_idx = (tag - 1) as usize;
                        let sym = 257 + l_idx;
                        w.write_huff(lit_tab.codes[sym], lit_tab.lengths[sym]);
                        let lex = LEN_EXTRA[l_idx];
                        if lex > 0 {
                            if extra.is_empty() { return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated len extra")); }
                            let l_ex = extra[0] as u32;
                            *extra = &extra[1..];
                            w.write_bits_lsb(l_ex, lex as u32);
                        }
                        if dists.is_empty() {
                            return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated dists"));
                        }
                        let d_sym = dists[0] as usize;
                        *dists = &dists[1..];
                        w.write_huff(dist_tab.codes[d_sym], dist_tab.lengths[d_sym]);
                        let dex = DIST_EXTRA[d_sym];
                        if dex > 0 {
                            if extra.len() < 2 { return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated dist extra")); }
                            let d_ex = u16::from_le_bytes([extra[0], extra[1]]) as u32;
                            *extra = &extra[2..];
                            w.write_bits_lsb(d_ex, dex as u32);
                        }
                    }
                }
            }
            _ => return Err(io::Error::new(io::ErrorKind::InvalidData, "Bad btype")),
        }

        if bfinal == 1 {
            break;
        }
    }

    if meta.len() < 4 {
        return Err(io::Error::new(io::ErrorKind::InvalidData, "Truncated Adler32"));
    }
    let adler = &meta[..4];
    *meta = &meta[4..];

    let mut out = Vec::with_capacity(2 + w.buf.len() + 4);
    out.push(cmf);
    out.push(flg);
    out.extend_from_slice(&w.finish());
    out.extend_from_slice(adler);
    Ok(out)
}

// ============================================================================
// PUBLIC CHUNK UNWRAP / REBUILD INTERFACE
// ============================================================================

/// Scans a chunk for valid zlib/FlateDecode streams, separates them into clean
/// byte-aligned sub-streams, and verifies 100% bit-exact reconstruction.
pub fn unwrap_zlib_chunk(raw: &[u8]) -> Option<Vec<u8>> {
    let mut layout = Vec::new(); // [kind: u8 (0=gap, 1=zlib)] [len: u32 LE] [gap bytes...]
    let mut all_meta = Vec::new();
    let mut all_lits = Vec::new();
    let mut all_lens = Vec::new();
    let mut all_dists = Vec::new();
    let mut all_extra = Vec::new();

    let mut pos = 0usize;
    let mut gap_start = 0usize;
    let mut found_streams = 0usize;
    let mut total_zlib_bytes = 0usize;

    while pos + 8 <= raw.len() {
        if raw[pos] == 0x78 && matches!(raw[pos + 1], 0x01 | 0x5E | 0x9C | 0xDA) {
            if let Some(parsed) = parse_zlib_stream(&raw[pos..]) {
                // Only accept streams that are meaningful and verify 100% bit-exact round-trip
                if parsed.consumed >= 32 {
                    let mut m = parsed.meta.as_slice();
                    let mut lt = parsed.literals.as_slice();
                    let mut ln = parsed.lens.as_slice();
                    let mut ds = parsed.dists.as_slice();
                    let mut ex = parsed.extra.as_slice();
                    if let Ok(rebuilt) = rebuild_zlib_stream(&mut m, &mut lt, &mut ln, &mut ds, &mut ex) {
                        if rebuilt == raw[pos..pos + parsed.consumed] {
                            if pos > gap_start {
                                let gap = &raw[gap_start..pos];
                                layout.push(0);
                                layout.extend_from_slice(&(gap.len() as u32).to_le_bytes());
                                layout.extend_from_slice(gap);
                            }
                            layout.push(1);
                            layout.extend_from_slice(&(parsed.consumed as u32).to_le_bytes());
                            all_meta.extend_from_slice(&parsed.meta);
                            all_lits.extend_from_slice(&parsed.literals);
                            all_lens.extend_from_slice(&parsed.lens);
                            all_dists.extend_from_slice(&parsed.dists);
                            all_extra.extend_from_slice(&parsed.extra);

                            pos += parsed.consumed;
                            gap_start = pos;
                            total_zlib_bytes += parsed.consumed;
                            found_streams += 1;
                            continue;
                        }
                    }
                }
            }
        }
        pos += 1;
    }

    // Avoid wasting CPU running the 12-model mixer on mostly-JPEG/image gap bytes
    // (For small synthetic PDFs, allow unwrap if total chunk <= 16 KB)
    if found_streams == 0 || (raw.len() > 16_384 && total_zlib_bytes * 2 < raw.len()) {
        return None;
    }

    if gap_start < raw.len() {
        let gap = &raw[gap_start..];
        layout.push(0);
        layout.extend_from_slice(&(gap.len() as u32).to_le_bytes());
        layout.extend_from_slice(gap);
    }

    // Container format:
    // [MAGIC_ZUNW 4B] [layout_len u32] [meta_len u32] [lits_len u32] [lens_len u32] [dists_len u32] [extra_len u32]
    // [layout] [meta] [lits] [lens] [dists] [extra]
    let mut out = Vec::with_capacity(
        4 + 24 + layout.len() + all_meta.len() + all_lits.len() + all_lens.len() + all_dists.len() + all_extra.len(),
    );
    out.extend_from_slice(MAGIC_ZUNW);
    for s in [
        layout.len(),
        all_meta.len(),
        all_lits.len(),
        all_lens.len(),
        all_dists.len(),
        all_extra.len(),
    ] {
        out.extend_from_slice(&(s as u32).to_le_bytes());
    }
    out.extend_from_slice(&layout);
    out.extend_from_slice(&all_meta);
    out.extend_from_slice(&all_lits);
    out.extend_from_slice(&all_lens);
    out.extend_from_slice(&all_dists);
    out.extend_from_slice(&all_extra);
    Some(out)
}

pub fn rebuild_zlib_chunk(unwrapped: &[u8], expected_len: usize) -> io::Result<Vec<u8>> {
    if unwrapped.len() < 28 || &unwrapped[0..4] != MAGIC_ZUNW {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            "Invalid ZUN1 container header",
        ));
    }
    let read_u32 = |off: usize| -> usize {
        u32::from_le_bytes([
            unwrapped[off],
            unwrapped[off + 1],
            unwrapped[off + 2],
            unwrapped[off + 3],
        ]) as usize
    };
    let layout_len = read_u32(4);
    let meta_len = read_u32(8);
    let lits_len = read_u32(12);
    let lens_len = read_u32(16);
    let dists_len = read_u32(20);
    let extra_len = read_u32(24);

    let mut off = 28usize;
    let slice_checked = |start: &mut usize, len: usize| -> io::Result<&[u8]> {
        let end = start.checked_add(len).ok_or_else(|| {
            io::Error::new(io::ErrorKind::InvalidData, "ZUN1 section length overflow")
        })?;
        if end > unwrapped.len() {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Truncated ZUN1 section",
            ));
        }
        let s = &unwrapped[*start..end];
        *start = end;
        Ok(s)
    };

    let mut layout = slice_checked(&mut off, layout_len)?;
    let mut meta = slice_checked(&mut off, meta_len)?;
    let mut lits = slice_checked(&mut off, lits_len)?;
    let mut lens = slice_checked(&mut off, lens_len)?;
    let mut dists = slice_checked(&mut off, dists_len)?;
    let mut extra = slice_checked(&mut off, extra_len)?;

    let mut out = Vec::with_capacity(expected_len);
    while !layout.is_empty() {
        if layout.len() < 5 {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                "Truncated ZUN1 layout entry",
            ));
        }
        let kind = layout[0];
        let seg_len = u32::from_le_bytes([layout[1], layout[2], layout[3], layout[4]]) as usize;
        layout = &layout[5..];
        match kind {
            0 => {
                if layout.len() < seg_len {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "Truncated ZUN1 gap bytes",
                    ));
                }
                out.extend_from_slice(&layout[..seg_len]);
                layout = &layout[seg_len..];
            }
            1 => {
                let rebuilt = rebuild_zlib_stream(&mut meta, &mut lits, &mut lens, &mut dists, &mut extra)?;
                if rebuilt.len() != seg_len {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "ZUN1 rebuilt zlib stream length mismatch",
                    ));
                }
                out.extend_from_slice(&rebuilt);
            }
            other => {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidData,
                    format!("Unknown ZUN1 layout kind: {}", other),
                ));
            }
        }
    }

    if out.len() != expected_len {
        return Err(io::Error::new(
            io::ErrorKind::InvalidData,
            format!(
                "ZUN1 rebuilt chunk length mismatch: expected {}, got {}",
                expected_len,
                out.len()
            ),
        ));
    }
    Ok(out)
}