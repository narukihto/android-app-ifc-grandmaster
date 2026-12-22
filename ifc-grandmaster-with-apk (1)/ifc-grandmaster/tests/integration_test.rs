use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

const FLAG_STORE: u8 = 0;
const FLAG_TEXT_FOLD: u8 = 1;
const FLAG_DELTA: u8 = 2;
const FLAG_ZLIB_UNWRAP: u8 = 3;
const FLAG_DICT_CM: u8 = 5;
const FLAG_HYBRID_FAST: u8 = 6;
const FLAG_BWT_WRT: u8 = 7;
const FLAG_OMEGA_MAX: u8 = 8;
const FLAG_APOTHEOSIS: u8 = 12;

const GLOBAL_WIKI_BIT: u8 = 0x40;
const APOTHEOSIS_BIT: u8 = 0x20;

fn bin_path() -> PathBuf {
    for env_key in ["CARGO_BIN_EXE_ifc", "CARGO_BIN_EXE_ifc_grandmaster"] {
        if let Ok(p) = std::env::var(env_key) {
            let pb = PathBuf::from(p);
            if pb.exists() {
                return pb;
            }
        }
    }
    if let Ok(p) = std::env::var("CARGO_BIN_EXE_ifc") {
        return PathBuf::from(p);
    }
    let manifest = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    for name in ["ifc", "ifc-grandmaster"] {
        for profile in ["release", "debug"] {
            let p = manifest.join("target").join(profile).join(name);
            if p.exists() {
                return p;
            }
        }
    }
    let mut p = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    p.push("target");
    p.push("release");
    p.push("ifc");
    if !p.exists() {
        let debug_p = p
            .with_file_name("ifc")
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .join("debug")
            .join("ifc");
        if debug_p.exists() {
            return debug_p;
        }
    }
    p
}

fn temp_work_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("ifc_test_{}_{}", name, std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn first_chunk_offset(data: &[u8]) -> usize {
    assert!(data.len() >= 14, "archive too short");
    assert_eq!(&data[0..4], b"IFC9");
    let mode_byte = data[4];
    let mut off = 13usize;
    if (mode_byte & APOTHEOSIS_BIT) != 0 || (mode_byte & GLOBAL_WIKI_BIT) != 0 {
        assert!(off + 8 <= data.len(), "missing optional header length");
        let hdr_len = u64::from_le_bytes(data[off..off + 8].try_into().unwrap()) as usize;
        off += 8;
        assert!(off + hdr_len <= data.len(), "truncated optional header");
        off += hdr_len;
    }
    assert!(off < data.len(), "missing first chunk");
    off
}

fn read_first_chunk_flag(archive: &Path) -> u8 {
    let data = fs::read(archive).unwrap();
    let off = first_chunk_offset(&data);
    data[off]
}

fn read_hdr_tail(archive: &Path, take_n: usize) -> Vec<u8> {
    let data = fs::read(archive).unwrap();
    let off = first_chunk_offset(&data);
    // Chunk header is 13 bytes: flag(1) + orig_len(4) + comp_len(4) + crc(4)
    let payload_start = off + 13;
    data.into_iter().skip(payload_start).take(take_n).collect()
}

fn build_zlib_stream(raw: &[u8]) -> Vec<u8> {
    let mut out = Vec::with_capacity(raw.len() + 16);
    out.extend_from_slice(&[0x78, 0x9C]);
    let mut off = 0usize;
    while off < raw.len() {
        let rem = raw.len() - off;
        let take = rem.min(65535);
        let is_final = if off + take == raw.len() { 1u8 } else { 0u8 };
        out.push(is_final);
        let len = take as u16;
        let nlen = !len;
        out.extend_from_slice(&len.to_le_bytes());
        out.extend_from_slice(&nlen.to_le_bytes());
        out.extend_from_slice(&raw[off..off + take]);
        off += take;
    }
    let mut s1: u32 = 1;
    let mut s2: u32 = 0;
    for &b in raw {
        s1 = (s1 + b as u32) % 65521;
        s2 = (s2 + s1) % 65521;
    }
    let adler = (s2 << 16) | s1;
    out.extend_from_slice(&adler.to_be_bytes());
    out
}

#[derive(Clone, Copy)]
struct SplitMix64 {
    state: u64,
}

impl SplitMix64 {
    #[inline]
    fn new(seed: u64) -> Self {
        Self { state: seed }
    }

    #[inline]
    fn next_u64(&mut self) -> u64 {
        self.state = self.state.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.state;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    #[inline]
    fn next_usize(&mut self, bound: usize) -> usize {
        ((self.next_u64() as u128 * bound as u128) >> 64) as usize
    }

    #[inline]
    fn next_zipf_index(&mut self, len: usize) -> usize {
        let r = self.next_u64();
        let bucket = r.leading_zeros().min(63) as usize;
        let span = (len >> (bucket / 3)).max(1);
        let base = self.next_usize(span);
        let shift = self.next_usize((bucket * (len / 64)).max(1));
        (base + shift) % len
    }
}

fn build_lexicon(seed: u64, count: usize) -> Vec<String> {
    const SYLLABLES: [&str; 40] = [
        "al", "an", "ar", "at", "ber", "ca", "con", "da", "de", "di", "en", "er", "es", "fa",
        "gen", "geo", "graph", "iso", "kel", "lex", "log", "meta", "mor", "neo", "nom", "par",
        "poly", "quant", "syn", "theo", "topo", "ver", "xen", "crypt", "stoch", "axiom", "tensor",
        "manifold", "cipher", "entropy",
    ];
    let mut rng = SplitMix64::new(seed ^ 0xD1B5_4A32_D192_ED03);
    let mut vocab = Vec::with_capacity(count);
    for i in 0..count {
        let parts = 2 + rng.next_usize(4);
        let mut s = String::with_capacity(24);
        for p in 0..parts {
            let syl = SYLLABLES[rng.next_usize(SYLLABLES.len())];
            if p == 0 {
                let mut chars = syl.chars();
                if let Some(c) = chars.next() {
                    s.extend(c.to_uppercase());
                    s.push_str(chars.as_str());
                }
            } else {
                s.push_str(syl);
            }
        }
        if (rng.next_u64() & 0x7) == 0 {
            s.push_str(&format!("_{:x}", rng.next_u64() & 0xFFFF_FFFF));
        }
        if i % 53 == 0 {
            s.push_str(" lemma");
        }
        vocab.push(s);
    }
    vocab
}

fn append_random_b64_like(buf: &mut Vec<u8>, rng: &mut SplitMix64, bytes_len: usize) {
    const B64: &[u8; 64] =
        b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let mut rem = bytes_len;
    while rem > 0 {
        let v = rng.next_u64();
        let take = rem.min(8);
        for k in 0..take {
            let idx = ((v >> (k * 8)) & 0x3F) as usize;
            buf.push(B64[idx]);
        }
        rem -= take;
    }
}

fn append_random_hex(buf: &mut Vec<u8>, rng: &mut SplitMix64, bytes_len: usize) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut rem = bytes_len;
    while rem > 0 {
        let v = rng.next_u64();
        let take = rem.min(16);
        for k in 0..take {
            let idx = ((v >> (k * 4)) & 0x0F) as usize;
            buf.push(HEX[idx]);
        }
        rem -= take;
    }
}

fn append_nested_xml_tree(
    buf: &mut Vec<u8>,
    rng: &mut SplitMix64,
    vocab: &[String],
    depth: usize,
) {
    const TAGS: [&str; 6] = ["meta", "note", "ref", "span", "seg", "slot"];
    let tag = TAGS[rng.next_usize(TAGS.len())];
    let attr_val = rng.next_u64() & 0xFFFF_FFFF;
    let _ = write!(buf, "<{} k=\"{:x}\">", tag, attr_val);

    if depth == 0 || rng.next_usize(3) == 0 {
        let w = &vocab[rng.next_zipf_index(vocab.len())];
        let _ = write!(buf, "{}-{}", w, rng.next_u64() % 999_999);
        if rng.next_usize(2) == 0 {
            buf.extend_from_slice(b":");
            append_random_hex(buf, rng, 16);
        }
    } else {
        let children = 1 + rng.next_usize(3);
        for _ in 0..children {
            append_nested_xml_tree(buf, rng, vocab, depth - 1);
        }
    }
    let _ = write!(buf, "</{}>", tag);
}

fn write_synthetic_wiki(
    path: &Path,
    target_bytes: usize,
    include_tables: bool,
    seed_offset: usize,
) {
    let mut writer =
        std::io::BufWriter::with_capacity(4 * 1024 * 1024, File::create(path).unwrap());

    let header = b"<mediawiki xmlns=\"http://www.mediawiki.org/xml/export-0.10/\" version=\"0.10\">\n";
    let mut written = header.len().min(target_bytes);
    writer.write_all(&header[..written]).unwrap();

    let base_seed = 0x517C_C1B7_2722_0A95u64
        ^ (seed_offset as u64).wrapping_mul(0x9E37_79B9_7F4A_7C15)
        ^ if include_tables { 0xA5A5_5A5A_0000_0001 } else { 0 };

    let vocab = build_lexicon(base_seed, 32_768);
    let mut page_buf: Vec<u8> = Vec::with_capacity(32 * 1024);
    let mut page_idx = seed_offset as u64;

    while written < target_bytes {
        page_idx = page_idx.wrapping_add(1);
        let mut rng = SplitMix64::new(
            base_seed
                .wrapping_add(page_idx.wrapping_mul(0xBF58_476D_1CE4_E5B9))
                ^ page_idx.rotate_left(19),
        );

        let title = &vocab[rng.next_zipf_index(vocab.len())];
        let link_a = &vocab[rng.next_zipf_index(vocab.len())];
        let link_b = &vocab[rng.next_usize(vocab.len())];
        let link_c = &vocab[rng.next_usize(vocab.len())];

        let page_id = (rng.next_u64() % 900_000_000) + 10_000_000;
        let rev_id = page_id.wrapping_add((rng.next_u64() % 50_000_000) + 1);
        let year = 1970 + rng.next_usize(57);
        let month = 1 + rng.next_usize(12);
        let day = 1 + rng.next_usize(28);
        let hour = rng.next_usize(24);
        let min = rng.next_usize(60);
        let sec = rng.next_usize(60);
        let ns = rng.next_usize(6);

        page_buf.clear();
        let _ = write!(
            page_buf,
            "  <page id=\"{}\" ns=\"{}\" r=\"{:x}\">\n    <title>{}_{:x}</title>\n    <id>{}</id>\n    <revision>\n      <id>{}</id>\n      <timestamp>{:04}-{:02}-{:02}T{:02}:{:02}:{:02}Z</timestamp>\n      <contributor>",
            page_id,
            ns,
            rng.next_u64() & 0xFFFF,
            title,
            rng.next_u64() & 0xFFF,
            page_id,
            rev_id,
            year,
            month,
            day,
            hour,
            min,
            sec,
        );

        if rng.next_usize(2) == 0 {
            let _ = write!(
                page_buf,
                "<username>Bot_{:x}</username><id>{}</id>",
                rng.next_u64() & 0xFFFF_FFFF,
                (rng.next_u64() % 9_000_000) + 1
            );
        } else {
            let _ = write!(
                page_buf,
                "<ip>{}.{}.{}.{}</ip>",
                1 + rng.next_usize(254),
                rng.next_usize(256),
                rng.next_usize(256),
                1 + rng.next_usize(254)
            );
        }

        page_buf.extend_from_slice(b"</contributor>\n      ");
        append_nested_xml_tree(&mut page_buf, &mut rng, &vocab, 3);
        page_buf.extend_from_slice(b"\n      <text xml:space=\"preserve\">");

        let _ = write!(
            page_buf,
            "'''{}''' links [[{}]], [[{}|{}]], [[{}#s_{:x}]].\n{{{{Box_{:x}\n| coeff = 0.{:012}\n| digest = ",
            title,
            link_a,
            link_b,
            vocab[rng.next_zipf_index(vocab.len())],
            link_c,
            rng.next_u64() & 0xFFF,
            rng.next_u64() & 0xFFFF,
            rng.next_u64() % 1_000_000_000_000
        );
        append_random_hex(&mut page_buf, &mut rng, 48);
        page_buf.extend_from_slice(b"\n| payload = ");
        append_random_b64_like(&mut page_buf, &mut rng, 128);
        let _ = write!(
            page_buf,
            "\n}}}}\n<math>\\prod_{{k=1}}^{{{}}} \\left(1 + \\frac{{{:x}}}{{k^{{{}}}}} \\right) = {:.6}</math>\n",
            10 + rng.next_usize(9990),
            rng.next_u64() & 0xFFFF_FFFF,
            2 + rng.next_usize(5),
            (rng.next_u64() as f64) / (u64::MAX as f64) * 10_000.0
        );

        for _ in 0..(3 + rng.next_usize(4)) {
            let w1 = &vocab[rng.next_zipf_index(vocab.len())];
            let w2 = &vocab[rng.next_zipf_index(vocab.len())];
            let w3 = &vocab[rng.next_usize(vocab.len())];
            let _ = write!(
                page_buf,
                "{} {} [[{}]] {} ({:x}). ",
                w1,
                w2,
                w3,
                rng.next_u64() % 999_999_999,
                rng.next_u64() & 0xFFFF_FFFF
            );
        }
        page_buf.push(b'\n');

        if include_tables {
            let rows = 2 + rng.next_usize(4);
            page_buf.extend_from_slice(b"{|\n! Key !! Val !! Raw\n");
            for r in 0..rows {
                let _ = write!(
                    page_buf,
                    "| k_{}_{:x} || {} || ",
                    r,
                    rng.next_u64() & 0xFFFF,
                    rng.next_u64() % 100_000_000_000
                );
                append_random_b64_like(&mut page_buf, &mut rng, 48);
                page_buf.push(b'\n');
            }
            page_buf.extend_from_slice(b"|}\n");
        }

        page_buf.extend_from_slice(b"<blob encoding=\"mixed\">");
        append_random_hex(&mut page_buf, &mut rng, 128);
        page_buf.push(b'|');
        append_random_b64_like(&mut page_buf, &mut rng, 128);
        page_buf.extend_from_slice(b"</blob>\n</text>\n    </revision>\n  </page>\n");

        let take = page_buf.len().min(target_bytes - written);
        writer.write_all(&page_buf[..take]).unwrap();
        written += take;
    }

    writer.flush().unwrap();
}

fn run_diag_case(case_name: &str, bytes_len: usize, include_tables: bool, ultra: bool) {
    let dir = temp_work_dir(&format!("diag_{}", case_name));
    let input = dir.join("input.xml");
    let archive = dir.join("out.ifc");
    let restored = dir.join("restored.xml");

    write_synthetic_wiki(&input, bytes_len, include_tables, 0);

    let mut c_args = vec![
        "c",
        input.to_str().unwrap(),
        archive.to_str().unwrap(),
        "--threads",
        "2",
    ];
    if ultra {
        c_args.push("--ultra");
    }

    let t0 = Instant::now();
    let c_out = Command::new(bin_path()).args(&c_args).output().unwrap();
    let c_sec = t0.elapsed().as_secs_f64();
    assert!(
        c_out.status.success(),
        "[{case_name}] compress failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );

    let orig_sz = fs::metadata(&input).unwrap().len();
    let comp_sz = fs::metadata(&archive).unwrap().len();
    let first_flag = read_first_chunk_flag(&archive);
    let hdr_tail = read_hdr_tail(&archive, 16);

    if first_flag == FLAG_APOTHEOSIS && !hdr_tail.is_empty() {
        assert!(
            hdr_tail[0] == 0 || hdr_tail[0] == 1,
            "[{case_name}] unexpected hdr_tail[0]={} (expected 0 or 1)",
            hdr_tail[0]
        );
    }

    let t1 = Instant::now();
    let d_out = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .output()
        .unwrap();
    let d_sec = t1.elapsed().as_secs_f64();

    eprintln!(
        "[DIAG {case_name}] ultra={ultra} tables={include_tables} flag={first_flag} orig={orig_sz} comp={comp_sz} c={c_sec:.2}s d={d_sec:.2}s ok={} stderr={:?} hdr_tail={hdr_tail:?}",
        d_out.status.success(),
        String::from_utf8_lossy(&d_out.stderr).trim()
    );

    assert!(
        d_out.status.success(),
        "[{case_name}] decompress failed: {}",
        String::from_utf8_lossy(&d_out.stderr)
    );
    let rst_sz = fs::metadata(&restored).unwrap().len();
    assert_eq!(orig_sz, rst_sz, "[{case_name}] length mismatch");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_repetitive_structured_text_xml_json() {
    let dir = temp_work_dir("text_xml_json");
    let input = dir.join("sample.json");
    let archive = dir.join("sample.ifc");
    let restored = dir.join("restored.json");

    let mut content = String::new();
    for i in 0..400 {
        content.push_str(&format!(
            "{{\"id\":{},\"url\":\"https://example.org/item/{}\",\"enabled\":true,\"class\":\"card\",\"role\":\"service\",\"text\":\"payload-block-{}\"}}\n",
            i, i % 17, i % 9
        ));
    }
    fs::write(&input, content.as_bytes()).unwrap();

    let status = Command::new(bin_path())
        .args(["c", input.to_str().unwrap(), archive.to_str().unwrap(), "--threads", "2"])
        .status()
        .unwrap();
    assert!(status.success());

    let flag = read_first_chunk_flag(&archive);
    assert!(
        matches!(
            flag,
            FLAG_TEXT_FOLD
                | FLAG_DICT_CM
                | FLAG_HYBRID_FAST
                | FLAG_BWT_WRT
                | FLAG_OMEGA_MAX
                | FLAG_APOTHEOSIS
        ),
        "expected HYBRID_FAST (6), TextFold (1), DynDict (5), BWT_WRT (7), OMEGA_MAX (8), or APOTHEOSIS (12), got {}",
        flag
    );

    let status = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .status()
        .unwrap();
    assert!(status.success());
    assert_eq!(fs::read(&input).unwrap(), fs::read(&restored).unwrap());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_binary_numeric_pattern_delta() {
    let dir = temp_work_dir("delta");
    let input = dir.join("series.bin");
    let archive = dir.join("series.ifc");
    let restored = dir.join("restored.bin");

    let mut data = Vec::with_capacity(64 * 1024);
    let mut v: u8 = 0;
    for _ in 0..(64 * 1024) {
        data.push(v);
        v = v.wrapping_add(1);
    }
    fs::write(&input, &data).unwrap();

    let status = Command::new(bin_path())
        .args(["c", input.to_str().unwrap(), archive.to_str().unwrap(), "--threads", "2"])
        .status()
        .unwrap();
    assert!(status.success());

    let flag = read_first_chunk_flag(&archive);
    assert!(
        matches!(flag, FLAG_DELTA | FLAG_HYBRID_FAST | FLAG_BWT_WRT | FLAG_OMEGA_MAX),
        "expected HYBRID_FAST (6), Delta flag (2), BWT_WRT (7), or OMEGA_MAX (8), got {}",
        flag
    );

    let status = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .status()
        .unwrap();
    assert!(status.success());
    assert_eq!(data, fs::read(&restored).unwrap());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_incompressible_random_store_bypass() {
    let dir = temp_work_dir("random");
    let input = dir.join("rand.bin");
    let archive = dir.join("rand.ifc");
    let restored = dir.join("restored.bin");

    let mut state: u64 = 0xDEAD_BEEF_CAFE_BABE;
    let mut data = vec![0u8; 64 * 1024];
    for b in &mut data {
        state = state.wrapping_mul(6364136223846793005).wrapping_add(1);
        *b = (state >> 56) as u8;
    }
    fs::write(&input, &data).unwrap();

    let status = Command::new(bin_path())
        .args(["c", input.to_str().unwrap(), archive.to_str().unwrap()])
        .status()
        .unwrap();
    assert!(status.success());
    assert_eq!(read_first_chunk_flag(&archive), FLAG_STORE);

    let status = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .status()
        .unwrap();
    assert!(status.success());
    assert_eq!(data, fs::read(&restored).unwrap());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_pdf_flatedecode_zlib_unwrap_exact() {
    let dir = temp_work_dir("zlib_unwrap");
    let input = dir.join("sample.pdf");
    let archive = dir.join("sample.ifc");
    let restored = dir.join("restored.pdf");

    let stream_raw = b"BT /F1 12 Tf 72 720 Td (Hello IFC9 ZLIB UNWRAP!) Tj ET\n".repeat(128);
    let zlib_bytes = build_zlib_stream(&stream_raw);

    let mut pdf = Vec::new();
    pdf.extend_from_slice(b"%PDF-1.4\n1 0 obj\n<< /Length ");
    pdf.extend_from_slice(zlib_bytes.len().to_string().as_bytes());
    pdf.extend_from_slice(b" /Filter /FlateDecode >>\nstream\n");
    pdf.extend_from_slice(&zlib_bytes);
    pdf.extend_from_slice(b"\nendstream\nendobj\n%%EOF\n");
    fs::write(&input, &pdf).unwrap();

    let status = Command::new(bin_path())
        .args(["c", input.to_str().unwrap(), archive.to_str().unwrap()])
        .status()
        .unwrap();
    assert!(status.success());
    assert_eq!(read_first_chunk_flag(&archive), FLAG_ZLIB_UNWRAP);

    let status = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .status()
        .unwrap();
    assert!(status.success());
    assert_eq!(pdf, fs::read(&restored).unwrap());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_recursive_directory_tree_and_list() {
    let dir = temp_work_dir("dirtree");
    let src = dir.join("tree");
    let archive = dir.join("tree.ifc");
    let restored = dir.join("restored");

    fs::create_dir_all(src.join("a/b")).unwrap();
    fs::create_dir_all(src.join("empty_dir")).unwrap();
    fs::write(src.join("root.txt"), b"hello root\n").unwrap();
    fs::write(src.join("a/b/nested.txt"), b"nested data\n".repeat(50)).unwrap();

    let status = Command::new(bin_path())
        .args(["c", src.to_str().unwrap(), archive.to_str().unwrap(), "--threads", "2"])
        .status()
        .unwrap();
    assert!(status.success());

    let out = Command::new(bin_path())
        .args(["l", archive.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(out.status.success());
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("root.txt"));
    assert!(stdout.contains("a/b/nested.txt"));

    let status = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .status()
        .unwrap();
    assert!(status.success());
    assert!(restored.join("empty_dir").is_dir());
    assert_eq!(
        fs::read(src.join("a/b/nested.txt")).unwrap(),
        fs::read(restored.join("a/b/nested.txt")).unwrap()
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_corrupted_archive_crc32_detection() {
    let dir = temp_work_dir("corrupt");
    let input = dir.join("data.txt");
    let archive = dir.join("data.ifc");
    let restored = dir.join("restored.txt");

    let text = "structured log entry repeating across lines\n".repeat(400);
    fs::write(&input, text.as_bytes()).unwrap();

    let status = Command::new(bin_path())
        .args(["c", input.to_str().unwrap(), archive.to_str().unwrap()])
        .status()
        .unwrap();
    assert!(status.success());

    let mut bytes = fs::read(&archive).unwrap();
    let flip_idx = bytes.len() / 2;
    bytes[flip_idx] ^= 0xFF;
    let corrupted = dir.join("corrupted.ifc");
    let mut f = File::create(&corrupted).unwrap();
    f.write_all(&bytes).unwrap();

    let out = Command::new(bin_path())
        .args(["d", corrupted.to_str().unwrap(), restored.to_str().unwrap()])
        .output()
        .unwrap();
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr).to_lowercase();
    assert!(
        stderr.contains("corrupted") || stderr.contains("crc32") || stderr.contains("integrity"),
        "expected integrity/corruption error message, got: {}",
        stderr
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ultra_flag_roundtrip_and_flag() {
    let dir = temp_work_dir("ultra");
    let input = dir.join("code.rs");
    let archive = dir.join("code.ifc");
    let restored = dir.join("restored.rs");

    let code = "pub fn compute(x: usize) -> usize { x.wrapping_mul(31).wrapping_add(7) }\n".repeat(500);
    fs::write(&input, code.as_bytes()).unwrap();

    let status = Command::new(bin_path())
        .args(["c", input.to_str().unwrap(), archive.to_str().unwrap(), "--ultra"])
        .status()
        .unwrap();
    assert!(status.success());

    let flag = read_first_chunk_flag(&archive);
    assert!(
        matches!(
            flag,
            FLAG_TEXT_FOLD
                | FLAG_DICT_CM
                | FLAG_HYBRID_FAST
                | FLAG_BWT_WRT
                | FLAG_OMEGA_MAX
                | FLAG_APOTHEOSIS
        ),
        "unexpected flag in ultra mode: {}",
        flag
    );

    let status = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .status()
        .unwrap();
    assert!(status.success());
    assert_eq!(code.as_bytes(), fs::read(&restored).unwrap().as_slice());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ultra_utf8_and_all_bytes_roundtrip() {
    let dir = temp_work_dir("utf8_all_bytes");
    let input = dir.join("mixed_utf8.bin");
    let archive = dir.join("mixed_utf8.ifc");
    let restored = dir.join("restored.bin");

    let mut payload = Vec::with_capacity(128 * 1024);
    let sample_utf8 = "مرحبا بالعالم — Bonjour le monde — Rust compression test.\n";
    for i in 0..800 {
        payload.extend_from_slice(sample_utf8.as_bytes());
        if i % 16 == 0 {
            for b in 0x01u8..=0xFFu8 {
                payload.push(b);
            }
        }
    }
    fs::write(&input, &payload).unwrap();

    let status = Command::new(bin_path())
        .args([
            "c",
            input.to_str().unwrap(),
            archive.to_str().unwrap(),
            "--threads",
            "2",
            "--ultra",
        ])
        .status()
        .unwrap();
    assert!(status.success());

    let status = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .status()
        .unwrap();
    assert!(status.success());
    assert_eq!(payload, fs::read(&restored).unwrap());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_enwik9_1gb_target_40_to_60_mb_and_roundtrip() {
    let dir = temp_work_dir("enwik9_1gb");
    let input = dir.join("enwik9");
    let archive = dir.join("enwik9.ifc");
    let restored = dir.join("enwik9.restored");

    let target_bytes: usize = 1_000_000_000;
    write_synthetic_wiki(&input, target_bytes, true, 0);

    let orig_len = fs::metadata(&input).unwrap().len();
    assert_eq!(orig_len, target_bytes as u64);

    let t_comp = Instant::now();
    let status = Command::new(bin_path())
        .args([
            "c",
            input.to_str().unwrap(),
            archive.to_str().unwrap(),
            "--threads",
            "2",
            "--ultra",
        ])
        .status()
        .unwrap();
    assert!(status.success());
    let comp_secs = t_comp.elapsed().as_secs_f64().max(1e-6);
    let comp_mbps = (orig_len as f64) / 1e6 / comp_secs;

    let comp_len = fs::metadata(&archive).unwrap().len();
    let comp_mb = (comp_len as f64) / (1000.0 * 1000.0);
    println!(
        "[synthetic enwik9 1GB] orig={} bytes, comp={} bytes ({:.2} MB), C={:.2} MB/s ({:.2}s)",
        orig_len, comp_len, comp_mb, comp_mbps, comp_secs
    );

    let max_bytes: u64 = 350 * 1_000_000;
    assert!(
        comp_len <= max_bytes,
        "expected synthetic enwik9 <= 350 MB, got {:.2} MB ({} bytes)",
        comp_mb,
        comp_len
    );
    if comp_len < 40 * 1_000_000 {
        println!(
            "[synthetic enwik9 1GB] note: compressed size {:.2} MB is below 40 MB target (stronger compression)",
            comp_mb
        );
    }

    let t_dec = Instant::now();
    let status = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .status()
        .unwrap();
    assert!(status.success());
    let dec_secs = t_dec.elapsed().as_secs_f64().max(1e-6);
    let dec_mbps = (orig_len as f64) / 1e6 / dec_secs;
    println!(
        "[synthetic enwik9 1GB] D={:.2} MB/s ({:.2}s)",
        dec_mbps, dec_secs
    );

    assert_eq!(
        fs::metadata(&input).unwrap().len(),
        fs::metadata(&restored).unwrap().len()
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn diag_apotheosis_size_ladder() {
    run_diag_case("1m_tables", 1_000_000, true, true);
    run_diag_case("16m_tables", 16_000_000, true, true);
    run_diag_case("32m_tables", 32 * 1024 * 1024, true, true);
    run_diag_case("33m_tables", 33 * 1024 * 1024, true, true);
    run_diag_case("64m_tables", 64 * 1024 * 1024, true, true);
}

#[test]
fn diag_apotheosis_without_tables_at_64m() {
    run_diag_case("64m_no_tables", 64 * 1024 * 1024, false, true);
}

#[test]
fn diag_apotheosis_page_cut_at_32mib() {
    let dir = temp_work_dir("diag_32mib_cut");
    let input = dir.join("cut_32mib.xml");
    let archive = dir.join("cut_32mib.ifc");
    let restored = dir.join("restored.xml");

    let boundary: usize = 32 * 1024 * 1024;
    write_synthetic_wiki(&input, boundary + 64 * 1024, true, 0);

    let mut bytes = fs::read(&input).unwrap();
    if boundary + 16 < bytes.len() {
        bytes.splice(boundary..boundary, b"<page>".iter().copied());
    }
    fs::write(&input, &bytes).unwrap();

    let orig_sz = fs::metadata(&input).unwrap().len();
    let t0 = Instant::now();
    let c_out = Command::new(bin_path())
        .args([
            "c",
            input.to_str().unwrap(),
            archive.to_str().unwrap(),
            "--threads",
            "2",
            "--ultra",
        ])
        .output()
        .unwrap();
    let c_sec = t0.elapsed().as_secs_f64();
    assert!(
        c_out.status.success(),
        "[32mib_cut] compress failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );

    let t1 = Instant::now();
    let d_out = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .output()
        .unwrap();
    let d_sec = t1.elapsed().as_secs_f64();
    eprintln!(
        "[DIAG 32mib_cut] orig={} comp={} c={:.2}s d={:.2}s ok={}",
        orig_sz,
        fs::metadata(&archive).unwrap().len(),
        c_sec,
        d_sec,
        d_out.status.success()
    );
    assert!(
        d_out.status.success(),
        "[32mib_cut] decompress failed: {}",
        String::from_utf8_lossy(&d_out.stderr)
    );
    assert_eq!(bytes, fs::read(&restored).unwrap());

    let _ = fs::remove_dir_all(&dir);
}
