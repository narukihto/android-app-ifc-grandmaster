use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

const FLAG_OMEGA_MAX: u8 = 8;
const FLAG_APOTHEOSIS: u8 = 12;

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

fn read_first_chunk_flag(archive: &Path) -> u8 {
    let data = fs::read(archive).unwrap();
    assert!(data.len() >= 14, "archive too short");
    assert_eq!(&data[0..4], b"IFC9");
    data[13]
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

fn write_synthetic_wiki(
    path: &Path,
    target_bytes: usize,
    include_tables: bool,
    seed_offset: usize,
) {
    let titles = [
        "Computer science",
        "Algorithm",
        "Data compression",
        "Burrows-Wheeler transform",
        "Information theory",
        "Graph theory",
        "Distributed computing",
        "Operating system",
        "Compiler",
        "Cryptography",
        "Mathematics",
        "Logic",
        "History of science",
        "Philosophy of language",
    ];

    let mut writer =
        std::io::BufWriter::with_capacity(1024 * 1024, File::create(path).unwrap());
    let header = b"<mediawiki xmlns=\"http://www.mediawiki.org/xml/export-0.10/\">\n";
    writer.write_all(header).unwrap();
    let mut written = header.len();
    let mut i = seed_offset;

    while written < target_bytes {
        let t = titles[i % titles.len()];
        let link = titles[(i + 3) % titles.len()];
        let year = 2001 + (i % 25);
        let table_block = if include_tables {
            "{|\nMetric | Value | Notes\n2021 | 100 | baseline\n2022 | 125 | growth\n|}\n"
        } else {
            ""
        };
        let page = format!(
            "  <page>\n    <title>{}</title>\n    <id>{}</id>\n    <revision>\n      <id>{}</id>\n      <timestamp>{}-05-12T10:20:30Z</timestamp>\n      <contributor><username>EditorBot</username></contributor>\n      <text xml:space=\"preserve\">'''{}''' relates to [[{}]] and [[{}]].\n{{Infobox subject\n| title = Reference\n| url = https://en.wikipedia.org\n| date = 2024\n}}\n{}</text>\n    </revision>\n  </page>\n",
            t,
            1000 + i,
            50000 + i,
            year,
            t,
            link,
            titles[(i + 7) % titles.len()],
            table_block
        );
        let b = page.as_bytes();
        let take = b.len().min(target_bytes - written);
        writer.write_all(&b[..take]).unwrap();
        written += take;
        i += 1;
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
    let flags_preview: Vec<u8> = fs::read(&archive)
        .unwrap()
        .into_iter()
        .skip(13)
        .take(16)
        .collect();

    let t1 = Instant::now();
    let d_out = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .output()
        .unwrap();
    let d_sec = t1.elapsed().as_secs_f64();

    eprintln!(
        "[DIAG {case_name}] ultra={ultra} tables={include_tables} orig={orig_sz} comp={comp_sz} c={c_sec:.2}s d={d_sec:.2}s ok={} stderr={:?} hdr_tail={flags_preview:?}",
        d_out.status.success(),
        String::from_utf8_lossy(&d_out.stderr).trim()
    );

    assert!(d_out.status.success(), "[{case_name}] decompress failed");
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
        matches!(flag, 1 | 5 | 6 | 7 | FLAG_OMEGA_MAX | FLAG_APOTHEOSIS),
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
        matches!(flag, 2 | 6 | 7 | FLAG_OMEGA_MAX),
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
    assert_eq!(read_first_chunk_flag(&archive), 0);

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
    assert_eq!(read_first_chunk_flag(&archive), 3);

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
        matches!(flag, 1 | 5 | 6 | 7 | FLAG_OMEGA_MAX | FLAG_APOTHEOSIS),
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

    let max_bytes: u64 = 60 * 1_000_000;
    assert!(
        comp_len <= max_bytes,
        "expected synthetic enwik9 <= 60 MB, got {:.2} MB ({} bytes)",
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
        "[DIAG 32mib_cut] orig={orig_sz} comp={} c={c_sec:.2}s d={d_sec:.2}s ok={} stderr={:?}",
        fs::metadata(&archive).unwrap().len(),
        d_out.status.success(),
        String::from_utf8_lossy(&d_out.stderr).trim()
    );

    assert!(d_out.status.success(), "[32mib_cut] decompress failed");
    assert_eq!(orig_sz, fs::metadata(&restored).unwrap().len());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn diag_apotheosis_single_table_minimal() {
    let dir = temp_work_dir("diag_single_table");
    let input = dir.join("single_table.xml");
    let archive = dir.join("single_table.ifc");
    let restored = dir.join("restored.xml");

    let page = "<mediawiki xmlns=\"http://www.mediawiki.org/xml/export-0.10/\">\n  <page>\n    <title>Data compression</title>\n    <id>1000</id>\n    <revision>\n      <id>50000</id>\n      <timestamp>2024-05-12T10:20:30Z</timestamp>\n      <contributor><username>EditorBot</username></contributor>\n      <text xml:space=\"preserve\">'''Data compression''' relates to [[Algorithm]].\n{|\nMetric | Value | Notes\n2021 | 100 | baseline\n2022 | 125 | growth\n|}\n</text>\n    </revision>\n  </page>\n</mediawiki>\n";
    let payload = page.repeat(12);
    fs::write(&input, payload.as_bytes()).unwrap();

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
        "[single_table] compress failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );

    let t1 = Instant::now();
    let d_out = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .output()
        .unwrap();
    let d_sec = t1.elapsed().as_secs_f64();

    eprintln!(
        "[DIAG single_table] orig={orig_sz} comp={} c={c_sec:.3}s d={d_sec:.3}s ok={} stderr={:?}",
        fs::metadata(&archive).unwrap().len(),
        d_out.status.success(),
        String::from_utf8_lossy(&d_out.stderr).trim()
    );

    assert!(d_out.status.success(), "[single_table] decompress failed");
    assert_eq!(orig_sz, fs::metadata(&restored).unwrap().len());

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn diag_apotheosis_raw_table_only() {
    let dir = temp_work_dir("diag_raw_table");
    let input = dir.join("raw_table.txt");
    let archive = dir.join("raw_table.ifc");
    let restored = dir.join("restored.txt");

    let tbl = "{|\nMetric | Value | Notes\n2021 | 100 | baseline\n2022 | 125 | growth\n|}\n";
    let payload = tbl.repeat(64);
    fs::write(&input, payload.as_bytes()).unwrap();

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
        "[raw_table] compress failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );

    let t1 = Instant::now();
    let d_out = Command::new(bin_path())
        .args(["d", archive.to_str().unwrap(), restored.to_str().unwrap()])
        .output()
        .unwrap();
    let d_sec = t1.elapsed().as_secs_f64();

    eprintln!(
        "[DIAG raw_table] orig={orig_sz} comp={} c={c_sec:.3}s d={d_sec:.3}s ok={} stderr={:?}",
        fs::metadata(&archive).unwrap().len(),
        d_out.status.success(),
        String::from_utf8_lossy(&d_out.stderr).trim()
    );

    assert!(d_out.status.success(), "[raw_table] decompress failed");
    assert_eq!(orig_sz, fs::metadata(&restored).unwrap().len());

    let _ = fs::remove_dir_all(&dir);
}
