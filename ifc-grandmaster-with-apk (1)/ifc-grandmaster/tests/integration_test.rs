use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;

const FLAG_OMEGA_MAX: u8 = 8;
const FLAG_APOTHEOSIS: u8 = 12;

fn bin_path() -> PathBuf {
    if let Ok(p) = std::env::var("CARGO_BIN_EXE_ifc") {
        return PathBuf::from(p);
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
