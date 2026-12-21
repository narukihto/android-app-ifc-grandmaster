use std::env;
use std::fs::{self, File};
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

static TEST_COUNTER: AtomicU64 = AtomicU64::new(0);

const FLAG_STORE: u8 = 0;
const FLAG_TEXT_FOLD: u8 = 1;
const FLAG_DELTA: u8 = 2;
const FLAG_ZLIB_UNWRAP: u8 = 3;
const FLAG_DICT_CM: u8 = 5;
const FLAG_HYBRID_FAST: u8 = 6;

fn bin_path() -> &'static str {
    env!("CARGO_BIN_EXE_ifc")
}

fn unique_temp_dir(label: &str) -> PathBuf {
    let id = TEST_COUNTER.fetch_add(1, Ordering::Relaxed);
    let pid = std::process::id();
    let dir = env::temp_dir().join(format!("ifc_test_{}_{}_{}", label, pid, id));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp test dir");
    dir
}

fn run_ifc(args: &[&str]) -> std::process::Output {
    Command::new(bin_path())
        .args(args)
        .output()
        .expect("failed to execute ifc binary")
}

/// Deterministic xorshift64* PRNG for reproducible tests (zero dependencies).
struct Rng(u64);

impl Rng {
    fn next_u8(&mut self) -> u8 {
        let mut x = self.0;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        self.0 = x;
        ((x.wrapping_mul(0x2545_F491_4F6C_DD1D)) >> 56) as u8
    }

    fn fill(&mut self, buf: &mut [u8]) {
        for b in buf.iter_mut() {
            *b = self.next_u8();
        }
    }
}

fn read_first_chunk_flag(archive_path: &Path) -> u8 {
    let bytes = fs::read(archive_path).expect("read archive");
    assert!(bytes.len() > 14, "archive too short");
    assert_eq!(&bytes[0..4], b"IFC9", "invalid magic header");
    // Global header is 4 (magic) + 1 (mode) + 8 (orig total) = 13 bytes
    bytes[13]
}

#[test]
fn test_repetitive_structured_text_xml_json() {
    let dir = unique_temp_dir("text");
    let src = dir.join("structured.xml");
    let arc = dir.join("structured.ifc");
    let dst = dir.join("restored.xml");

    let mut content = String::new();
    for i in 0..400 {
        content.push_str(&format!(
            "<record id=\"{}\">\n  <class=\"item\">\"name\": \"alpha-{}\", \"active\": true, \"url\": \"https://example.com/{}\"</class>\n</div>\n",
            i,
            i % 10,
            i % 5
        ));
    }
    fs::write(&src, content.as_bytes()).expect("write structured xml");

    let c_out = run_ifc(&["c", src.to_str().unwrap(), arc.to_str().unwrap()]);
    assert!(
        c_out.status.success(),
        "compress failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );

    let orig_len = fs::metadata(&src).unwrap().len();
    let comp_len = fs::metadata(&arc).unwrap().len();
    assert!(
        comp_len * 4 < orig_len,
        "expected strong compression on repetitive text: {} -> {} bytes",
        orig_len,
        comp_len
    );
    let flag = read_first_chunk_flag(&arc);
    assert!(
        matches!(flag, FLAG_HYBRID_FAST | FLAG_TEXT_FOLD | FLAG_DICT_CM),
        "expected HYBRID_FAST (6), TextFold (1), or DynDict (5), got {}",
        flag
    );

    let d_out = run_ifc(&["d", arc.to_str().unwrap(), dst.to_str().unwrap()]);
    assert!(
        d_out.status.success(),
        "decompress failed: {}",
        String::from_utf8_lossy(&d_out.stderr)
    );

    let restored = fs::read(&dst).expect("read restored");
    assert_eq!(restored, content.as_bytes(), "bit-exact recovery mismatch");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_binary_numeric_pattern_delta() {
    let dir = unique_temp_dir("delta");
    let src = dir.join("waveform.bin");
    let arc = dir.join("waveform.ifc");
    let dst = dir.join("restored.bin");

    // Smoothly varying non-text binary ramp / sawtooth sequence (triggers Delta or HybridFast)
    let mut data = Vec::with_capacity(65_536);
    for i in 0..65_536usize {
        let val = ((i / 2) + ((i & 7) / 4)) as u8;
        data.push(val);
    }
    fs::write(&src, &data).expect("write binary pattern");

    let c_out = run_ifc(&["c", src.to_str().unwrap(), arc.to_str().unwrap()]);
    assert!(
        c_out.status.success(),
        "compress failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );

    let flag = read_first_chunk_flag(&arc);
    assert!(
        matches!(flag, FLAG_HYBRID_FAST | FLAG_DELTA),
        "expected HYBRID_FAST (6) or Delta flag (2), got {}",
        flag
    );
    assert!(
        fs::metadata(&arc).unwrap().len() < data.len() as u64,
        "expected binary delta/hybrid compression smaller than original"
    );

    let d_out = run_ifc(&["d", arc.to_str().unwrap(), dst.to_str().unwrap()]);
    assert!(
        d_out.status.success(),
        "decompress failed: {}",
        String::from_utf8_lossy(&d_out.stderr)
    );

    assert_eq!(fs::read(&dst).unwrap(), data, "bit-exact recovery mismatch");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_incompressible_random_store_bypass() {
    let dir = unique_temp_dir("store");
    let src = dir.join("random.bin");
    let arc = dir.join("random.ifc");
    let dst = dir.join("restored.bin");

    let mut data = vec![0u8; 64 * 1024];
    let mut rng = Rng(0xDEAD_BEEF_CAFE_BABE);
    rng.fill(&mut data);
    fs::write(&src, &data).expect("write random data");

    let c_out = run_ifc(&["c", src.to_str().unwrap(), arc.to_str().unwrap()]);
    assert!(
        c_out.status.success(),
        "compress failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );

    assert_eq!(
        read_first_chunk_flag(&arc),
        FLAG_STORE,
        "expected STORE bypass flag (0)"
    );
    let comp_len = fs::metadata(&arc).unwrap().len();
    // Header (13) + chunk hdr (13) + payload (65536) + EOS (1) = 65563 bytes
    assert!(
        comp_len <= (data.len() as u64) + 64,
        "expected zero bloat on incompressible data: {} bytes",
        comp_len
    );

    let d_out = run_ifc(&["d", arc.to_str().unwrap(), dst.to_str().unwrap()]);
    assert!(
        d_out.status.success(),
        "decompress failed: {}",
        String::from_utf8_lossy(&d_out.stderr)
    );

    assert_eq!(fs::read(&dst).unwrap(), data, "bit-exact recovery mismatch");

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_recursive_directory_tree_and_list() {
    let dir = unique_temp_dir("dirtree");
    let src_root = dir.join("phone_backup");
    let arc = dir.join("backup.ifc");
    let restore_root = dir.join("restored_backup");

    // Build nested folder hierarchy with empty dir, text file, binary file, and simulated media
    fs::create_dir_all(src_root.join("DCIM/Camera")).unwrap();
    fs::create_dir_all(src_root.join("Documents/Work/Nested")).unwrap();
    fs::create_dir_all(src_root.join("EmptyFolder/SubEmpty")).unwrap();

    let text_bytes = b"{\n  \"device\": \"android-arm64\",\n  \"backup\": true,\n  \"url\": \"https://example.com\"\n}\n".repeat(40);
    let mut media_bytes = vec![0u8; 32 * 1024];
    let mut rng = Rng(0x1234_5678_9ABC_DEF0);
    rng.fill(&mut media_bytes);
    let empty_file: &[u8] = &[];
    let bin_bytes: Vec<u8> = (0..10_000usize).map(|i| (i / 3) as u8).collect();

    fs::write(src_root.join("DCIM/Camera/photo.jpg"), &media_bytes).unwrap();
    fs::write(src_root.join("Documents/Work/Nested/config.json"), &text_bytes).unwrap();
    fs::write(src_root.join("Documents/empty.txt"), empty_file).unwrap();
    fs::write(src_root.join("sensor.bin"), &bin_bytes).unwrap();

    let c_out = run_ifc(&[
        "c",
        src_root.to_str().unwrap(),
        arc.to_str().unwrap(),
        "--threads",
        "2",
    ]);
    assert!(
        c_out.status.success(),
        "dir compress failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );

    // Verify list command inspects without extracting
    let l_out = run_ifc(&["l", arc.to_str().unwrap()]);
    assert!(
        l_out.status.success(),
        "list failed: {}",
        String::from_utf8_lossy(&l_out.stderr)
    );
    let listing = String::from_utf8_lossy(&l_out.stdout);
    assert!(listing.contains("DCIM/Camera/photo.jpg"));
    assert!(listing.contains("Documents/Work/Nested/config.json"));
    assert!(listing.contains("EmptyFolder/SubEmpty/"));

    // Extract full tree
    let d_out = run_ifc(&["d", arc.to_str().unwrap(), restore_root.to_str().unwrap()]);
    assert!(
        d_out.status.success(),
        "dir decompress failed: {}",
        String::from_utf8_lossy(&d_out.stderr)
    );

    // Assert every file & empty directory matches 100%
    assert!(restore_root.join("EmptyFolder/SubEmpty").is_dir());
    assert_eq!(
        fs::read(restore_root.join("DCIM/Camera/photo.jpg")).unwrap(),
        media_bytes
    );
    assert_eq!(
        fs::read(restore_root.join("Documents/Work/Nested/config.json")).unwrap(),
        text_bytes
    );
    assert_eq!(
        fs::read(restore_root.join("Documents/empty.txt")).unwrap(),
        empty_file
    );
    assert_eq!(
        fs::read(restore_root.join("sensor.bin")).unwrap(),
        bin_bytes
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_corrupted_archive_crc32_detection() {
    let dir = unique_temp_dir("corrupt");
    let src = dir.join("payload.txt");
    let arc = dir.join("payload.ifc");
    let dst = dir.join("out.txt");

    let mut f = File::create(&src).unwrap();
    for _ in 0..200 {
        f.write_all(b"\"status\": \"ok\", \"service\": \"ifc-grandmaster\"\n")
            .unwrap();
    }
    drop(f);

    let c_out = run_ifc(&["c", src.to_str().unwrap(), arc.to_str().unwrap()]);
    assert!(
        c_out.status.success(),
        "compress failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );

    // Flip 1 bit inside the compressed chunk payload
    let mut arc_bytes = fs::read(&arc).unwrap();
    let flip_idx = arc_bytes.len() - 4;
    arc_bytes[flip_idx] ^= 0x01;
    fs::write(&arc, &arc_bytes).unwrap();

    let d_out = run_ifc(&["d", arc.to_str().unwrap(), dst.to_str().unwrap()]);
    assert!(
        !d_out.status.success(),
        "expected corrupted archive to fail decompression"
    );
    let stderr = String::from_utf8_lossy(&d_out.stderr);
    assert!(
        stderr.contains("CRC32")
            || stderr.contains("mismatch")
            || stderr.contains("corrupted")
            || stderr.contains("Truncated")
            || stderr.contains("Invalid")
            || stderr.contains("underflow")
            || stderr.contains("overflow"),
        "expected integrity/corruption error message, got: {}",
        stderr
    );

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_pdf_flatedecode_zlib_unwrap_exact() {
    let dir = unique_temp_dir("pdf_zlib");
    let src = dir.join("sample.pdf");
    let arc = dir.join("sample.ifc");
    let dst = dir.join("restored.pdf");

    let zstream: &[u8] = &[
        0x78, 0x9C, 0xED, 0xCC, 0x31, 0x0E, 0xC2, 0x30, 0x10, 0x45, 0xC1, 0x9E, 0x53, 0xFC, 0x12,
        0x2A, 0x48, 0x1A, 0xFA, 0x10, 0x8C, 0xD2, 0x51, 0xF8, 0x02, 0x16, 0x5E, 0x24, 0x90, 0x43,
        0x24, 0xEF, 0xDE, 0x5F, 0x70, 0x0C, 0x8A, 0x27, 0x4D, 0x3D, 0x53, 0xD6, 0x31, 0x0D, 0x1A,
        0x46, 0xE5, 0xA7, 0xCE, 0xE3, 0xCF, 0x49, 0xB9, 0x6A, 0xBF, 0xA4, 0x8B, 0x6E, 0xBD, 0x7C,
        0xEA, 0x5A, 0x3C, 0xAC, 0xAB, 0x6D, 0xEE, 0xCD, 0xDC, 0x75, 0x9F, 0x93, 0x52, 0x2B, 0x61,
        0xB3, 0x3D, 0xB6, 0x6A, 0x0A, 0xF3, 0x90, 0x47, 0xB7, 0xB2, 0xEA, 0x15, 0xB6, 0xEA, 0xA0,
        0xFC, 0xD6, 0x35, 0xEF, 0x26, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66,
        0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0x66, 0xE6, 0xBF, 0x9C, 0xBF, 0xCC, 0x74,
        0x7C, 0xAB,
    ];
    let mut pdf_bytes = Vec::new();
    pdf_bytes.extend_from_slice(b"%PDF-1.4\n1 0 obj << /Filter /FlateDecode /Length ");
    pdf_bytes.extend_from_slice(zstream.len().to_string().as_bytes());
    pdf_bytes.extend_from_slice(b" >>\nstream\n");
    pdf_bytes.extend_from_slice(zstream);
    pdf_bytes.extend_from_slice(b"\nendstream\nendobj\n%%EOF\n");
    fs::write(&src, &pdf_bytes).expect("write synthetic pdf");

    let c_out = run_ifc(&["c", src.to_str().unwrap(), arc.to_str().unwrap()]);
    assert!(
        c_out.status.success(),
        "pdf compress failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );

    let d_out = run_ifc(&["d", arc.to_str().unwrap(), dst.to_str().unwrap()]);
    assert!(
        d_out.status.success(),
        "pdf decompress failed: {}",
        String::from_utf8_lossy(&d_out.stderr)
    );

    assert_eq!(
        fs::read(&dst).unwrap(),
        pdf_bytes,
        "PDF bit-exact recovery mismatch"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn test_ultra_flag_roundtrip_and_flag() {
    let dir = unique_temp_dir("ultra");
    let src = dir.join("log.txt");
    let arc = dir.join("log.ifc");
    let dst = dir.join("restored.txt");

    let content = "{\"event\": \"heartbeat\", \"url\": \"https://example.com\", \"ok\": true}\n"
        .repeat(500);
    fs::write(&src, content.as_bytes()).unwrap();

    let c_out = run_ifc(&[
        "c",
        src.to_str().unwrap(),
        arc.to_str().unwrap(),
        "--ultra",
    ]);
    assert!(
        c_out.status.success(),
        "ultra compress failed: {}",
        String::from_utf8_lossy(&c_out.stderr)
    );

    let flag = read_first_chunk_flag(&arc);
    assert!(
        matches!(flag, FLAG_HYBRID_FAST | FLAG_ZLIB_UNWRAP | FLAG_STORE),
        "unexpected flag in ultra mode: {}",
        flag
    );

    let d_out = run_ifc(&["d", arc.to_str().unwrap(), dst.to_str().unwrap()]);
    assert!(
        d_out.status.success(),
        "ultra decompress failed: {}",
        String::from_utf8_lossy(&d_out.stderr)
    );
    assert_eq!(fs::read(&dst).unwrap(), content.as_bytes());

    let _ = fs::remove_dir_all(&dir);
}
