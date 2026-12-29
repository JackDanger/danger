//! `record NAME packs TYPE { .. }`: one layout for the protocol, its model and the code outside Danger.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/records").join(name)
}

fn run(args: &[&str]) -> (i32, String) {
    let Output { status, stdout, stderr } = start::prover().args(args).output().expect("danger runs");
    (status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&stdout), String::from_utf8_lossy(&stderr)))
}

fn states(text: &str) -> Option<u64> {
    text.lines().find_map(|l| l.strip_prefix("RESULT: PASS, ")?.split(' ').next()?.parse().ok())
}

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("records").join(name);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn a_record_lowers_to_the_same_words_as_the_layout_written_by_hand() {
    let hand = fixture("slot_hand.dg");
    let record = fixture("slot_record.dg");
    let (a, by_hand) = run(&["check", hand.to_str().unwrap(), "--spec", "Wire"]);
    let (b, by_record) = run(&["check", record.to_str().unwrap(), "--spec", "Wire"]);
    assert_eq!((a, b), (0, 0), "{by_hand}\n{by_record}");
    assert_eq!(states(&by_hand), states(&by_record), "{by_hand}\n{by_record}");
    assert!(states(&by_record).is_some(), "{by_record}");
    // The copy that reads a field from other bits is what the record rules out.
    let (code, text) = run(&["check", hand.to_str().unwrap(), "--spec", "Wire", "--variant", "env_aux_at_16"]);
    assert_eq!(code, 1, "{text}");
}

#[test]
fn a_value_too_wide_for_its_field_breaks_panic_in_the_checker_and_the_prover() {
    let file = fixture("too_wide.dg");
    let path = file.to_str().unwrap();
    let (code, text) = run(&["check", path, "--spec", "Count", "--json"]);
    assert_eq!(code, 0, "{text}");
    let (code, text) = run(&["check", path, "--spec", "Count", "--variant", "wraps", "--json"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("`Small.n` does not fit in its 4 bits"), "{text}");
    assert!(text.contains(r#""id":"panic","kind":"panic""#) && text.contains(r#""reason":"bump: `Small.n` does not fit in its 4 bits""#), "{text}");
    // A broken program must not pass the prover either.
    let dir = scratch("prove");
    let copy = dir.join("too_wide.dg");
    std::fs::copy(&file, &copy).unwrap();
    let (code, text) = run(&["prove", copy.to_str().unwrap(), "--variant", "wraps", "--brief"]);
    assert_ne!(code, 0, "{text}");
    assert!(text.contains("panic"), "{text}");
    let (code, text) = run(&["prove", copy.to_str().unwrap(), "--brief"]);
    assert_eq!(code, 0, "{text}");
}

#[test]
fn a_layout_that_cannot_hold_is_refused() {
    let dir = scratch("refused");
    let bad = dir.join("bad.dg");
    std::fs::write(&bad, "record A packs u32 { a: u20, b: u16 }\nspec S { var w: u32 = 0; action t() { w = a_pack(1, 1); } invariant i: w != 7; }\n").unwrap();
    let (code, text) = run(&["check", bad.to_str().unwrap(), "--spec", "S"]);
    assert_eq!(code, 4, "{text}");
    assert!(text.contains("`A.b` takes bits 20..36 of a u32, which has 32"), "{text}");
}

/// The emitted Rust and C++ pack, read and update the same bits as the program's own functions.
#[test]
fn the_emitted_rust_and_cpp_agree_with_each_other_bit_for_bit() {
    let dir = scratch("emit");
    let source = dir.join("layout.dg");
    std::fs::write(
        &source,
        "record Slot packs u64 { op: u8, role: u8, guard: u8, kind: u8, aux: u24 }\nrecord Flags packs u16 { lost: bool, sync: bool, phase: u4 at 8, _: u2, last: bool }\nfn main() {}\n",
    )
    .unwrap();
    let (rs, cpp) = (dir.join("layout.rs"), dir.join("layout.h"));
    for (lang, out) in [("rust", &rs), ("cpp", &cpp)] {
        let (code, text) = run(&["emit", source.to_str().unwrap(), "--records", lang, "--output", out.to_str().unwrap()]);
        assert_eq!(code, 0, "{text}");
    }
    let header = std::fs::read_to_string(&cpp).unwrap();
    assert!(header.contains("namespace layout_records {") && header.contains("FLAGS_PHASE_SHIFT = 8;"), "{header}");
    // Rust: the same words for the same values, through the program's functions and the struct.
    let rust_main = dir.join("main.rs");
    std::fs::write(
        &rust_main,
        format!(
            "include!({:?});\nfn main() {{\n  let w = slot_pack(3, 4, 5, 6, 0xabcdef);\n  let f = flags_pack(true, false, 9, true);\n  println!(\"{{w}} {{}} {{}} {{f}} {{}} {{}}\", slot_set_role(w, 255), slot_unpack(w).aux, flags_phase(f), flags_set_sync(f, true));\n  println!(\"{{}}\", std::panic::catch_unwind(|| slot_set_op(0, 256)).is_err());\n}}\n",
            rs.to_str().unwrap()
        ),
    )
    .unwrap();
    let rust_bin = dir.join("rust_main");
    let built = Command::new("rustc").args(["--edition", "2021", "-o"]).arg(&rust_bin).arg(&rust_main).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let rust_out = String::from_utf8_lossy(&Command::new(&rust_bin).output().unwrap().stdout).into_owned();
    let w = 3u64 | 4 << 8 | 5 << 16 | 6 << 24 | 0xabcdef << 32;
    let f = 1u16 | 9 << 8 | 1 << 14;
    assert_eq!(rust_out.lines().next().unwrap(), format!("{w} {} {} {f} 9 {}", (w & !0xff00) | 255 << 8, 0xabcdef, f | 2), "{rust_out}");
    assert_eq!(rust_out.lines().nth(1), Some("true"), "{rust_out}");
    let Ok(cxx) = Command::new("c++").arg("--version").output() else {
        eprintln!("no c++ compiler: the header is not compiled");
        return;
    };
    assert!(cxx.status.success());
    let cpp_main = dir.join("main.cpp");
    std::fs::write(
        &cpp_main,
        format!(
            "#include {:?}\n#include <cstdio>\nusing namespace layout_records;\nint main() {{\n  uint64_t w = slot_pack(3, 4, 5, 6, 0xabcdef);\n  uint16_t f = flags_pack(true, false, 9, true);\n  std::printf(\"%llu %llu %llu %u %u %u\\n\", (unsigned long long)w, (unsigned long long)slot_set_role(w, 255), (unsigned long long)slot_unpack(w).aux, (unsigned)f, (unsigned)flags_phase(f), (unsigned)flags_set_sync(f, true));\n  bool threw = false;\n  try {{ (void)slot_set_op(0, 256); }} catch (const std::out_of_range &) {{ threw = true; }}\n  std::printf(\"%s\\n\", threw ? \"true\" : \"false\");\n}}\n",
            cpp.to_str().unwrap()
        ),
    )
    .unwrap();
    let cpp_bin = dir.join("cpp_main");
    let built = Command::new("c++").args(["-std=c++17", "-Wall", "-Werror", "-o"]).arg(&cpp_bin).arg(&cpp_main).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let cpp_out = String::from_utf8_lossy(&Command::new(&cpp_bin).output().unwrap().stdout).into_owned();
    assert_eq!(cpp_out, rust_out);
}

#[test]
fn a_field_of_codes_holds_only_its_codes() {
    let file = fixture("codes.dg");
    let path = file.to_str().unwrap();
    let (code, text) = run(&["check", path, "--spec", "Keeper"]);
    assert_eq!(code, 0, "{text}");
    // 5 fits the three bits, and is no status: the record says so where a loose constant would not.
    let (code, text) = run(&["check", path, "--spec", "Keeper", "--variant", "not_a_code", "--json"]);
    assert_eq!(code, 1, "{text}");
    assert!(text.contains("`Reply.status` is no `Rs` code"), "{text}");
    let dir = scratch("codes");
    for (name, source, says) in [
        ("same.dg", "codes Bad: u64 { PAGE_WORD = 10, READ_ERROR = 12, LIST = 10 }\nfn main() {}\n", "`Bad.LIST` and `Bad.PAGE_WORD` are both 10"),
        ("narrow.dg", "codes Rs: u64 { OK = 0, ERR = 6 }\nrecord R packs u64 { s: u2 of Rs }\nfn main() {}\n", "`Rs.ERR` = 6 does not fit in 2 bits"),
        ("unknown.dg", "record R packs u64 { s: u2 of Rs }\nfn main() {}\n", "no `codes Rs` is declared before the record"),
    ] {
        let bad = dir.join(name);
        std::fs::write(&bad, source).unwrap();
        let (code, text) = run(&["emit", bad.to_str().unwrap(), "--records", "rust"]);
        assert_eq!(code, 4, "{name}: {text}");
        assert!(text.contains(says), "{name}: {text}");
    }
    // The emitted files name each code, and refuse a value that is none.
    let source = dir.join("ok.dg");
    std::fs::write(&source, "codes Rs: u64 { OK = 0, NONODE = 1, ERR = 6 }\nrecord Reply packs u64 { status: u3 of Rs, ver: u16 }\nfn main() {}\n").unwrap();
    let rs = dir.join("ok.rs");
    let (code, text) = run(&["emit", source.to_str().unwrap(), "--records", "rust", "-o", rs.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    let main = dir.join("codes_main.rs");
    std::fs::write(
        &main,
        format!(
            "include!({:?});\nfn main() {{ let w = reply_pack(RS_ERR, 3); println!(\"{{}} {{}} {{}} {{}}\", rs_name(reply_status(w)), rs_known(5), std::panic::catch_unwind(|| reply_pack(5, 0)).is_err(), reply_ver(w)); }}\n",
            rs.to_str().unwrap()
        ),
    )
    .unwrap();
    let bin = dir.join("codes_main");
    let built = Command::new("rustc").args(["--edition", "2021", "-o"]).arg(&bin).arg(&main).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let out = String::from_utf8_lossy(&Command::new(&bin).output().unwrap().stdout).into_owned();
    assert_eq!(out.trim(), "ERR false true 3");
    let Ok(cxx) = Command::new("c++").arg("--version").output() else { return };
    assert!(cxx.status.success());
    let h = dir.join("ok.h");
    let (code, text) = run(&["emit", source.to_str().unwrap(), "--records", "cpp", "-o", h.to_str().unwrap()]);
    assert_eq!(code, 0, "{text}");
    let cpp = dir.join("codes_main.cpp");
    std::fs::write(
        &cpp,
        format!(
            "#include {:?}\n#include <cstdio>\nusing namespace ok_records;\nstatic_assert(rs_known(RS_NONODE) && !rs_known(5), \"codes\");\nint main() {{\n  uint64_t w = reply_pack(RS_ERR, 3);\n  bool threw = false;\n  try {{ (void)reply_pack(5, 0); }} catch (const std::out_of_range &) {{ threw = true; }}\n  std::printf(\"%s %s %s %u\\n\", rs_name(reply_status(w)), rs_known(5) ? \"true\" : \"false\", threw ? \"true\" : \"false\", (unsigned)reply_ver(w));\n}}\n",
            h.to_str().unwrap()
        ),
    )
    .unwrap();
    let cbin = dir.join("codes_cpp");
    let built = Command::new("c++").args(["-std=c++17", "-Wall", "-Werror", "-o"]).arg(&cbin).arg(&cpp).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let cout = String::from_utf8_lossy(&Command::new(&cbin).output().unwrap().stdout).into_owned();
    assert_eq!(cout.trim(), "ERR false true 3");
}
