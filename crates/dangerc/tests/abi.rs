//! `danger emit --abi cpp|rust`: the codes, constants, shape, names and record layouts of a program,
//! in one stamped file for an executor outside Danger.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/abi").join(name)
}

fn run(args: &[&str]) -> (i32, String, String) {
    let Output { status, stdout, stderr } = start::danger().args(args).output().expect("danger runs");
    (status.code().unwrap_or(-1), String::from_utf8_lossy(&stdout).into_owned(), String::from_utf8_lossy(&stderr).into_owned())
}

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("abi").join(name);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn emit(lang: &str, extra: &[&str]) -> String {
    let file = fixture("steps.dg");
    let mut args = vec!["emit", file.to_str().unwrap(), "--abi", lang];
    args.extend_from_slice(extra);
    let (code, out, err) = run(&args);
    assert_eq!(code, 0, "{out}{err}");
    out
}

#[test]
fn the_cpp_header_compiles_and_holds_the_values_the_model_ran() {
    let header = emit("cpp", &[]);
    let stamp = header.lines().nth(1).unwrap();
    assert!(stamp.contains("binary sha256") && stamp.contains("semantic sha256"), "{header}");
    // The constant that is no integer is named, not left out without a word.
    assert!(header.contains("// NAMES: "), "{header}");
    let Ok(_) = Command::new("c++").arg("--version").output() else {
        eprintln!("no c++ compiler: the header is not compiled");
        return;
    };
    let dir = scratch("cpp");
    std::fs::write(dir.join("steps_abi.h"), &header).unwrap();
    let main = dir.join("main.cpp");
    std::fs::write(
        &main,
        r#"#include "steps_abi.h"
using namespace steps_abi;
static_assert(PROC_DROP == 4 && static_cast<std::uint64_t>(Proc::DROP) == PROC_DROP, "codes");
static_assert(proc_known(1) && !proc_known(2), "known");
static_assert(SLOT_WORDS == 3 && DET_KEEP == (UINT64_C(1) << 20) && ROUNDS == 2 && !TRACE, "constants");
static_assert(model::SLOTS == 2 && prod::SLOTS == 64, "shape");
static_assert(model::STATE_WORDS == 7 && prod::STATE_WORDS == 1 + 3 * 64, "derived from the shape");
static_assert(CONT_REPLICA_IDS == 2 && CONT_COUNT == table_containers.size() && table_containers[CONT_BLOCKS] == "blocks" && table_containers[2] == "replica ids", "names");
static_assert(procs.size() == 1 && procs[0] == "worker" && functions[0] == "insert_step", "names");
int main() {
    Reply r = reply_unpack(reply_pack(OUTCOME_DUP, 9));
    bool refused = false;
    try { (void) reply_pack(3, 0); } catch (const std::out_of_range &) { refused = true; }
    return (r.status == OUTCOME_DUP && r.ver == 9 && refused && std::string_view(proc_name(PROC_MERGE)) == "MERGE") ? 0 : 1;
}
"#,
    )
    .unwrap();
    let bin = dir.join("main");
    let built = Command::new("c++").args(["-std=c++17", "-Wall", "-Werror", "-o"]).arg(&bin).arg(&main).output().unwrap();
    assert!(built.status.success(), "{}\n{header}", String::from_utf8_lossy(&built.stderr));
    assert!(Command::new(&bin).status().unwrap().success());
}

#[test]
fn the_rust_file_compiles_and_a_prod_file_gives_the_shape_other_values() {
    let prod = scratch("prod").join("shape_prod.dg");
    std::fs::write(&prod, "const SLOT_WORDS: usize = 5;\n").unwrap();
    let text = emit("rust", &["--prod", prod.to_str().unwrap()]);
    let dir = scratch("rust");
    let main = dir.join("main.rs");
    std::fs::write(
        &main,
        format!(
            "#![allow(dead_code)]\nmod abi {{\n{text}\n}}\nfn main() {{\n    assert_eq!((abi::model::SLOT_WORDS, abi::prod::SLOT_WORDS), (3, 5));\n    assert_eq!((abi::model::STATE_WORDS, abi::prod::STATE_WORDS), (7, 1 + 5 * 64));\n    assert_eq!(abi::PROC_DROP, 4);\n    assert_eq!(abi::proc_name(1), \"MERGE\");\n    assert_eq!(abi::reply_unpack(abi::reply_pack(1, 9)).ver, 9);\n    assert_eq!(abi::PROCS, [\"worker\"]);\n    assert_eq!(abi::TABLE_CONTAINERS[abi::CONT_REPLICA_IDS as usize], \"replica ids\");\n    assert_eq!(abi::CONT_COUNT, 3);\n}}\n"
        ),
    )
    .unwrap();
    let bin = dir.join("main");
    let built = Command::new("rustc").args(["--edition", "2021", "-o"]).arg(&bin).arg(&main).output().unwrap();
    assert!(built.status.success(), "{}\n{text}", String::from_utf8_lossy(&built.stderr));
    assert!(Command::new(&bin).status().unwrap().success());
}

#[test]
fn prod_without_abi_is_refused() {
    let file = fixture("steps.dg");
    let (code, out, err) = run(&["emit", file.to_str().unwrap(), "--records", "cpp", "--prod", "x.dg"]);
    assert_eq!(code, 4, "{out}{err}");
    assert!(err.contains("--prod goes with"), "{err}");
    let (code, _, err) = run(&["emit", file.to_str().unwrap(), "--records", "cpp", "--abi", "cpp"]);
    assert_eq!(code, 4, "{err}");
}

#[test]
fn check_says_whether_a_file_is_still_what_a_fresh_emit_writes() {
    let file = fixture("steps.dg");
    let path = file.to_str().unwrap();
    let header = scratch("check").join("steps_abi.h");
    std::fs::write(&header, emit("cpp", &[])).unwrap();
    let h = header.to_str().unwrap();
    let (code, out, err) = run(&["emit", path, "--abi", "cpp", "--check", h]);
    assert_eq!(code, 0, "{out}{err}");
    assert!(out.contains("is current"), "{out}");
    let edited = std::fs::read_to_string(&header).unwrap().replace("UINT64_C(1048576)", "UINT64_C(1048577)");
    std::fs::write(&header, edited).unwrap();
    let (code, out, err) = run(&["emit", path, "--abi", "cpp", "--check", h]);
    assert_eq!(code, 1, "{out}{err}");
    assert!(out.contains("is stale: line") && out.contains("UINT64_C(1048577)"), "{out}");
    // The other language is another file, and a file cut short is stale too.
    let (code, out, _) = run(&["emit", path, "--abi", "rust", "--check", h]);
    assert_eq!(code, 1, "{out}");
    let rust = emit("rust", &[]);
    std::fs::write(&header, &rust[..rust.len() - 40]).unwrap();
    let (code, out, _) = run(&["emit", path, "--abi", "rust", "--check", h]);
    assert_eq!(code, 1, "{out}");
    let (code, _, err) = run(&["emit", path, "--check", h]);
    assert_eq!(code, 4, "{err}");
}

/// The identifiers of a C++ header that C and C++ reserve (a `__` anywhere, or `_` and a capital
/// first), outside its comments and strings, but for the compiler's own macros the header reads.
fn reserved(header: &str) -> Vec<String> {
    const READ: [&str; 2] = ["__BYTE_ORDER__", "__ORDER_LITTLE_ENDIAN__"];
    let mut found = Vec::new();
    for line in header.lines() {
        let code = line.split("//").next().unwrap();
        let mut outside = String::new();
        let mut quoted = false;
        for c in code.chars() {
            if c == '"' {
                quoted = !quoted;
            } else if !quoted {
                outside.push(c);
            }
        }
        for word in outside.split(|c: char| !(c.is_ascii_alphanumeric() || c == '_')) {
            let caps = word.strip_prefix('_').is_some_and(|r| r.starts_with(|c: char| c.is_ascii_uppercase()));
            if (word.contains("__") || caps) && !READ.contains(&word) {
                found.push(word.to_owned());
            }
        }
    }
    found
}

#[test]
fn the_cpp_header_declares_no_identifier_that_cpp_reserves() {
    let dir = scratch("reserved");
    // A module item renamed for a clash here, and an effect's own constant (`__DG_HOSTED`).
    std::fs::write(dir.join("table.dg"), "const STEP: u64 = 1;\nfn grow(x: u64) -> u64 { x + STEP }\nshared hidden: u64 = 0;\nproc own { store hidden = 1; }\n").unwrap();
    std::fs::write(dir.join("model.dg"), "use table::grow;\nconst STEP: u64 = 5;\nshared c: Mutex<u64> = 0;\nproc w { lock x = c { *x = table::grow(*x) + STEP; } }\nexpect [] => pass;\n").unwrap();
    let effects = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/hosted/effects.dg");
    for (file, wanted) in [(dir.join("model.dg"), Some("table_m_STEP")), (effects, None)] {
        let header = dir.join(format!("{}.h", file.file_stem().unwrap().to_str().unwrap()));
        let (code, out, err) = run(&["emit", file.to_str().unwrap(), "--abi", "cpp", "-o", header.to_str().unwrap()]);
        assert_eq!(code, 0, "{out}{err}");
        let text = std::fs::read_to_string(&header).unwrap();
        assert!(reserved(&text).is_empty(), "{:?} in\n{text}", reserved(&text));
        if let Some(name) = wanted {
            assert!(text.contains(name), "{text}");
        }
        // clang names these with -Wreserved-identifier; without clang, the header still compiles.
        let (cxx, flags): (&str, &[&str]) = if Command::new("clang++").arg("--version").output().is_ok_and(|o| o.status.success()) {
            ("clang++", &["-Werror", "-Wreserved-identifier"])
        } else {
            ("c++", &["-Werror"])
        };
        let Ok(probe) = Command::new(cxx).arg("--version").output() else { continue };
        if !probe.status.success() {
            continue;
        }
        let host = header.with_extension("cpp");
        std::fs::write(&host, format!("#include \"{}\"\nint main() {{ return 0; }}\n", header.file_name().unwrap().to_str().unwrap())).unwrap();
        let built = Command::new(cxx).args(["-std=c++20", "-fsyntax-only"]).args(flags).arg(&host).output().unwrap();
        assert!(built.status.success(), "{}\n{text}", String::from_utf8_lossy(&built.stderr));
    }
}

#[test]
fn enum_groups_constant_families_in_cpp_and_rust_and_refuses_bad_prefixes() {
    let dir = scratch("enum_flag");
    let src = dir.join("fams.dg");
    std::fs::write(
        &src,
        "const K_READ: u8 = 0;\n\
         const K_WRITE: u8 = 1;\n\
         const K_DEL: u8 = 2;\n\
         const STAGE_INIT: u64 = 10;\n\
         const STAGE_COMMIT: u64 = 20;\n\
         const OTHER: u64 = 99;\n\
         shared s: u64 = 0;\n\
         proc p { store s = OTHER; }\n",
    )
    .unwrap();
    let path = src.to_str().unwrap();

    let (code, cpp, err) = run(&["emit", path, "--abi", "cpp", "--enum", "K", "--enum", "STAGE"]);
    assert_eq!(code, 0, "{cpp}{err}");
    assert!(cpp.contains("enum class K : std::uint8_t"), "{cpp}");
    assert!(cpp.contains("enum class Stage : std::uint64_t"), "{cpp}");
    assert_eq!(cpp.matches("K_READ =").count(), 1, "{cpp}");
    assert_eq!(cpp.matches("STAGE_INIT =").count(), 1, "{cpp}");
    if Command::new("c++").arg("--version").output().is_ok_and(|o| o.status.success()) {
        let header = dir.join("fams_abi.h");
        std::fs::write(&header, &cpp).unwrap();
        let main = dir.join("main.cpp");
        std::fs::write(
            &main,
            r#"#include "fams_abi.h"
using namespace fams_abi;
static_assert(static_cast<std::uint8_t>(K::WRITE) == K_WRITE && k_known(2) && !k_known(3), "k");
static_assert(static_cast<std::uint64_t>(Stage::COMMIT) == STAGE_COMMIT && stage_known(10) && !stage_known(11), "stage");
static_assert(OTHER == 99, "other");
int main() {
    return (std::string_view(k_name(K_DEL)) == "DEL" && std::string_view(stage_name(STAGE_INIT)) == "INIT") ? 0 : 1;
}
"#,
        )
        .unwrap();
        let bin = dir.join("fams_cpp");
        let built = Command::new("c++").args(["-std=c++17", "-Wall", "-Werror", "-o"]).arg(&bin).arg(&main).output().unwrap();
        assert!(built.status.success(), "{}\n{cpp}", String::from_utf8_lossy(&built.stderr));
        assert!(Command::new(&bin).status().unwrap().success());
    }

    let (code, rust, err) = run(&["emit", path, "--abi", "rust", "--enum", "K"]);
    assert_eq!(code, 0, "{rust}{err}");
    assert_eq!(rust.matches("pub const K_READ").count(), 1, "{rust}");
    assert!(rust.contains("pub fn k_known") && rust.contains("pub fn k_name"), "{rust}");
    let rs_main = dir.join("main.rs");
    std::fs::write(
        &rs_main,
        format!(
            "#![allow(dead_code)]\nmod abi {{\n{rust}\n}}\nfn main() {{\n    assert!(abi::k_known(abi::K_WRITE));\n    assert!(!abi::k_known(9));\n    assert_eq!(abi::k_name(abi::K_DEL), \"DEL\");\n    assert_eq!(abi::STAGE_INIT, 10);\n}}\n"
        ),
    )
    .unwrap();
    let rs_bin = dir.join("fams_rs");
    let built = Command::new("rustc").args(["--edition", "2021", "-o"]).arg(&rs_bin).arg(&rs_main).output().unwrap();
    assert!(built.status.success(), "{}\n{rust}", String::from_utf8_lossy(&built.stderr));
    assert!(Command::new(&rs_bin).status().unwrap().success());

    let (code, _, err) = run(&["emit", path, "--enum", "K"]);
    assert_eq!(code, 4, "{err}");
    assert!(err.contains("--enum goes with"), "{err}");
    let (code, _, err) = run(&["emit", path, "--abi", "cpp", "--enum", "MISSING"]);
    assert_eq!(code, 4, "{err}");
    assert!(err.contains("no integer constants start with `MISSING_`"), "{err}");

    let dup = dir.join("dup.dg");
    std::fs::write(&dup, "const DUP_A: u8 = 1;\nconst DUP_B: u8 = 1;\nshared s: u64 = 0;\nproc p { store s = 0; }\n").unwrap();
    let (code, _, err) = run(&["emit", dup.to_str().unwrap(), "--abi", "cpp", "--enum", "DUP"]);
    assert_eq!(code, 4, "{err}");
    assert!(err.contains("share value 1"), "{err}");
}
