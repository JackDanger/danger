//! The static library of `danger build FILE.dg --lib` exports the Danger C ABI and nothing else, so a
//! host can link two of them, and any other Rust static library with its own std, into one binary.
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/lib_symbols").join(name)
}

fn scratch() -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("lib_symbols");
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn said(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

fn have(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|o| o.status.success())
}

/// `danger build STEM.dg --lib`, once per test binary.
fn library(stem: &str) -> PathBuf {
    let lib = scratch().join(format!("lib{stem}.a"));
    let out = start::danger().arg("build").arg(fixture(&format!("{stem}.dg"))).arg("--lib").arg("-o").arg(&lib).output().unwrap();
    assert!(out.status.success(), "{}", said(&out));
    lib
}

fn libraries() -> &'static (PathBuf, PathBuf) {
    static BUILT: OnceLock<(PathBuf, PathBuf)> = OnceLock::new();
    BUILT.get_or_init(|| (library("alpha"), library("beta")))
}

/// A rustc other than the one on `PATH` if rustup has one, so that the foreign library's std is another
/// release than the Danger libraries'; else the same rustc, which shares the most symbol names.
fn foreign_rustc() -> Command {
    let version = |mut c: Command| c.arg("-V").output().ok().filter(|o| o.status.success()).map(|o| o.stdout);
    let ours = version(Command::new("rustc"));
    let toolchains = Command::new("rustup").args(["toolchain", "list"]).output().map(|o| String::from_utf8_lossy(&o.stdout).into_owned()).unwrap_or_default();
    for toolchain in toolchains.lines().filter_map(|l| l.split_whitespace().next()) {
        let rustc = || {
            let mut c = Command::new("rustup");
            c.args(["run", toolchain, "rustc"]);
            c
        };
        if version(rustc()).is_some_and(|v| Some(&v) != ours.as_ref()) {
            return rustc();
        }
    }
    Command::new("rustc")
}

/// The foreign Rust static library, built as every Rust staticlib is: exporting everything.
fn foreign() -> &'static PathBuf {
    static BUILT: OnceLock<PathBuf> = OnceLock::new();
    BUILT.get_or_init(|| {
        let lib = scratch().join("libforeign.a");
        let out = foreign_rustc().args(["--edition", "2021", "--crate-type=staticlib", "-O", "-C", "strip=debuginfo", "--crate-name", "foreign"])
            .arg(fixture("foreign.rs")).arg("-o").arg(&lib).output().unwrap();
        assert!(out.status.success(), "{}", said(&out));
        lib
    })
}

fn nm_command() -> Command {
    if cfg!(target_vendor = "apple") {
        let mut cmd = if Path::new("/usr/bin/nm").is_file() {
            Command::new("/usr/bin/nm")
        } else {
            Command::new("nm")
        };
        cmd.arg("--no-llvm-bc");
        cmd
    } else {
        Command::new("nm")
    }
}

fn c_symbol(name: &str) -> &str {
    if cfg!(target_vendor = "apple") {
        name.strip_prefix('_').unwrap_or(name)
    } else {
        name
    }
}

/// The defined global symbols of `archive` that are not the Danger C ABI of `stem` (`STEM_*`) or one of
/// `own`, the `extern "C"` items of the `.dg` file: what the check refuses.
fn leaked(archive: &Path, stem: &str, own: &[&str]) -> Vec<String> {
    let args = if cfg!(target_vendor = "apple") { ["-g", "-U", "-P"] } else { ["-g", "--defined-only", "-P"] };
    let out = nm_command().args(args).arg(archive).output().unwrap();
    assert!(out.status.success(), "{}", said(&out));
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|line| {
            let mut fields = line.split_whitespace();
            let (name, kind) = (fields.next()?, fields.next()?);
            (kind.len() == 1 && !name.ends_with(':')).then(|| c_symbol(name).to_owned())
        })
        .filter(|name| !name.starts_with(&format!("{stem}_")) && !own.contains(&name.as_str()))
        .collect()
}

fn exports(archive: &Path) -> Vec<String> {
    let args = if cfg!(target_vendor = "apple") { ["-g", "-U", "-P"] } else { ["-g", "--defined-only", "-P"] };
    let out = nm_command().args(args).arg(archive).output().unwrap();
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|l| l.split_whitespace().next())
        .filter(|n| !n.ends_with(':'))
        .map(|n| c_symbol(n).to_owned())
        .collect()
}

const ALPHA_OWN: [&str; 1] = ["fixture_alpha_answer"];
const BETA_OWN: [&str; 1] = ["fixture_beta_answer"];

#[test]
fn a_library_exports_only_the_danger_abi() {
    if !have("nm") {
        return;
    }
    let (alpha, beta) = libraries();
    for (lib, stem, own) in [(alpha, "alpha", ALPHA_OWN), (beta, "beta", BETA_OWN)] {
        let leaked = leaked(lib, stem, &own);
        assert!(leaked.is_empty(), "{} exports {} symbols outside the Danger C ABI: {:?}", lib.display(), leaked.len(), &leaked[..leaked.len().min(20)]);
        let exported = exports(lib);
        for name in ["danger_start", "sum", "caught", "boom", "tls_bump"].map(|n| format!("{stem}_{n}")).iter().chain(own.map(String::from).iter()) {
            assert!(exported.contains(name), "{} does not export {name}: {exported:?}", lib.display());
        }
        // The libc and unwinder references stay references, weak ones weak.
        let undefined = nm_command().args(["-u", "-P"]).arg(lib).output().unwrap();
        let undefined = String::from_utf8_lossy(&undefined.stdout);
        assert!(
            undefined.lines().any(|l| c_symbol(l.split_whitespace().next().unwrap_or("")) == "_Unwind_RaiseException"),
            "{undefined}"
        );
        assert!(
            undefined.lines().any(|l| c_symbol(l.split_whitespace().next().unwrap_or("")) == "host_record"),
            "{undefined}"
        );
        if !cfg!(target_vendor = "apple") {
            assert!(!undefined.lines().any(|l| l.starts_with("__cxa_thread_atexit_impl U")), "a weak reference became strong: {undefined}");
        }
    }
    // No section group survives, so the host's link cannot keep one library's copy of a group for both.
    if have("readelf") {
        let groups = Command::new("readelf").arg("-g").arg(alpha).output().unwrap();
        assert!(!String::from_utf8_lossy(&groups.stdout).contains("COMDAT"), "{}", said(&groups));
    }
}

/// What `danger build --lib` wrote before it sealed the archive: rustc's staticlib of the same native
/// source. The check refuses it, and a host cannot link two of them.
#[test]
fn the_check_refuses_an_unsealed_archive() {
    if !have("nm") {
        return;
    }
    let mut old = Vec::new();
    for stem in ["alpha", "beta"] {
        let emitted = start::danger().arg("emit").arg(fixture(&format!("{stem}.dg"))).output().unwrap();
        assert!(emitted.status.success(), "{}", said(&emitted));
        let dir = PathBuf::from(String::from_utf8_lossy(&emitted.stdout).trim());
        let lib = scratch().join(format!("lib{stem}-unsealed.a"));
        let out = Command::new("rustc").args(["--edition", "2021", "--crate-type=staticlib", "-O", "-C", "strip=debuginfo", "-C", "embed-bitcode=no", "--crate-name", stem])
            .arg(dir.join(format!("{stem}.rs"))).arg("-o").arg(&lib).output().unwrap();
        assert!(out.status.success(), "{}", said(&out));
        old.push(lib);
    }
    let leaked = leaked(&old[0], "alpha", &ALPHA_OWN);
    // rustc names the allocator shim `_RNvCs.._7___rustc12___rust_alloc`, the same in every staticlib of
    // one rustc release.
    for name in ["rust_eh_personality", "__rust_alloc"] {
        assert!(leaked.iter().any(|l| l == name || l.starts_with("_R") && l.ends_with(name)), "the check misses {name}: {} leaked", leaked.len());
    }
    assert!(leaked.iter().any(|l| l.starts_with("_ZN") || l.starts_with("_R")), "the check misses mangled std");
    if !have("c++") {
        return;
    }
    let host = scratch().join("host-unsealed");
    let mut cxx = Command::new("c++");
    cxx.args(["-std=c++17", "-O1"]).arg(fixture("host.cpp"));
    if cfg!(target_vendor = "apple") {
        cxx.arg("-Wl,-all_load").args(&old).arg(foreign()).args(["-lpthread", "-ldl", "-o"]).arg(&host);
    } else {
        cxx.arg("-Wl,--whole-archive").args(&old).arg(foreign()).args(["-Wl,--no-whole-archive", "-lpthread", "-ldl", "-o"]).arg(&host);
    }
    let out = cxx.output().unwrap();
    assert!(!out.status.success(), "two unsealed libraries linked");
    let msg = said(&out);
    assert!(msg.contains("multiple definition") || msg.contains("duplicate symbol"), "{msg}");
}

/// Links the host with both Danger libraries and the foreign library, with `flags`, and runs it.
#[cfg(not(target_vendor = "apple"))]
fn link_and_run(name: &str, flags: &[&str], whole_archive: bool) {
    let (alpha, beta) = libraries();
    let host = scratch().join(format!("host-{name}"));
    let mut cxx = Command::new("c++");
    cxx.args(["-std=c++17"]).args(flags).arg(fixture("host.cpp"));
    if whole_archive {
        if cfg!(target_vendor = "apple") {
            cxx.arg("-Wl,-force_load").arg(alpha).arg("-Wl,-force_load").arg(beta);
        } else {
            cxx.arg("-Wl,--whole-archive").arg(alpha).arg(beta).arg("-Wl,--no-whole-archive");
        }
    } else {
        cxx.arg(alpha).arg(beta);
    }
    cxx.arg(foreign()).args(["-lpthread", "-ldl", "-o"]).arg(&host);
    let built = cxx.output().unwrap();
    assert!(built.status.success(), "{name}: {}", said(&built));
    let ran = Command::new(&host).output().unwrap();
    assert!(ran.status.success(), "{name}: {}", said(&ran));
    assert!(String::from_utf8_lossy(&ran.stdout).contains("hosted two Danger libraries and a foreign Rust library"), "{name}: {}", said(&ran));
    // A panic at the C boundary aborts the process; the host's `catch (...)` never sees it.
    let panicked = Command::new(&host).arg("panic").output().unwrap();
    assert!(!String::from_utf8_lossy(&panicked.stdout).contains("caught"), "{name}: a panic unwound into C++");
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        assert_eq!(panicked.status.signal(), Some(6), "{name}: {:?} {}", panicked.status, said(&panicked));
    }
}

#[cfg(not(target_vendor = "apple"))]
fn cxx_links(flags: &[&str]) -> bool {
    let probe = scratch().join("probe.cpp");
    std::fs::write(&probe, "int main() { return 0; }\n").unwrap();
    Command::new("c++").args(flags).arg(&probe).arg("-o").arg(scratch().join("probe")).output().is_ok_and(|o| o.status.success())
}

#[cfg(not(target_vendor = "apple"))]
#[test]
fn a_host_links_two_libraries_and_a_foreign_rust_library() {
    if !have("c++") {
        return;
    }
    link_and_run("plain", &["-O1"], false);
    link_and_run("whole-archive", &["-O1"], true);
    link_and_run("gc-sections", &["-O2", "-ffunction-sections", "-Wl,--gc-sections"], false);
    if cxx_links(&["-flto", "-O2"]) {
        link_and_run("lto", &["-flto", "-O2"], false);
        link_and_run("lto-whole-archive", &["-flto", "-O2"], true);
    }
    if cxx_links(&["-fuse-ld=gold"]) {
        link_and_run("gold", &["-O1", "-fuse-ld=gold"], false);
    }
    // lld: the system's, or the one in the Rust toolchain (`gcc-ld/ld.lld`).
    let sysroot = Command::new("rustc").args(["--print", "sysroot"]).output().map(|o| String::from_utf8_lossy(&o.stdout).trim().to_owned()).unwrap_or_default();
    let host = Command::new("rustc").arg("-vV").output().map(|o| String::from_utf8_lossy(&o.stdout).into_owned()).unwrap_or_default();
    let host = host.lines().find_map(|l| l.strip_prefix("host: ")).unwrap_or_default();
    let gcc_ld = format!("-B{sysroot}/lib/rustlib/{host}/bin/gcc-ld");
    for lld in [vec!["-fuse-ld=lld"], vec!["-fuse-ld=lld", gcc_ld.as_str()]] {
        if cxx_links(&lld) {
            link_and_run("lld", &[&["-O1"], &lld[..]].concat(), false);
            link_and_run("lld-whole-archive", &[&["-O1"], &lld[..]].concat(), true);
            break;
        }
    }
}

/// Mach-O compact unwind encodes at most 3 distinct personality routines per binary.
/// Verify both: (1) two sealed Danger libraries linked into a C++ host with exceptions
/// (3 personalities: alpha + beta + `__gxx_personality_v0`), and (2) two sealed Danger
/// libraries + a foreign Rust staticlib linked with `-fno-exceptions` (3 personalities).
#[cfg(target_vendor = "apple")]
#[test]
fn a_host_links_two_libraries_and_a_foreign_rust_library() {
    if !have("c++") {
        return;
    }
    let (alpha, beta) = libraries();
    let two_cpp = scratch().join("two_host.cpp");
    std::fs::write(
        &two_cpp,
        r#"
#include <atomic>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <stdexcept>
#include <thread>
extern "C" {
int32_t alpha_danger_start();
int32_t beta_danger_start();
uint64_t alpha_sum(uint64_t), beta_sum(uint64_t);
uint64_t alpha_caught(), beta_caught();
uint64_t alpha_tls_bump(), beta_tls_bump();
uint64_t fixture_alpha_answer(), fixture_beta_answer();
void alpha_boom();
}
static std::atomic<uint64_t> records[3];
extern "C" void host_record(uint64_t lib, uint64_t v) { records[lib] += v; }
int main(int argc, char** argv) {
    if (argc > 1 && std::strcmp(argv[1], "panic") == 0) {
        try { alpha_boom(); } catch (...) { std::puts("caught"); return 1; }
        return 2;
    }
    int32_t a = -1, b = -1;
    std::thread ta([&]{ a = alpha_danger_start(); }), tb([&]{ b = beta_danger_start(); });
    ta.join(); tb.join();
    if (a != 0 || b != 0) return 1;
    if (records[1] != 2 || records[2] != 2) return 2;
    if (alpha_sum(100000) != 4999950000ull || beta_sum(1000) != 499500ull) return 3;
    if (alpha_caught() != 1 || beta_caught() != 1) return 4;
    bool cpp = false;
    try { throw std::runtime_error("c++"); } catch (const std::runtime_error &) { cpp = true; }
    if (!cpp) return 5;
    if (alpha_tls_bump() != 1 || alpha_tls_bump() != 2 || beta_tls_bump() != 1) return 6;
    if (fixture_alpha_answer() != 42 || fixture_beta_answer() != 43) return 7;
    std::puts("hosted two sealed Danger libraries on Mach-O");
    return 0;
}
"#,
    )
    .unwrap();
    for (name, flags, force_load) in [
        ("macho-plain", &["-O1"][..], false),
        ("macho-force-load", &["-O1"][..], true),
        ("macho-dead-strip", &["-O2", "-Wl,-dead_strip"][..], false),
    ] {
        let host = scratch().join(format!("host-{name}"));
        let mut cxx = Command::new("c++");
        cxx.args(["-std=c++17"]).args(flags).arg(&two_cpp);
        if force_load {
            cxx.arg("-Wl,-force_load").arg(alpha).arg("-Wl,-force_load").arg(beta);
        } else {
            cxx.arg(alpha).arg(beta);
        }
        cxx.args(["-lpthread", "-ldl", "-o"]).arg(&host);
        let built = cxx.output().unwrap();
        assert!(built.status.success(), "{name}: {}", said(&built));
        let ran = Command::new(&host).output().unwrap();
        assert!(ran.status.success(), "{name}: {}", said(&ran));
        assert!(String::from_utf8_lossy(&ran.stdout).contains("hosted two sealed Danger libraries on Mach-O"), "{name}: {}", said(&ran));
        let panicked = Command::new(&host).arg("panic").output().unwrap();
        assert!(!String::from_utf8_lossy(&panicked.stdout).contains("caught"), "{name}: a panic unwound into C++");
        use std::os::unix::process::ExitStatusExt;
        assert_eq!(panicked.status.signal(), Some(6), "{name}: {:?} {}", panicked.status, said(&panicked));
    }
    // Two sealed Danger libraries + a foreign Rust staticlib under `-fno-exceptions`.
    let three_cpp = scratch().join("three_host.cpp");
    let stripped_host = std::fs::read_to_string(fixture("host.cpp"))
        .unwrap()
        .replace("try { alpha_boom(); } catch (...) { std::printf(\"caught a Rust panic in C++\\n\"); return 3; }", "alpha_boom();")
        .replace("try { throw std::runtime_error(\"c++\"); } catch (const std::runtime_error &) { cpp = true; }", "cpp = true;");
    std::fs::write(&three_cpp, stripped_host).unwrap();
    let host3 = scratch().join("host-macho-three");
    let built = Command::new("c++")
        .args(["-std=c++17", "-O1", "-fno-exceptions"])
        .arg(&three_cpp)
        .arg(alpha)
        .arg(beta)
        .arg(foreign())
        .args(["-lpthread", "-ldl", "-o"])
        .arg(&host3)
        .output()
        .unwrap();
    assert!(built.status.success(), "macho-three: {}", said(&built));
    let ran = Command::new(&host3).output().unwrap();
    assert!(ran.status.success(), "macho-three: {}", said(&ran));
    assert!(String::from_utf8_lossy(&ran.stdout).contains("hosted two Danger libraries and a foreign Rust library"), "macho-three: {}", said(&ran));
}

#[test]
fn macro_expanded_exports_and_sidecars_match_sealed_archive() {
    let dir = scratch().join("macro_exp");
    std::fs::create_dir_all(&dir).unwrap();
    let dg = dir.join("macro_exp.dg");
    std::fs::write(
        &dg,
        r#"
#[native]
mod exports {
    macro_rules! export_fn {
        ($n:ident) => {
            #[no_mangle]
            pub extern "C" fn $n(x: u32) -> u32 { x + 1 }
        };
    }
    export_fn!(macro_plus_one);
}
proc worker {
    let _ = 1u32;
}
"#,
    )
    .unwrap();
    let lib = dir.join("libmacro_exp.a");
    let out = start::danger().args(["build"]).arg(&dg).args(["--lib", "-o"]).arg(&lib).output().unwrap();
    assert!(out.status.success(), "{}", said(&out));
    assert!(leaked(&lib, "macro_exp", &["macro_plus_one"]).is_empty());

    let mut exports_path = lib.as_os_str().to_owned();
    exports_path.push(".exports");
    let exports_text = std::fs::read_to_string(&exports_path).unwrap();
    let sidecar_exports: Vec<String> = exports_text.lines().filter(|l| !l.is_empty()).map(str::to_owned).collect();
    assert!(sidecar_exports.iter().any(|s| s == "macro_plus_one"), "{sidecar_exports:?}");
    assert!(sidecar_exports.iter().any(|s| s == "macro_exp_danger_start"), "{sidecar_exports:?}");

    let args = if cfg!(target_vendor = "apple") { ["-g", "-U", "-P"] } else { ["-g", "--defined-only", "-P"] };
    let nm_out = nm_command().args(args).arg(&lib).output().unwrap();
    assert!(nm_out.status.success(), "{}", said(&nm_out));
    let mut nm_syms: Vec<String> = String::from_utf8_lossy(&nm_out.stdout)
        .lines()
        .filter(|l| !l.is_empty() && !l.ends_with(':'))
        .filter_map(|l| l.split_whitespace().next())
        .map(|s| c_symbol(s).to_owned())
        .collect();
    nm_syms.sort();
    nm_syms.dedup();
    assert_eq!(sidecar_exports, nm_syms, "sidecar exports must match sealed archive globals");

    let mut header_path = lib.as_os_str().to_owned();
    header_path.push(".h");
    let header_text = std::fs::read_to_string(&header_path).unwrap();
    for needle in ["macro_exp_start(", "macro_exp_call_bytes(", "macro_exp_pid_worker(", "macro_plus_one"] {
        assert!(header_text.contains(needle), "missing {needle} in:\n{header_text}");
    }
    if have("cc") {
        let c_file = dir.join("host.c");
        std::fs::write(
            &c_file,
            r#"
#include <stdint.h>
#include <stdio.h>
#include "libmacro_exp.a.h"
uint32_t macro_plus_one(uint32_t x);
int main(void) {
    if (macro_exp_start() != 0) return 1;
    if (macro_plus_one(41) != 42) return 2;
    if (macro_exp_join() != 0) return 3;
    printf("macro ok\n");
    return 0;
}
"#,
        )
        .unwrap();
        let bin = dir.join("host");
        let built = Command::new("cc")
            .args(["-std=c11", "-I"])
            .arg(&dir)
            .arg(&c_file)
            .arg(&lib)
            .args(["-lpthread", "-ldl", "-lm", "-o"])
            .arg(&bin)
            .output()
            .unwrap();
        assert!(built.status.success(), "{}", said(&built));
        let ran = Command::new(&bin).output().unwrap();
        assert!(ran.status.success() && String::from_utf8_lossy(&ran.stdout).contains("macro ok"), "{}", said(&ran));
    }
}
