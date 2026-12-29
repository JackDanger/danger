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

/// The defined global symbols of `archive` that are not the Danger C ABI of `stem` (`STEM_*`) or one of
/// `own`, the `extern "C"` items of the `.dg` file: what the check refuses.
fn leaked(archive: &Path, stem: &str, own: &[&str]) -> Vec<String> {
    let out = Command::new("nm").args(["-g", "--defined-only", "-P"]).arg(archive).output().unwrap();
    assert!(out.status.success(), "{}", said(&out));
    String::from_utf8_lossy(&out.stdout)
        .lines()
        .filter_map(|line| {
            let mut fields = line.split_whitespace();
            let (name, kind) = (fields.next()?, fields.next()?);
            (kind.len() == 1 && !name.ends_with(':')).then(|| name.to_owned())
        })
        .filter(|name| !name.starts_with(&format!("{stem}_")) && !own.contains(&name.as_str()))
        .collect()
}

fn exports(archive: &Path) -> Vec<String> {
    let out = Command::new("nm").args(["-g", "--defined-only", "-P"]).arg(archive).output().unwrap();
    String::from_utf8_lossy(&out.stdout).lines().filter_map(|l| l.split_whitespace().next()).filter(|n| !n.ends_with(':')).map(str::to_owned).collect()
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
        let undefined = Command::new("nm").args(["-u", "-P"]).arg(lib).output().unwrap();
        let undefined = String::from_utf8_lossy(&undefined.stdout);
        assert!(undefined.lines().any(|l| l.starts_with("_Unwind_RaiseException U")), "{undefined}");
        assert!(undefined.lines().any(|l| l.starts_with("host_record U")), "{undefined}");
        assert!(!undefined.lines().any(|l| l.starts_with("__cxa_thread_atexit_impl U")), "a weak reference became strong: {undefined}");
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
        let out = Command::new("rustc").args(["--edition", "2021", "--crate-type=staticlib", "-O", "-C", "strip=debuginfo", "--crate-name", stem])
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
    let out = Command::new("c++").args(["-std=c++17", "-O1"]).arg(fixture("host.cpp")).arg("-Wl,--whole-archive").args(&old).arg(foreign())
        .args(["-Wl,--no-whole-archive", "-lpthread", "-ldl", "-o"]).arg(&host).output().unwrap();
    assert!(!out.status.success(), "two unsealed libraries linked");
    assert!(said(&out).contains("multiple definition"), "{}", said(&out));
}

/// Links the host with both Danger libraries and the foreign library, with `flags`, and runs it.
fn link_and_run(name: &str, flags: &[&str], whole_archive: bool) {
    let (alpha, beta) = libraries();
    let host = scratch().join(format!("host-{name}"));
    let mut cxx = Command::new("c++");
    cxx.args(["-std=c++17"]).args(flags).arg(fixture("host.cpp"));
    if whole_archive {
        cxx.arg("-Wl,--whole-archive");
    }
    cxx.arg(alpha).arg(beta);
    if whole_archive {
        cxx.arg("-Wl,--no-whole-archive");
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

fn cxx_links(flags: &[&str]) -> bool {
    let probe = scratch().join("probe.cpp");
    std::fs::write(&probe, "int main() { return 0; }\n").unwrap();
    Command::new("c++").args(flags).arg(&probe).arg("-o").arg(scratch().join("probe")).output().is_ok_and(|o| o.status.success())
}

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
