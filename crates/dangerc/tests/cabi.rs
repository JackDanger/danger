//! `danger build FILE.dg --functions`: a `.dg` file's functions as a freestanding object with a C ABI
//! and a C header, which a C program links with `cc` alone, with no Rust step of its own.
#[path = "support/start.rs"]
mod start;

use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::sync::OnceLock;

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/cabi").join(name)
}

fn scratch(name: &str) -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("cabi").join(name);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn said(out: &Output) -> String {
    format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
}

fn have(tool: &str) -> bool {
    Command::new(tool).arg("--version").output().is_ok_and(|o| o.status.success())
}

fn linux() -> bool {
    cfg!(target_os = "linux")
}

/// This machine's `--target` name.
fn host() -> &'static str {
    if cfg!(target_arch = "aarch64") { "aarch64" } else { "x86_64" }
}

/// Whether the protected standard library for aarch64 can be built: a nightly with rust-src.
fn nightly() -> bool {
    Command::new("rustup").args(["run", "nightly", "rustc", "-V"]).output().is_ok_and(|o| o.status.success())
}

/// Whether a build for `target` can run here: aarch64 objects carry BTI, which takes a nightly.
fn buildable(target: &str) -> bool {
    target != "aarch64" || nightly()
}

fn build(dir: &Path, output: &str, args: &[&str]) -> Output {
    start::danger().current_dir(dir).arg("build").arg(fixture("steps.dg")).arg("--functions").args(args).arg("-o").arg(dir.join(output)).output().unwrap()
}

/// `danger build steps.dg --functions -o libsteps.a` for this machine, once per test binary.
fn library() -> &'static PathBuf {
    static BUILT: OnceLock<PathBuf> = OnceLock::new();
    BUILT.get_or_init(|| {
        let dir = scratch("host");
        let out = build(&dir, "libsteps.a", &[]);
        assert!(out.status.success(), "{}", said(&out));
        assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), dir.join("libsteps.a").display().to_string());
        dir.join("libsteps.a")
    })
}

/// `nm` of `path`: (defined globals, undefined).
fn symbols(path: &Path) -> (BTreeSet<String>, BTreeSet<String>) {
    let read = |flag: &str| -> BTreeSet<String> {
        let out = Command::new("nm").args(["-g", flag, "-P"]).arg(path).output().unwrap();
        assert!(out.status.success(), "{}", said(&out));
        String::from_utf8_lossy(&out.stdout).lines().filter_map(|l| l.split_whitespace().next()).filter(|n| !n.ends_with(':')).map(str::to_owned).collect()
    };
    (read("--defined-only"), read("--undefined-only"))
}

const ALLOWED: [&str; 5] = ["memcpy", "memmove", "memset", "memcmp", "bcmp"];

fn readelf(args: &[&str], path: &Path) -> String {
    let out = Command::new("readelf").args(args).arg(path).output().unwrap();
    assert!(out.status.success(), "{}", said(&out));
    String::from_utf8_lossy(&out.stdout).into_owned()
}

fn compile_host(lib: &Path, exe: &Path, extra: &[&str]) -> Output {
    let dir = lib.parent().unwrap();
    Command::new("cc").args(["-std=c11", "-Wall", "-Wextra", "-Werror"]).args(extra).arg("-I").arg(dir).arg(fixture("host.c")).arg(lib).arg("-o").arg(exe).output().unwrap()
}

fn build_spans(dir: &Path, output: &str, args: &[&str]) -> Output {
    start::danger().current_dir(dir).arg("build").arg(fixture("spans.dg")).arg("--functions").args(args).arg("-o").arg(dir.join(output)).output().unwrap()
}

fn compile_spans_host(dir: &Path) -> Output {
    Command::new("cc")
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror"])
        .arg("-I")
        .arg(dir)
        .arg(fixture("spans.c"))
        .arg(dir.join("libspans.o"))
        .arg("-o")
        .arg(dir.join("spanshost"))
        .output()
        .unwrap()
}

/// The slice and the array-reference parameters cross the ABI as the items themselves: the C form
/// of a `&[u8]` is the pointer and the length, and a `&mut`'s writes reach the caller's items.
#[test]
fn a_slice_parameter_passes_a_pointer_and_the_items() {
    if !linux() || !have("cc") || !buildable(host()) {
        eprintln!("not Linux with cc (and, on aarch64, a nightly rustc): the spans are not linked");
        return;
    }
    let dir = scratch("spans");
    let out = build_spans(&dir, "libspans.o", &[]);
    assert!(out.status.success(), "{}", said(&out));
    let header = std::fs::read_to_string(dir.join("libspans.o.h")).unwrap();
    for lines in [
        "uint64_t spans_fold(const uint8_t* xs, size_t xs_len);",
        "uint64_t spans_bump(uint8_t* xs, size_t xs_len, uint16_t k);",
        "uint64_t spans_turn(uint8_t block[4]);",
        "uint8_t spans_lead(const uint8_t block[4]);",
    ] {
        assert!(header.contains(lines), "{header}");
    }
    let out = compile_spans_host(&dir);
    assert!(out.status.success(), "cc: {}", said(&out));
    let run = Command::new(dir.join("spanshost")).output().unwrap();
    assert_eq!(run.status.code(), Some(0), "{}", said(&run));
}

/// A slice of non-scalar items, a tuple and a raw pointer are refused by name.
#[test]
fn the_reference_forms_without_a_c_form_are_refused_by_name() {
    let dir = scratch("spans-refused");
    let out = build_spans(&dir, "x.o", &["--export", "takes_modes"]);
    assert_eq!(out.status.code(), Some(4), "{}", said(&out));
    assert!(
        said(&out).contains("its parameter `xs` is a slice of Mode, whose items a freestanding crate may not copy item by item"),
        "{}",
        said(&out)
    );
    let out = build_spans(&dir, "x.o", &["--export", "raw"]);
    assert_eq!(out.status.code(), Some(4), "{}", said(&out));
    assert!(said(&out).contains("its parameter `p` is `* const u64`, which has no C form"), "{}", said(&out));
}

#[test]
fn a_c_program_links_the_object_and_gets_the_functions_results() {
    if !linux() || !have("cc") || !buildable(host()) {
        eprintln!("not Linux with cc (and, on aarch64, a nightly rustc): the object is not linked");
        return;
    }
    let lib = library();
    let exe = lib.with_file_name("host");
    let out = compile_host(lib, &exe, &[]);
    assert!(out.status.success(), "cc: {}", said(&out));
    let run = Command::new(&exe).output().unwrap();
    assert!(run.status.success() && String::from_utf8_lossy(&run.stdout).trim() == "ok", "{}", said(&run));
    // A variant is a build of its own, and the header says which.
    let dir = scratch("doubled");
    let out = build(&dir, "libsteps.a", &["--variant", "doubled"]);
    assert!(out.status.success(), "{}", said(&out));
    let header = std::fs::read_to_string(dir.join("libsteps.a.h")).unwrap();
    assert!(header.contains("#define steps_doubled 1"), "{header}");
    let exe = dir.join("host");
    let out = compile_host(&dir.join("libsteps.a"), &exe, &[]);
    assert!(out.status.success(), "cc: {}", said(&out));
    let run = Command::new(&exe).output().unwrap();
    assert!(run.status.success(), "{}", said(&run));
}

#[test]
fn a_panic_or_a_bad_enum_traps_at_the_boundary() {
    if !linux() || !have("cc") || !buildable(host()) {
        eprintln!("not Linux with cc: the traps are not run");
        return;
    }
    use std::os::unix::process::ExitStatusExt;
    let lib = library();
    let exe = lib.with_file_name("host_traps");
    let out = compile_host(lib, &exe, &[]);
    assert!(out.status.success(), "cc: {}", said(&out));
    // brk raises SIGTRAP on aarch64, ud2 SIGILL on x86-64: a signal, never an unwind or an exit.
    let trap = if cfg!(target_arch = "aarch64") { 5 } else { 4 };
    for case in ["overflow", "index", "enum"] {
        let run = Command::new(&exe).arg(case).output().unwrap();
        assert_eq!(run.status.signal(), Some(trap), "{case}: {:?} {}", run.status, said(&run));
    }
}

#[test]
fn the_header_declares_exactly_the_exports_and_checks_the_layout() {
    if !linux() || !have("cc") || !have("nm") || !buildable(host()) {
        eprintln!("not Linux with cc and nm: the header is not compared");
        return;
    }
    let lib = library();
    let header = std::fs::read_to_string(lib.with_file_name("libsteps.a.h")).unwrap();
    let declared: BTreeSet<String> = header
        .lines()
        .filter(|l| !l.starts_with('#') && !l.starts_with(' ') && !l.starts_with("DANGER_CABI_ASSERT") && l.ends_with(");"))
        .filter_map(|l| l.split('(').next()?.split_whitespace().last().map(str::to_owned))
        .collect();
    let (defined, undefined) = symbols(lib);
    assert_eq!(declared, defined, "the header's functions are not the object's exports");
    let listed: BTreeSet<String> = std::fs::read_to_string(lib.with_file_name("libsteps.a.exports")).unwrap().lines().map(str::to_owned).collect();
    assert_eq!(listed, defined);
    assert!(defined.contains("steps_step") && defined.contains("steps_head_pack") && !defined.contains("steps_hidden"), "{defined:?}");
    // What has no C form is said, not dropped in silence.
    assert!(header.contains("pair: its parameter `t` is `(u64, u64)`"), "{header}");
    assert!(header.contains("void steps_shift(const uint8_t out[4], uint8_t out_[4]);"), "{header}");
    let stray: Vec<&String> = undefined.iter().filter(|s| !ALLOWED.contains(&s.as_str())).collect();
    assert!(stray.is_empty(), "the object needs {stray:?}");
    // C and C++ compile the header, each checking every struct's size, alignment and offsets.
    for (lang, std) in [("c", "-std=c11"), ("c++", "-std=c++17")] {
        let out = Command::new("cc").args(["-x", lang, std, "-fsyntax-only", "-Wall", "-Werror"]).arg(lib.with_file_name("libsteps.a.h")).output().unwrap();
        assert!(out.status.success() || lang == "c++" && !have("c++"), "{lang}: {}", said(&out));
    }
    // The planted failure: a header whose struct differs from the object's must not compile.
    let wrong = lib.with_file_name("wrong.h");
    std::fs::write(&wrong, header.replacen("    uint32_t hits;", "    uint64_t hits;", 1)).unwrap();
    let out = Command::new("cc").args(["-x", "c", "-std=c11", "-fsyntax-only"]).arg(&wrong).output().unwrap();
    assert!(!out.status.success() && said(&out).contains("steps_Cell: size differs"), "a wrong layout compiled: {}", said(&out));
}

#[test]
fn the_object_runs_with_no_libc_and_no_c_runtime() {
    if !linux() || !have("cc") || !buildable(host()) {
        eprintln!("not Linux with cc: the freestanding program is not linked");
        return;
    }
    let dir = scratch("freestanding");
    let out = build(&dir, "steps.o", &["--emit", "obj"]);
    assert!(out.status.success(), "{}", said(&out));
    assert!(readelf(&["-h"], &dir.join("steps.o")).contains("REL (Relocatable file)"));
    let exe = dir.join("bare");
    let out = Command::new("cc")
        .args(["-std=c11", "-O1", "-ffreestanding", "-fno-builtin", "-fno-stack-protector", "-nostdlib", "-static", "-I"])
        .arg(&dir)
        .arg(fixture("freestanding.c"))
        .arg(dir.join("steps.o"))
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(out.status.success(), "cc: {}", said(&out));
    let run = Command::new(&exe).output().unwrap();
    assert_eq!(run.status.code(), Some(0), "{}", said(&run));
}

/// The toolchain's own ELF linker, which links for any target.
fn rust_lld() -> Option<PathBuf> {
    let sysroot = Command::new("rustc").args(["--print", "sysroot"]).output().ok()?;
    let host = Command::new("rustc").arg("-vV").output().ok()?;
    let host = String::from_utf8_lossy(&host.stdout).lines().find_map(|l| l.strip_prefix("host: ").map(str::to_owned))?;
    Some(PathBuf::from(String::from_utf8_lossy(&sysroot.stdout).trim()).join("lib/rustlib").join(host).join("bin/rust-lld")).filter(|p| p.is_file())
}

#[test]
fn an_aarch64_object_has_the_exports_and_bti_and_pac() {
    if !linux() || !have("readelf") || !have("nm") || !nightly() {
        eprintln!("not Linux with readelf, nm and a nightly rustc: the aarch64 object is not built");
        return;
    }
    let dir = scratch("aarch64");
    let out = build(&dir, "steps.o", &["--target", "aarch64", "--emit", "obj"]);
    assert!(out.status.success(), "{}", said(&out));
    let object = dir.join("steps.o");
    let head = readelf(&["-h"], &object);
    assert!(head.contains("AArch64") && head.contains("REL (Relocatable file)"), "{head}");
    let (defined, undefined) = symbols(&object);
    assert!(defined.contains("steps_step") && defined.contains("steps_add"), "{defined:?}");
    assert!(undefined.iter().all(|s| ALLOWED.contains(&s.as_str())), "{undefined:?}");
    let notes = readelf(&["-n"], &object);
    assert!(notes.contains("AArch64 feature: BTI, PAC"), "no BTI and PAC note: {notes}");
    // The planted failure: without protection the same object has no such note, which the check tells apart.
    let out = start::danger()
        .current_dir(&dir)
        .arg("build")
        .arg(fixture("steps.dg"))
        .args(["--functions", "--target", "aarch64", "--emit", "obj", "-o"])
        .arg(dir.join("plain.o"))
        .env("DANGER_BRANCH_PROTECTION", "off")
        .output()
        .unwrap();
    assert!(out.status.success(), "{}", said(&out));
    assert!(!readelf(&["-n"], &dir.join("plain.o")).contains("BTI"), "an unprotected object reads as protected: the test checks nothing");
}

#[test]
fn an_x86_64_object_links_and_runs_without_libc() {
    let installed = Command::new("rustc").args(["--print", "target-libdir", "--target", "x86_64-unknown-linux-gnu"]).output();
    let installed = installed.ok().filter(|o| o.status.success()).is_some_and(|o| Path::new(String::from_utf8_lossy(&o.stdout).trim()).join("..").exists());
    if !linux() || !have("readelf") || !have("nm") || !installed {
        eprintln!("not Linux with readelf, nm and rustc's x86_64-unknown-linux-gnu target: the x86-64 object is not built");
        return;
    }
    let dir = scratch("x86_64");
    let out = build(&dir, "steps.o", &["--target", "x86_64"]);
    assert!(out.status.success(), "{}", said(&out));
    let object = dir.join("steps.o");
    assert!(readelf(&["-h"], &object).contains("X86-64"));
    let (defined, undefined) = symbols(&object);
    assert!(defined.contains("steps_step"), "{defined:?}");
    assert!(undefined.iter().all(|s| ALLOWED.contains(&s.as_str())), "{undefined:?}");
    // Run it: natively, or under qemu on another machine, linked with no libc and no C runtime.
    let clang = ["clang", "clang-19", "clang-18"].into_iter().find(|c| have(c));
    let qemu = ["qemu-x86_64-static", "qemu-x86_64"].into_iter().find(|q| have(q));
    let (Some(clang), Some(lld)) = (clang, rust_lld()) else {
        eprintln!("no clang or rust-lld: the x86-64 object is not run");
        return;
    };
    if !cfg!(target_arch = "x86_64") && qemu.is_none() {
        eprintln!("no qemu-x86_64: the x86-64 object is not run");
        return;
    }
    let main = dir.join("freestanding.o");
    let out = Command::new(clang)
        .args(["--target=x86_64-linux-gnu", "-std=c11", "-O1", "-ffreestanding", "-fno-builtin", "-fno-stack-protector", "-fno-pic", "-c", "-I"])
        .arg(&dir)
        .arg(fixture("freestanding.c"))
        .arg("-o")
        .arg(&main)
        .output()
        .unwrap();
    assert!(out.status.success(), "{clang}: {}", said(&out));
    let exe = dir.join("bare");
    let out = Command::new(&lld).args(["-flavor", "gnu", "-static", "-e", "_start", "-o"]).arg(&exe).arg(&main).arg(&object).output().unwrap();
    assert!(out.status.success(), "rust-lld: {}", said(&out));
    let run = match qemu.filter(|_| !cfg!(target_arch = "x86_64")) {
        Some(q) => Command::new(q).arg(&exe).output().unwrap(),
        None => Command::new(&exe).output().unwrap(),
    };
    assert_eq!(run.status.code(), Some(0), "{}", said(&run));
}

#[test]
fn panic_refuse_fails_a_build_whose_functions_can_still_panic() {
    if !linux() || !buildable(host()) {
        eprintln!("not Linux: --panic refuse is not tried");
        return;
    }
    let dir = scratch("refuse");
    let out = build(&dir, "clean.o", &["--panic", "refuse", "--export", "mix,next=steps_next_mode"]);
    assert!(out.status.success(), "{}", said(&out));
    let header = std::fs::read_to_string(dir.join("clean.o.h")).unwrap();
    assert!(header.contains("steps_Mode steps_next_mode(steps_Mode m);") && header.contains("uint64_t steps_mix(uint64_t a, uint64_t b);"), "{header}");
    // `add` overflows on some inputs, so its check cannot be optimized away.
    let out = build(&dir, "add.o", &["--panic", "refuse", "--export", "mix,add"]);
    assert_eq!(out.status.code(), Some(4), "{}", said(&out));
    let text = said(&out);
    assert!(text.contains("a panic survives optimization"), "{text}");
    assert!(text.contains("`add` (line "), "{text}");
    assert!(!text.contains("`mix`"), "{text}");
}

#[test]
fn what_has_no_c_form_is_refused_by_name() {
    let dir = scratch("refused");
    let out = build(&dir, "x.o", &["--export", "pair"]);
    assert_eq!(out.status.code(), Some(4), "{}", said(&out));
    assert!(said(&out).contains("--export pair: its parameter `t` is `(u64, u64)`, which has no C form"), "{}", said(&out));
    let out = build(&dir, "x.o", &["--export", "nothing_here"]);
    assert!(said(&out).contains("no function `nothing_here`"), "{}", said(&out));
    let out = start::danger().arg("emit").arg(fixture("steps.dg")).args(["--functions", "--prefix", "x_"]).output().unwrap();
    assert!(said(&out).contains("go with `danger build FILE.dg --functions`"), "{}", said(&out));
}

/// `danger emit --functions --tests cpp|rust`: each function over a finite domain at every input, with
/// the model's values, agrees with the object and with the Rust the model compiles to; an object from
/// a file whose decision differs at one input fails the C++ test there.
#[test]
fn the_tests_of_each_decision_agree_with_its_object_and_catch_one_that_differs() {
    if !linux() || !have("c++") || !buildable(host()) {
        return;
    }
    let dir = scratch("decisions");
    let emit = |file: &Path, args: &[&str]| {
        let out = start::danger().current_dir(&dir).arg("emit").arg(file).arg("--functions").args(args).output().unwrap();
        assert!(out.status.success(), "{}", said(&out));
        String::from_utf8(out.stdout).unwrap()
    };
    let model = fixture("decisions.dg");
    let rust = emit(&model, &["--tests", "rust"]);
    assert!(rust.contains("decide(listed, garbage, tries, kind): every input, 48 rows") && rust.contains("assert!(matches!(decide(true, true, 0, 0), Action::Drop)"), "{rust}");
    assert!(rust.contains("scale(x): an input for its one path, which decides nothing, 1 row") && !rust.contains("// Not tested"), "{rust}");
    assert!(rust.contains("settle(st, k): an input for each of all 3 paths, taking 4 of the 4 sides of its decisions") && rust.contains("settle([2, 0, 0], 0), [2, 0, 0]"), "{rust}");
    std::fs::write(dir.join("all.rs"), format!("{}\n{rust}", emit(&model, &[]))).unwrap();
    let out = Command::new("rustc").current_dir(&dir).args(["--edition=2021", "--test", "-o", "rust_tests", "all.rs"]).output().unwrap();
    assert!(out.status.success(), "{}", said(&out));
    assert!(Command::new(dir.join("rust_tests")).output().unwrap().status.success());
    std::fs::write(dir.join("tests.cpp"), emit(&model, &["--tests", "cpp"])).unwrap();
    let run = |source: &Path| {
        let out = start::danger().current_dir(&dir).arg("build").arg(source).arg("--functions").arg("-o").arg(dir.join("libdecisions.a")).output().unwrap();
        assert!(out.status.success(), "{}", said(&out));
        let out = Command::new("c++").current_dir(&dir).args(["-std=c++17", "tests.cpp", "-L.", "-ldecisions", "-o", "tests"]).output().unwrap();
        assert!(out.status.success(), "{}", said(&out));
        Command::new(dir.join("tests")).output().unwrap()
    };
    let out = run(&model);
    assert!(out.status.success() && said(&out).contains("every decision agrees with the model"), "{}", said(&out));
    // The same file with one decision changed where `kind` is 1.
    let changed = dir.join("decisions.dg");
    std::fs::write(&changed, std::fs::read_to_string(&model).unwrap().replace("garbage && kind != 1", "garbage")).unwrap();
    let out = run(&changed);
    assert!(!out.status.success() && said(&out).contains("decide(listed=1, garbage=1, tries=0, kind=1): the model says 2"), "{}", said(&out));
    // An array's decision changed at the edge of its comparison alone.
    std::fs::write(&changed, std::fs::read_to_string(&model).unwrap().replace("s[2] >= 100", "s[2] > 100")).unwrap();
    let out = run(&changed);
    assert!(!out.status.success() && said(&out).contains("word 2 is 100, the model says 0"), "{}", said(&out));
}
