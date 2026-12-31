//! A Danger program as a static library that a C or C++ host links (`danger build FILE.dg --lib`).
#[path = "support/start.rs"]
mod start;

use std::path::{Path, PathBuf};
use std::process::Command;

fn fixture(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/hosted").join(name)
}

fn scratch() -> PathBuf {
    let dir = Path::new(env!("CARGO_TARGET_TMPDIR")).join("hosted");
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

#[test]
fn a_host_links_the_processes_and_their_effects_go_to_it() {
    let dir = scratch();
    let lib = dir.join("librt.a");
    let out = start::danger().args(["build"]).arg(fixture("rt.dg")).arg("--lib").arg("-o").arg(&lib).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    assert!(lib.is_file());
    // The model of the same file passes, and its variant breaks the claim.
    let test = start::danger().args(["test"]).arg(fixture("rt.dg")).arg("--brief").output().unwrap();
    assert!(test.status.success(), "{}", String::from_utf8_lossy(&test.stdout));
    // A C++ compiler is optional on a test machine; where there is one, the host runs the library.
    let Ok(cxx) = Command::new("c++").arg("--version").output() else { return };
    if !cxx.status.success() {
        return;
    }
    let host = dir.join("host");
    let built = Command::new("c++").args(["-std=c++20", "-O1"]).arg(fixture("host.cpp")).arg(&lib)
        .args(["-lpthread", "-ldl", "-o"]).arg(&host).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let ran = Command::new(&host).output().unwrap();
    assert!(ran.status.success(), "{}{}", String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
    assert!(String::from_utf8_lossy(&ran.stdout).contains("replies 1000 ok 1000 keeper 500 500"));
}

#[test]
fn a_library_is_not_a_checked_model_flag() {
    let out = start::danger().args(["check"]).arg(fixture("rt.dg")).arg("--lib").output().unwrap();
    assert_eq!(out.status.code(), Some(4));
}

fn have_cxx() -> bool {
    Command::new("c++").arg("--version").output().is_ok_and(|o| o.status.success())
}

/// `danger build FILE --lib -o lib`, and the C++ host linked with it.
fn host_of(dg: &str, cpp: &str, dir: &Path) -> PathBuf {
    let lib = dir.join(format!("lib{}.a", dg.trim_end_matches(".dg")));
    let out = start::danger().args(["build"]).arg(fixture(dg)).arg("--lib").arg("-o").arg(&lib).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let header = dir.join(format!("{}.h", dg.trim_end_matches(".dg")));
    let out = start::danger().args(["emit"]).arg(fixture(dg)).args(["--abi", "cpp", "-o"]).arg(&header).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let host = dir.join(cpp.trim_end_matches(".cpp"));
    let built = Command::new("c++").args(["-std=c++20", "-O1", "-I"]).arg(dir).arg(fixture(cpp)).arg(&lib)
        .args(["-lpthread", "-ldl", "-o"]).arg(&host).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    host
}

#[test]
fn a_host_posts_drains_cancels_and_starts_the_library_again() {
    let test = start::danger().args(["test"]).arg(fixture("life.dg")).arg("--brief").output().unwrap();
    assert!(test.status.success(), "{}", String::from_utf8_lossy(&test.stdout));
    if !have_cxx() {
        return;
    }
    let dir = scratch().join("life");
    std::fs::create_dir_all(&dir).unwrap();
    let host = host_of("life.dg", "life.cpp", &dir);
    // A drain that lost a post, or a cancel that hung, would fail some run of many.
    for _ in 0..20 {
        let ran = Command::new(&host).output().unwrap();
        assert!(ran.status.success(), "{}{}", String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
        assert!(String::from_utf8_lossy(&ran.stdout).contains("life ok"));
    }
}

/// Replays `traces` against effects.dg: the exit code and what it printed.
fn replay(traces: &[&Path], extra: &[&str]) -> (i32, String) {
    let mut command = start::danger();
    command.args(["replay"]).arg(fixture("effects.dg"));
    for t in traces {
        command.arg("--trace").arg(t);
    }
    let out = command.args(extra).output().unwrap();
    (out.status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

#[test]
fn an_effect_runs_its_spec_action_in_the_model_and_the_host_in_the_library() {
    // The model: each answer the spec allows, a lost one too, which the variant mishandles.
    let test = start::danger().args(["test"]).arg(fixture("effects.dg")).arg("--brief").output().unwrap();
    assert!(test.status.success(), "{}", String::from_utf8_lossy(&test.stdout));
    if !have_cxx() {
        return;
    }
    let dir = scratch().join("effects");
    std::fs::create_dir_all(&dir).unwrap();
    let host = host_of("effects.dg", "effects.cpp", &dir);
    // The host's own trace of its effects holds against the spec: answers it gives, lost ones too.
    for mode in ["OK", "LOSE"] {
        let trace = dir.join(format!("{mode}.jsonl"));
        let _ = std::fs::remove_file(&trace);
        let ran = Command::new(&host).env(mode, "1").env("DANGER_EFFECT_TRACE", &trace).output().unwrap();
        assert!(ran.status.success(), "{}", String::from_utf8_lossy(&ran.stdout));
        let (code, said) = replay(&[&trace], &[]);
        assert_eq!(code, 0, "{mode}: {said}");
        assert!(said.contains("VERDICT PASS checked="), "{said}");
    }
    // A host that says it applied a change it did not make: replay finds where the spec disagrees.
    let trace = dir.join("LIE.jsonl");
    let _ = std::fs::remove_file(&trace);
    Command::new(&host).env("LIE", "1").env("DANGER_EFFECT_TRACE", &trace).output().unwrap();
    let (code, said) = replay(&[&trace], &[]);
    assert_eq!(code, 1, "{said}");
    assert!(said.contains("DIVERGED: line ") && said.contains("VERDICT FAIL first=") && said.contains("LIE.jsonl:"), "{said}");
    // Several files of one run, merged by a key: in order they hold, out of order they do not.
    let text = std::fs::read_to_string(dir.join("OK.jsonl")).unwrap();
    // An array result is written as a JSON array, and replayed as one (`keeper_vers`).
    assert!(text.contains("\"effect\":\"keeper_vers\",\"args\":[],\"result\":["), "{text}");
    // A tuple of eight words, which the replay above read back (`keeper_stat`).
    assert!(text.lines().any(|l| l.contains("\"effect\":\"keeper_stat\"") && l.split("\"result\":[").nth(1).is_some_and(|r| r.split(']').next().unwrap().split(',').count() == 8)), "{text}");
    let (mut a, mut b) = (String::from("{\"trace\":\"part\",\"start_seq\":1,\"part\":0,\"dropped\":false}\n"), String::from("{\"trace\":\"part\",\"start_seq\":1,\"part\":1,\"dropped\":false}\n"));
    for (k, line) in text.lines().take(400).enumerate() {
        let keyed = format!("{{\"seq\":{k},{}\n", &line[1..]);
        if k % 2 == 0 { a.push_str(&keyed) } else { b.push_str(&keyed) }
    }
    b.push_str("{\"effect\":\"keeper_get\",\"ar"); // torn by a crash of the writer
    let (fa, fb) = (dir.join("trace.1.0.jsonl"), dir.join("trace.1.1.jsonl"));
    std::fs::write(&fa, &a).unwrap();
    std::fs::write(&fb, &b).unwrap();
    let (code, said) = replay(&[&fb, &fa], &["--order", "seq"]);
    assert_eq!(code, 0, "{said}");
    assert!(said.contains("VERDICT PASS checked=400 unchecked=0"), "{said}");
    let (code, said) = replay(&[&fa, &fb], &[]);
    assert_eq!(code, 1, "{said}");
    assert!(said.contains("VERDICT FAIL first=") && said.contains("trace.1."), "{said}");
    // A writer that dropped the first parts: nothing is known of the spec until a `before`.
    std::fs::write(&fa, a.replacen("\"dropped\":false", "\"dropped\":true", 1)).unwrap();
    let (code, said) = replay(&[&fa], &[]);
    assert_eq!(code, 0, "{said}");
    assert!(said.contains("VERDICT PASS checked=0 unchecked=200"), "{said}");
}

#[test]
fn an_effect_is_called_as_a_statement_of_its_own() {
    let dir = scratch().join("misuse");
    std::fs::create_dir_all(&dir).unwrap();
    let text = std::fs::read_to_string(fixture("effects.dg")).unwrap();
    let bad = dir.join("misuse.dg");
    std::fs::write(&bad, text.replace("let code: u64 = keeper_multi(p as u64, v);", "let code: u64 = 1 + keeper_multi(p as u64, v);")).unwrap();
    let out = start::danger().args(["check"]).arg(&bad).arg("--brief").output().unwrap();
    assert_eq!(out.status.code(), Some(4));
    assert!(String::from_utf8_lossy(&out.stdout).contains("is called as a statement of its own"), "{}", String::from_utf8_lossy(&out.stdout));
}

/// The members of an archive that lack the BTI or the PAC note, read from `readelf -n`.
fn without_notes(archive: &Path) -> (usize, Vec<String>) {
    let out = Command::new("readelf").arg("-n").arg(archive).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let mut members: Vec<(String, bool)> = Vec::new();
    for line in String::from_utf8_lossy(&out.stdout).lines() {
        if let Some(name) = line.strip_prefix("File: ") {
            members.push((name.to_string(), false));
        } else if let Some(features) = line.trim().strip_prefix("Properties: AArch64 feature: ") {
            let has = |f: &str| features.split(',').any(|x| x.trim() == f);
            members.last_mut().unwrap().1 |= has("BTI") && has("PAC");
        }
    }
    (members.len(), members.into_iter().filter(|m| !m.1).map(|m| m.0).collect())
}

#[test]
fn a_library_for_aarch64_carries_bti_and_pac_in_every_object() {
    if !(cfg!(target_os = "linux") && cfg!(target_arch = "aarch64")) || Command::new("readelf").arg("--version").output().is_err() {
        eprintln!("not aarch64 Linux with readelf: the notes are not read");
        return;
    }
    let dir = scratch().join("notes");
    std::fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("liblife.a");
    let out = start::danger().args(["build"]).arg(fixture("life.dg")).arg("--lib").arg("-o").arg(&lib).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let (members, bare) = without_notes(&lib);
    assert!(members > 0, "readelf found no objects in {}", lib.display());
    assert!(bare.is_empty(), "{} of {members} objects lack BTI and PAC: {:?}", bare.len(), &bare[..bare.len().min(5)]);
    // The planted failure: the same build without protection, which this test tells apart.
    let plain = dir.join("libplain.a");
    let out = start::danger().args(["build"]).arg(fixture("life.dg")).arg("--lib").arg("-o").arg(&plain)
        .env("DANGER_BRANCH_PROTECTION", "off").output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let (_, bare) = without_notes(&plain);
    assert!(!bare.is_empty(), "an archive built without protection still reads as protected: the test checks nothing");
}

#[test]
fn a_library_for_musl_links_into_a_static_musl_host() {
    // Rust's own musl, from the nightly that builds the library's standard library.
    let sysroot = Command::new("rustup").args(["run", "nightly", "rustc", "--print", "sysroot"]).output();
    let Some(sysroot) = sysroot.ok().filter(|o| o.status.success()).map(|o| PathBuf::from(String::from_utf8_lossy(&o.stdout).trim())) else {
        eprintln!("no nightly rustc: the musl library is not built");
        return;
    };
    let triple = format!("{}-unknown-linux-musl", std::env::consts::ARCH);
    let musl = sysroot.join("lib/rustlib").join(&triple).join("lib/self-contained");
    if !cfg!(target_os = "linux") || !musl.join("libc.a").is_file() || Command::new("gcc").arg("--version").output().is_err() {
        eprintln!("no gcc or no {triple} target (rustup target add {triple} --toolchain nightly): the musl host is not linked");
        return;
    }
    let dir = scratch().join("musl");
    std::fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("liblife.a");
    let out = start::danger().args(["build"]).arg(fixture("life.dg")).args(["--lib", "--libc", "musl", "-o"]).arg(&lib).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    // Nothing that only glibc defines.
    let undefined = Command::new("nm").args(["-u", "--format=just-symbols"]).arg(&lib).output().unwrap();
    let undefined = String::from_utf8_lossy(&undefined.stdout);
    let glibc: Vec<&str> = undefined.lines().filter(|s| ["open64", "fstat64", "lseek64", "stat64", "mmap64", "__xstat64", "gnu_get_libc_version"].contains(s)).collect();
    assert!(glibc.is_empty(), "the musl archive needs glibc's {glibc:?}");
    if cfg!(target_arch = "aarch64") {
        let (_, bare) = without_notes(&lib);
        assert!(bare.is_empty(), "objects of the musl archive lack BTI and PAC: {:?}", &bare[..bare.len().min(5)]);
    }
    let object = dir.join("life_musl.o");
    let compiled = Command::new("gcc").args(["-c", "-O1", "-fno-stack-protector", "-fno-pie", "-U_FORTIFY_SOURCE", "-o"]).arg(&object).arg(fixture("life_musl.c")).output().unwrap();
    assert!(compiled.status.success(), "{}", String::from_utf8_lossy(&compiled.stderr));
    let host = dir.join("life_musl");
    let linked = Command::new("gcc")
        // A cancel unwinds, which libunwind does by `.eh_frame_hdr`, as clang and lld link it.
        .args(["-static", "-nostdlib", "-no-pie", "-Wl,--eh-frame-hdr", "-o"])
        .arg(&host)
        .args(["crt1.o", "crti.o", "crtbegin.o"].map(|o| musl.join(o)))
        .arg(&object)
        .arg(&lib)
        .args(["libunwind.a", "libc.a"].map(|a| musl.join(a)))
        .arg("-lgcc")
        .args(["crtend.o", "crtn.o"].map(|o| musl.join(o)))
        .output()
        .unwrap();
    assert!(linked.status.success(), "{}", String::from_utf8_lossy(&linked.stderr));
    let ran = Command::new(&host).output().unwrap();
    assert!(ran.status.success(), "exit {:?}: {}{}", ran.status.code(), String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
    assert!(String::from_utf8_lossy(&ran.stdout).contains("musl ok 600"));
}

#[test]
fn an_effect_binds_a_spec_wider_than_32_words() {
    let test = start::danger().args(["test"]).arg(fixture("big.dg")).arg("--brief").output().unwrap();
    assert!(test.status.success(), "{}", String::from_utf8_lossy(&test.stdout));
    if Command::new("cc").arg("--version").output().is_err() {
        return;
    }
    let dir = scratch().join("big");
    std::fs::create_dir_all(&dir).unwrap();
    let lib = dir.join("libbig.a");
    let out = start::danger().args(["build"]).arg(fixture("big.dg")).arg("--lib").arg("-o").arg(&lib).output().unwrap();
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let host = dir.join("big");
    let built = Command::new("cc").arg(fixture("big.c")).arg(&lib).args(["-lpthread", "-ldl", "-lm", "-o"]).arg(&host).output().unwrap();
    assert!(built.status.success(), "{}", String::from_utf8_lossy(&built.stderr));
    let trace = dir.join("big.jsonl");
    let _ = std::fs::remove_file(&trace);
    let ran = Command::new(&host).env("DANGER_EFFECT_TRACE", &trace).output().unwrap();
    assert!(ran.status.success(), "{}", String::from_utf8_lossy(&ran.stderr));
    let out = start::danger().args(["replay"]).arg(fixture("big.dg")).arg("--trace").arg(&trace).output().unwrap();
    let said = String::from_utf8_lossy(&out.stdout);
    assert!(out.status.success() && said.contains("VERDICT PASS checked=1 unchecked=0"), "{said}");
}

#[test]
fn a_choice_that_the_guard_fixes_is_computed_not_enumerated() {
    // Enumerated, `out in 0..u64::MAX` would never end: the check finishes because it is computed.
    let mut child = start::danger().args(["check"]).arg(fixture("pinned.dg")).arg("--brief").stdout(std::process::Stdio::piped()).spawn().unwrap();
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(240);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if std::time::Instant::now() > deadline {
            let _ = child.kill();
            panic!("checking pinned.dg did not finish: a fixed choice was enumerated");
        }
        std::thread::sleep(std::time::Duration::from_millis(100));
    };
    let mut said = String::new();
    std::io::Read::read_to_string(child.stdout.as_mut().unwrap(), &mut said).unwrap();
    assert!(status.success() && said.contains("\"outcome\":\"pass\""), "{said}");
}

#[test]
fn strings_structs_enums_and_results_cross_to_the_host_in_the_wire_form() {
    // The model: each answer the spec allows, of a type that is not a word; the variant misreads one.
    let test = start::danger().args(["test"]).arg(fixture("rich.dg")).arg("--brief").output().unwrap();
    assert!(test.status.success(), "{}", String::from_utf8_lossy(&test.stdout));
    let dir = scratch().join("rich");
    std::fs::create_dir_all(&dir).unwrap();
    // A value without a wire form is refused where the effect is declared.
    let text = std::fs::read_to_string(fixture("rich.dg")).unwrap();
    let bad = dir.join("borrowed.dg");
    std::fs::write(&bad, text.replace("effect cat_get(name: String)", "effect cat_get(name: &str)")).unwrap();
    let out = start::danger().args(["check"]).arg(&bad).arg("--brief").output().unwrap();
    assert_eq!(out.status.code(), Some(4), "{}", String::from_utf8_lossy(&out.stdout));
    let bad = dir.join("unknown.dg");
    std::fs::write(&bad, text.replace("struct Part { name: String, level: u32 }", "struct Part { name: String, level: u32, at: std::time::Instant }")).unwrap();
    let out = start::danger().args(["check"]).arg(&bad).arg("--brief").output().unwrap();
    let said = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    assert_eq!(out.status.code(), Some(4), "{said}");
    assert!(said.contains("which has no wire form"), "{said}");
    if !have_cxx() {
        return;
    }
    let host = host_of("rich.dg", "rich.cpp", &dir);
    let header = std::fs::read_to_string(dir.join("rich.h")).unwrap();
    assert!(header.contains("void cat_get(const std::uint8_t *name /* String in the wire form */, std::size_t name_len, danger_put put"), "{header}");
    // The host's answers, decoded from its bytes, hold against the spec, a busy one too; and the
    // trace writes each value as `danger replay` reads it.
    for mode in ["OK", "BUSY"] {
        let trace = dir.join(format!("{mode}.jsonl"));
        let _ = std::fs::remove_file(&trace);
        let ran = Command::new(&host).env(mode, "1").env("DANGER_EFFECT_TRACE", &trace).output().unwrap();
        assert!(ran.status.success(), "{mode}: {}{}", String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
        let out = start::danger().args(["replay"]).arg(fixture("rich.dg")).arg("--trace").arg(&trace).output().unwrap();
        let said = String::from_utf8_lossy(&out.stdout);
        assert_eq!(out.status.code(), Some(0), "{mode}: {said}");
        assert!(said.contains("VERDICT PASS checked=6 unchecked=0"), "{said}");
    }
    let text = std::fs::read_to_string(dir.join("OK.jsonl")).unwrap();
    assert!(text.contains(r#""effect":"cat_put","args":[{"name":"alpha","level":1}]"#), "{text}");
    assert!(text.contains(r#""result":{"Ok":{"name":"alpha","level":1}}"#), "{text}");
    // The two clients run at once, so either name may be the one that is there.
    assert!(["alpha", "beta"].iter().any(|name| text.contains(&format!(r#""result":["{name}""#))), "{text}");
    assert!(std::fs::read_to_string(dir.join("BUSY.jsonl")).unwrap().contains(r#""result":{"Err":{"Busy":"#));
    // A host that gives back a level it never kept: the program's assertion stops it, and replay
    // names the answer the spec does not allow.
    let trace = dir.join("LIE.jsonl");
    let _ = std::fs::remove_file(&trace);
    let ran = Command::new(&host).env("LIE", "1").env("DANGER_EFFECT_TRACE", &trace).output().unwrap();
    assert!(!ran.status.success());
    let out = start::danger().args(["replay"]).arg(fixture("rich.dg")).arg("--trace").arg(&trace).output().unwrap();
    let said = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(1), "{said}");
    // Whichever client asks first, the level it reads is 7 past the one it gave.
    assert!(said.contains(r#"is no answer `Catalog.get` allows"#) && (said.contains(r#""level": 8"#) || said.contains(r#""level": 9"#)), "{said}");
}

#[test]
fn a_host_calls_a_process_and_waits_for_its_reply_until_a_cancel() {
    let test = start::danger().args(["test"]).arg(fixture("calls.dg")).arg("--brief").output().unwrap();
    assert!(test.status.success(), "{}", String::from_utf8_lossy(&test.stdout));
    if !have_cxx() {
        return;
    }
    let dir = scratch().join("calls");
    std::fs::create_dir_all(&dir).unwrap();
    let host = host_of("calls.dg", "calls.cpp", &dir);
    // Replies that found the wrong caller, or a caller that a cancel left waiting, would fail a run.
    for _ in 0..10 {
        let ran = Command::new("timeout").arg("120").arg(&host).output().unwrap();
        assert!(ran.status.success(), "{}{}", String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
        assert!(String::from_utf8_lossy(&ran.stdout).contains("calls ok"));
    }
}

#[test]
fn a_host_calls_a_process_and_receives_a_wire_form_reply() {
    let test = start::danger().args(["test"]).arg(fixture("calls_wire.dg")).arg("--brief").output().unwrap();
    assert!(test.status.success(), "{}", String::from_utf8_lossy(&test.stdout));
    if !have_cxx() {
        return;
    }
    let dir = scratch().join("calls_wire");
    std::fs::create_dir_all(&dir).unwrap();
    let host = host_of("calls_wire.dg", "calls_wire.cpp", &dir);
    let ran = Command::new("timeout").arg("120").arg(&host).output().unwrap();
    assert!(ran.status.success(), "{}{}", String::from_utf8_lossy(&ran.stdout), String::from_utf8_lossy(&ran.stderr));
    assert!(String::from_utf8_lossy(&ran.stdout).contains("calls_wire ok"));
}

/// A library whose shared fn `cost` is checked at the model's bounds, and maybe tells the builds apart.
fn bounded_library(cost: &str) -> String {
    format!(
        "param HOSTED: bool = true;\nparam LIMIT: u64 = 1_000_000;\nmodel {{ HOSTED = false; LIMIT = 3; }}\n\
         #[native]\nfn get() -> u64 {{ 7 }}\n#[model]\nfn get() -> u64 {{ 2 }}\n\
         pub fn cost(x: u64) -> u64 {{ {cost} }}\n\
         shared total: u64 = 0;\nproc adder[i in 0..2] {{\n    fetch total += cost(get());\n}}\n"
    )
}

/// A shared fn runs in the checker and in the library under one name, so one that branches on
/// `HOSTED` or `MODEL` is refused. One that names a bound the model shrinks is built, reported, and
/// given a test to write at the production bound.
#[test]
fn a_library_refuses_a_shared_fn_that_tells_the_builds_apart() {
    let dir = scratch().join("alike");
    std::fs::create_dir_all(&dir).unwrap();
    let telling = dir.join("telling.dg");
    std::fs::write(&telling, bounded_library("if HOSTED { x } else { x + 1 }")).unwrap();
    let out = start::danger().args(["build"]).arg(&telling).arg("--lib").arg("-o").arg(dir.join("libtelling.a")).output().unwrap();
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success() && said.contains("the shared fn `cost` names HOSTED") && said.contains("`#[model]` fn and a `#[native]` fn"), "{said}");

    let bounded = dir.join("bounded.dg");
    std::fs::write(&bounded, bounded_library("x.min(LIMIT)")).unwrap();
    let out = start::danger().args(["build"]).arg(&bounded).arg("--lib").arg("-o").arg(dir.join("libbounded.a")).output().unwrap();
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{said}");
    assert!(said.contains("danger: 1 shared fns from the same text, 1 model-only, 1 native-only; 1 use bounds the model shrinks: cost"), "{said}");
    let tests = said.split("tests to write at the production bounds: ").nth(1).and_then(|l| l.lines().next()).unwrap_or_else(|| panic!("{said}"));
    let stub = std::fs::read_to_string(tests.trim()).unwrap();
    assert!(stub.contains("fn cost_at_production_bounds()") && stub.contains("LIMIT = 1_000_000 (checked at 3)"), "{stub}");
}
