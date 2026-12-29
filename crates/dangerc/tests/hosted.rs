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
    assert!(said.contains("DIVERGED: line ") && said.contains("VERDICT FAIL first=line "), "{said}");
    // Several files of one run, merged by a key: in order they hold, out of order they do not.
    let text = std::fs::read_to_string(dir.join("OK.jsonl")).unwrap();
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
