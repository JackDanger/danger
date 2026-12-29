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
