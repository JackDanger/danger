//! A program that runs out of stack or memory says so itself, on every back end and target.
//!
//! It needs a Rattle toolchain, and clang and lld for `llvm`, so it runs only when asked:
//! `cargo test --release --test out_of_stack -- --ignored`. `BACKENDS` limits it to some of
//! `rattle`, `rattle-o3` and `llvm`, and `TARGETS` to some of `x86-64` and `aarch64`.
#![cfg(target_os = "linux")]

#[path = "support/backends.rs"]
mod backends;
#[path = "support/start.rs"]
mod start;

use std::fs;
use std::os::unix::process::ExitStatusExt;

const PROGRAM: &str = r#"use std::hint::black_box;

fn deep(n: u64) -> u64 {
    let pad = [n; 32];
    if n == u64::MAX {
        return 0;
    }
    black_box(&pad);
    deep(n + 1) + pad[(n % 32) as usize]
}

fn wide(n: u64) -> u64 {
    let pad = [n; 9000];
    if n == u64::MAX {
        return 0;
    }
    black_box(&pad);
    wide(n + 1) + pad[(n % 32) as usize]
}

fn main() {
    match std::env::args().nth(1).unwrap().as_str() {
        "deep" => println!("{}", deep(0)),
        "wide" => println!("{}", wide(0)),
        "thread" => println!("{}", std::thread::spawn(|| deep(0)).join().unwrap()),
        "heap" => println!("{}", Vec::<u8>::with_capacity(1 << 60).capacity()),
        "panic" => panic!("on purpose"),
        _ => println!("done"),
    }
}
"#;

const STACK: &str = "the program ran out of stack. Look for recursion that does not end";
const MEMORY: &str = "the program ran out of memory, or used a type that is too large";

const SIGILL: i32 = 4;
const SIGTRAP: i32 = 5;

#[test]
#[ignore = "needs a Rattle toolchain"]
fn the_runtime_names_what_ran_out() {
    let root = std::env::temp_dir().join(format!("danger-out-of-stack-{}", std::process::id()));
    fs::create_dir_all(&root).unwrap();
    let source = root.join("empty.rs");
    fs::write(&source, PROGRAM).unwrap();
    for backend in backends::chosen("BACKENDS", &["rattle", "rattle-o3", "llvm"]) {
        for target in backends::chosen("TARGETS", &["x86-64", "aarch64"]) {
            let program = root.join(format!("{backend}-{target}"));
            let built = start::with_toolchain()
                .env("DANGER_NO_DAEMON", "1")
                .args(["build", "--unproved", "--backend", backend, "--target", target, "-o"])
                .args([&program, &source])
                .output()
                .unwrap();
            assert!(built.status.success(), "{backend} {target}: {}", String::from_utf8_lossy(&built.stderr));
            for (case, signal, says) in [
                ("deep", Some(SIGTRAP), STACK),
                ("wide", Some(SIGTRAP), STACK),
                ("thread", Some(SIGTRAP), STACK),
                ("heap", Some(SIGTRAP), MEMORY),
                ("panic", Some(SIGILL), "on purpose"),
                ("none", None, ""),
            ] {
                let ended = backends::start(&program, target).arg(case).output().unwrap();
                let printed = String::from_utf8_lossy(&ended.stderr);
                assert_eq!(ended.status.signal(), signal, "{backend} {target} {case}: {printed}");
                assert!(printed.contains(says), "{backend} {target} {case}: {printed}");
                assert_eq!(printed.contains("ran out of"), signal == Some(SIGTRAP), "{backend} {target} {case}: {printed}");
            }
        }
    }
    fs::remove_dir_all(root).unwrap();
}
