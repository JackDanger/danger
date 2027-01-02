//! A program that asks for unwinding ends as rustc's build of it does, on every back end.
//!
//! Each `unwind_*.rs` of the LLVM back end's programs is built with rustc and with each back end, and
//! prints the same and exits with the same status. A file `NAME.status` beside a program says that it
//! aborts on purpose, as `docs/unwinding.md` lists, and holds its status: then every back end has to
//! stop there, and to print until there what rustc's build prints.
//!
//! It needs a Rattle toolchain, and clang and lld for `llvm`, so it runs only when asked:
//! `cargo test --release --test unwinding -- --ignored --nocapture`. `BACKENDS` limits it to some of
//! `rattle`, `fast`, `rattle-o3` and `llvm`, `TARGETS` to some of `x86-64` and `aarch64`, and `PROGRAMS`
//! to some of the programs.
#![cfg(target_os = "linux")]

#[path = "support/backends.rs"]
mod backends;
#[path = "support/start.rs"]
mod start;

use std::fs;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};

const ATTRIBUTE: &str = "#![panic(unwind)]";
const STOPPED: &str = "fatal runtime error: the panic reached a function that it can't unwind through, aborting";
const TIMED_OUT: i32 = 124;
const BACKENDS: [&str; 4] = ["rattle", "fast", "rattle-o3", "llvm"];
const TARGETS: [&str; 2] = ["x86-64", "aarch64"];

/// The status that a shell gives a program that ended so.
fn status(ended: &Output) -> i32 {
    ended.status.code().unwrap_or_else(|| 128 + ended.status.signal().unwrap())
}

fn run(program: &Command) -> Output {
    Command::new("timeout").arg("60").arg(program.get_program()).args(program.get_args()).output().unwrap()
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// What is wrong with how `ended` went, where rustc's build went as `wanted`.
fn differs(wanted: &Output, stated: Option<i32>, ended: &Output) -> Option<String> {
    let (wanted_status, prints) = match stated {
        Some(stated) => (stated, wanted.stdout.starts_with(&ended.stdout) && text(&ended.stderr).contains(STOPPED)),
        None => (status(wanted), ended.stdout == wanted.stdout),
    };
    let found = status(ended);
    if found == wanted_status && prints {
        return None;
    }
    let late = if found == TIMED_OUT { " (out of time)" } else { "" };
    Some(format!(
        "status {found}{late}, expected {wanted_status}\n--- rustc's output\n{}--- its output\n{}--- its errors\n{}---",
        text(&wanted.stdout),
        text(&ended.stdout),
        text(&ended.stderr)
    ))
}

/// The programs by name, with the status that the file beside one states.
fn programs() -> Vec<(String, String, Option<i32>)> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../rattle/rattle/tools/mir-llvm/tests/programs");
    let mut found: Vec<PathBuf> = fs::read_dir(dir).unwrap().map(|entry| entry.unwrap().path()).collect();
    found.sort();
    let named = found.into_iter().filter_map(|path| {
        let name = path.file_name()?.to_str()?.strip_suffix(".rs")?.to_string();
        let stated = fs::read_to_string(path.with_extension("status")).ok().map(|it| it.trim().parse().unwrap());
        name.starts_with("unwind_").then(|| (name, fs::read_to_string(&path).unwrap(), stated))
    });
    let all: Vec<_> = named.collect();
    let wanted = backends::chosen("PROGRAMS", &all.iter().map(|(name, ..)| name.as_str()).collect::<Vec<_>>())
        .into_iter()
        .map(str::to_string)
        .collect::<Vec<_>>();
    all.into_iter().filter(|(name, ..)| wanted.contains(name)).collect()
}

/// How rustc's build of the program ends.
fn reference(root: &Path, text: &str) -> Output {
    let (source, program) = (root.join("reference.rs"), root.join("reference"));
    fs::write(&source, text).unwrap();
    let built = Command::new("rustc").args(["--edition", "2021", "-Awarnings", "-o"]).args([&program, &source]).output().unwrap();
    assert!(built.status.success(), "rustc: {}", String::from_utf8_lossy(&built.stderr));
    run(&Command::new(program))
}

/// Builds `source` as `backend` does. `fast` is the development compiler that stays and builds
/// each next program as an edit of the last, and `rattle` is a run of it for each.
fn build(source: &Path, program: &Path, backend: &str, target: &str) -> Result<(), String> {
    let mut danger = start::with_toolchain();
    danger.env("DANGER_DAEMON_IDLE_SECS", "60");
    if backend == "fast" {
        danger.arg("fast");
    } else {
        danger.env("DANGER_NO_DAEMON", "1").args(["build", "--unproved", "--backend", backend]);
    }
    let built = danger.args(["--target", target, "-o"]).args([program, source]).output().unwrap();
    if built.status.success() { Ok(()) } else { Err(String::from_utf8_lossy(&built.stderr).into_owned()) }
}

/// A folder of this process's.
fn folder(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!("danger-{name}-{}", std::process::id()));
    fs::create_dir_all(&root).unwrap();
    root
}

/// Builds `source`, runs it, and tells what is wrong, if anything.
fn compare(name: &str, source: &Path, backend: &str, target: &str, wanted: &Output, stated: Option<i32>) -> Option<String> {
    let program = source.with_file_name("program");
    let wrong = match build(source, &program, backend, target) {
        Ok(()) => differs(wanted, stated, &run(&backends::start(&program, target))),
        Err(says) => Some(format!("no build\n{says}")),
    };
    println!("{name:28} {backend:10} {target:8} {}", wrong.as_deref().map_or("same", |it| it.lines().next().unwrap()));
    wrong.map(|it| format!("{name} {backend} {target}: {it}"))
}

#[test]
#[ignore = "needs a Rattle toolchain"]
fn a_panic_unwinds_alike_on_every_back_end() {
    let root = folder("unwinding");
    let programs = programs();
    assert!(!programs.is_empty());
    let mut failures = Vec::new();
    for (name, text, stated) in &programs {
        let plain = text.strip_prefix(ATTRIBUTE).expect("the program asks for unwinding in its first line");
        let wanted = reference(&root, plain);
        for backend in backends::chosen("BACKENDS", &BACKENDS) {
            for target in backends::chosen("TARGETS", &TARGETS) {
                let dir = root.join(format!("{backend}-{target}"));
                fs::create_dir_all(&dir).unwrap();
                let source = dir.join("program.rs");
                fs::write(&source, text).unwrap();
                failures.extend(compare(name, &source, backend, target, &wanted, *stated));
            }
        }
    }
    fs::remove_dir_all(root).unwrap();
    assert!(failures.is_empty(), "{} builds differ:\n{}", failures.len(), failures.join("\n"));
}
