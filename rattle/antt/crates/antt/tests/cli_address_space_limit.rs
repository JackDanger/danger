// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `antt` under an address-space limit (`ulimit -v`): when it cannot get the address space it
//! needs (the working thread's stack, a session's term arena) it says so and exits 3 (it could not tell), and the
//! language server answers with one diagnostic and serves on; it never panics. Linux only: the
//! limit is set through the shell's `ulimit -v`, which macOS does not honor.
#![cfg(target_os = "linux")]

mod common;

use std::process::Command;

fn root() -> String {
    concat!(env!("CARGO_MANIFEST_DIR"), "/../..").to_string()
}

/// `antt <args>` under `ulimit -v <kib>`: its exit code and what it wrote to stderr.
fn under_limit(kib: u64, args: &[&str]) -> (Option<i32>, String) {
    let unused = std::env::temp_dir().join("antt-cli-limit-no-cache");
    under_limit_in(kib, &unused, false, args)
}

/// [`under_limit`] with `cache` as the cache directory; `cache_debug` adds the cache's own
/// account of what it reused (`ANTT_CACHE_DEBUG`) to stderr.
fn under_limit_in(
    kib: u64,
    cache: &std::path::Path,
    cache_debug: bool,
    args: &[&str],
) -> (Option<i32>, String) {
    let quoted: Vec<String> = std::iter::once(common::antt_program())
        .chain(args.iter().copied())
        .map(|a| format!("'{}'", a.replace('\'', "'\\''")))
        .collect();
    let mut sh = Command::new("sh");
    sh.arg("-c")
        .arg(format!("ulimit -v {kib} && exec {}", quoted.join(" ")))
        // (printing a backtrace needs memory that the limit takes away)
        .env_remove("RUST_BACKTRACE")
        .env("ANTT_CACHE_DIR", cache);
    if cache_debug {
        sh.env("ANTT_CACHE_DEBUG", "1");
    }
    let out = sh.output().expect("sh runs");
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    // (a harness that itself runs under a hard limit below `kib` cannot raise it)
    assert!(
        !err.contains("ulimit:"),
        "the shell could not set ulimit -v {kib}: {err}"
    );
    (out.status.code(), err)
}

/// The checking pool is no larger than the limit has room for, whatever `-j` asks: each helper thread
/// reserves 1 GiB for its stack, and a pool that started helpers until the system refused one
/// left no address space for the heap (the process aborted, or a sound item was refused for want of
/// memory). `--timings` says how many helpers the pool may start.
#[test]
fn the_pool_is_no_larger_than_the_limit_has_room_for() {
    let file = format!("{}/fixtures/accept/core/Church.core.antt", root());
    for (gib, helpers) in [(4, 0), (8, 1), (16, 3)] {
        let (code, err) = under_limit(gib << 20, &["check", "--timings", "-j", "64", &file]);
        assert_eq!(code, Some(0), "{gib} GiB: {err}");
        assert!(
            err.contains(&format!(" of {helpers} helpers started)")),
            "{gib} GiB: {err}"
        );
    }
}

/// Stacks count whole against a limit on data too (`ulimit -d`): the pool goes by it, and so do the threads that walk modules, of which the system then refuses none.
#[test]
fn threads_go_by_a_limit_on_data_too() {
    let root = root();
    let check = |args: String| {
        let antt = common::antt_program();
        let line = format!("ulimit -d 10485760 && exec '{antt}' check --no-cache -j 64 {args}");
        let out = Command::new("sh").arg("-c").arg(line).output();
        let out = out.expect("sh runs");
        let err = String::from_utf8_lossy(&out.stderr).into_owned();
        assert_eq!(out.status.code(), Some(0), "{err}");
        err
    };
    let file = format!("--timings '{root}/fixtures/accept/core/Church.core.antt'");
    let err = check(file);
    assert!(err.contains(" of 2 helpers started)"), "{err}");
    let err = check(format!("'{root}/port/cubical'"));
    assert!(!err.contains("the system started only"), "{err}");
}

/// A limit smaller than the working thread's own 1 GiB stack: whatever else the process holds,
/// the thread cannot be started — said, with what to raise, and exit 3, on a surface file, a
/// core-format file and a project alike.
#[test]
fn no_room_for_the_working_thread_is_a_refusal_not_a_panic() {
    let root = root();
    for target in [
        format!("{root}/lib/src/Algebra.antt"),
        format!("{root}/fixtures/accept/core/Church.core.antt"),
        format!("{root}/lib"),
    ] {
        let (code, err) = under_limit(1_000_000, &["check", "--no-cache", &target]);
        assert_eq!(code, Some(3), "{target}: {err}");
        assert!(
            err.contains("antt: cannot start antt's working thread, which reserves 1 GiB")
                && err.contains("ulimit -v")
                && !err.contains("panicked"),
            "{target}: {err}"
        );
    }
}

/// The limit the working thread's refusal gives is enough for `antt check` and `antt info`. Under
/// 3 GiB `antt check` passes a small surface file; `antt info` analyzes it and a core-format file.
/// (This limit is the message's own figure, so it is fixed here, not measured as below.)
#[test]
fn the_limit_the_working_thread_refusal_gives_is_enough() {
    let root = root();
    let file = format!("{root}/lib/src/Algebra.antt");
    let (_, said) = under_limit(1_000_000, &["check", "--no-cache", &file]);
    assert!(
        said.contains(
            "a session's term arena as well (at most a quarter of the limit, or the size"
        ),
        "{said}"
    );
    // (the total counts mimalloc's start-up reservation)
    assert!(
        said.ends_with(
            "In all, a small file is checked, or analyzed by `antt info` or `antt lsp`, from a \
             limit of about 3 GiB (`ulimit -v 3145728`)\n"
        ),
        "{said}"
    );
    const GIB_IN_KIB: u64 = 1 << 20;
    let (code, err) = under_limit(3 * GIB_IN_KIB, &["check", "--no-cache", &file]);
    assert_eq!(code, Some(0), "check under 3 GiB: {err}");
    for file in [
        file.clone(),
        format!("{root}/fixtures/accept/core/Church.core.antt"),
    ] {
        let spec = format!("{file}:1:1");
        let (code, err) = under_limit(3 * GIB_IN_KIB, &["info", &spec, "--no-cache"]);
        assert_eq!(code, Some(0), "info of {file} under 3 GiB: {err}");
    }
}

/// A limit with room for the arena antt reserves and releases at start-up, but not for the
/// working thread's stack and the session's own arena together: the session's reservation is
/// refused with the same message as the first one's, and exit 3 — on a file, a core-format file
/// and a project.
/// The limit is found, not assumed (the process's own baseline differs by allocator and
/// machine): the smallest, in steps of 100 MB, at which the first reservation passes — a file
/// that does not exist is then the complaint — and 300 MB above it, well inside the 1 GiB the
/// thread's stack takes next.
#[test]
fn a_session_arena_refused_after_the_first_reservation_passed_is_a_refusal_not_a_panic() {
    const ARENA: &[&str] = &["--arena-nodes", "100000000"];
    let first_passes = |kib: u64| {
        let (code, err) = under_limit(kib, &[&["check"], ARENA, &["/nonexistent.antt"]].concat());
        // (a reservation refused: antt could not tell, 3; a file that is not there: called incorrectly, 2)
        let passed = err.contains("cannot read /nonexistent.antt");
        assert_eq!(code, Some(if passed { 2 } else { 3 }), "{err}");
        passed
    };
    let smallest = (24..=80)
        .map(|k| k * 100_000)
        .find(|&kib| first_passes(kib))
        .expect("a 3.6 GiB arena is reserved somewhere under an 8 GB limit");
    let root = root();
    for target in [
        format!("{root}/lib/src/Algebra.antt"),
        format!("{root}/fixtures/accept/core/Church.core.antt"),
        format!("{root}/lib"),
    ] {
        let (code, err) = under_limit(
            smallest + 300_000,
            &[&["check", "--no-cache"], ARENA, &[&target]].concat(),
        );
        assert_eq!(
            code,
            Some(3),
            "{target} under {}: {err}",
            smallest + 300_000
        );
        assert!(
            err.contains("cannot open a session's term arena (100000000 term nodes, ")
                && err.contains("--arena-nodes")
                && !err.contains("panicked"),
            "{target}: {err}"
        );
    }
}

/// A cache serves a run under a lower limit than its maker's, though that run's arena is smaller.
#[test]
fn a_cache_serves_a_run_under_a_lower_limit_than_its_makers() {
    let dir = std::env::temp_dir().join(format!("antt-limit-served-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join("src")).unwrap();
    let project = r#"{"name":"p"}"#;
    common::write(dir.join("antt-project.json"), project).unwrap();
    let two = "pub data Two : Type 0 where\n  ff tt : Two\n";
    common::write(dir.join("src/Two.antt"), two).unwrap();
    let check = |kib| {
        let args = ["check", "-j", "1", dir.to_str().unwrap()];
        under_limit_in(kib, &dir.join("cache"), true, &args)
    };
    assert_eq!(check(16_000_000).0, Some(0));
    std::fs::remove_file(dir.join("cache/judged")).expect("the run before has left it");
    let (code, err) = check(8_000_000);
    assert!(
        code == Some(0) && !err.contains("fit none of them"),
        "{err}"
    );
    assert!(err.contains("left unopened"), "{err}");
    // (a refusal that was worded under the lower limit is kept under it, and worded anew under the higher one, whose words serve both)
    common::write(dir.join("src/Bad.antt"), "abbrev y : Type 1\ny = nowhere\n").unwrap();
    let kept = [8, 8, 16, 8].map(|gb| !check(gb * 1_000_000).1.contains("Bad: elaborating"));
    assert_eq!(kept, [false, true, false, true]);
    let _ = std::fs::remove_dir_all(&dir);
}

/// A warm check fits in the address space the cold one did. `Bad` has a rejected declaration, so
/// it is never cached whole: a run without the record of what was judged elaborates it, and takes its admitted
/// declarations from the cache into the session's own table. The limit is measured: the smallest
/// the cold check finishes under, plus 100 MB.
#[test]
fn a_warm_check_that_installs_cache_records_fits_where_the_cold_check_did() {
    const ARENA: &[&str] = &["--arena-nodes", "1048576"];
    let dir = std::env::temp_dir().join(format!("antt-limit-warm-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    for (rel, text) in [
        ("antt-project.json", r#"{"name":"p"}"#),
        (
            "src/Two.antt",
            "pub data Two : Type 0 where\n  ff tt : Two\n",
        ),
        (
            "src/Bad.antt",
            "from p.Two use Two, ff, tt\n\nabbrev pub a : Two\na = ff\n\nabbrev pub b : Two\nb = tt\n\nabbrev pub y : Two\ny = nothing-of-that-name\n",
        ),
    ] {
        let p = dir.join(rel);
        std::fs::create_dir_all(p.parent().unwrap()).unwrap();
        common::write(p, text).unwrap();
    }
    let cache = dir.join("cache");
    let target = dir.to_str().unwrap();
    let check = |kib: u64, jobs: &str| {
        under_limit_in(
            kib,
            &cache,
            true,
            &[&["check", "-j", jobs], ARENA, &[target]].concat(),
        )
    };
    let verdict = "3 declaration(s) admitted, 1 not";
    let smallest = (11..=60)
        .map(|k| k * 100_000)
        .find(|&kib| {
            let _ = std::fs::remove_dir_all(&cache);
            let (code, err) = check(kib, "1");
            code == Some(1) && err.contains(verdict)
        })
        .expect("the cold check of a library of two modules and its root fits under a 6 GB limit");
    // (`-j 8` fits too: a helper thread, 1 GiB of stack, starts only for a bigger load than this)
    for jobs in ["1", "8"] {
        std::fs::remove_file(cache.join("judged")).expect("the run before has left it");
        let (code, err) = check(smallest + 100_000, jobs);
        assert_eq!(
            code,
            Some(1),
            "-j {jobs} under {}: {err}",
            smallest + 100_000
        );
        assert!(
            err.contains(verdict)
                && err.contains("Bad: 2 group(s) reused from records")
                && !err.contains("panicked"),
            "-j {jobs}: {err}"
        );
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// `antt <args>` under `ulimit -v <kib>` with `input` on its standard input: its exit code, and
/// what it wrote to stdout and to stderr.
fn under_limit_with_input(kib: u64, args: &[&str], input: &[u8]) -> (Option<i32>, String, String) {
    use std::io::Write;
    let quoted: Vec<String> = std::iter::once(common::antt_program())
        .chain(args.iter().copied())
        .map(|a| format!("'{}'", a.replace('\'', "'\\''")))
        .collect();
    let mut child = Command::new("sh")
        .arg("-c")
        .arg(format!("ulimit -v {kib} && exec {}", quoted.join(" ")))
        .env_remove("RUST_BACKTRACE")
        .env(
            "ANTT_CACHE_DIR",
            std::env::temp_dir().join("antt-cli-limit-no-cache"),
        )
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("sh runs");
    child
        .stdin
        .take()
        .expect("a piped stdin")
        .write_all(input)
        .expect("the input is written");
    let out = child.wait_with_output().expect("antt ends");
    let err = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(
        !err.contains("ulimit:"),
        "the shell could not set ulimit -v {kib}: {err}"
    );
    (
        out.status.code(),
        String::from_utf8_lossy(&out.stdout).into_owned(),
        err,
    )
}

/// With room for the working thread but not for the session it then opens, `antt info` and `antt
/// lsp` answer with one diagnostic saying so, on a surface file and a core-format file alike,
/// `antt info` exiting 3, and neither panics. The limit is measured: two 100 MB steps under the
/// smallest at which `antt info` analyzes the file (the thread needs several steps less).
#[test]
fn an_editor_session_refused_is_one_diagnostic_not_a_panic() {
    let root = root();
    // (the editor's surface document is a module too: a file that the root's `mod` line names)
    let dir = std::env::temp_dir().join(format!("antt-cli-limit-editor-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("a folder");
    common::scratch_project(&dir);
    common::write(dir.join("Refused.antt"), "x : Type 1\nx = Type 0\n").expect("a file");
    for (file, uri) in [
        (
            format!("{root}/lib/src/Algebra.antt"),
            format!("file://{}/Refused.antt", dir.display()),
        ),
        (
            format!("{root}/fixtures/accept/core/Church.core.antt"),
            "file:///tmp/Refused.core.antt".to_string(),
        ),
    ] {
        let spec = format!("{file}:1:1");
        let info = |kib: u64| under_limit_with_input(kib, &["info", &spec, "--no-cache"], b"");
        let said =
            "ResourceLimit: nothing in this file was checked: cannot open a session's term arena (";
        let smallest = (12..=90)
            .map(|k| k * 100_000)
            .find(|&kib| {
                let (code, out, _) = info(kib);
                code == Some(0) && !out.contains(said)
            })
            .expect("the file is analyzed somewhere under a 9 GB limit");
        let under = smallest - 200_000;
        let (code, out, err) = info(under);
        assert_eq!(code, Some(3), "{file} under {under}: {out}{err}");
        assert!(
            out.contains(said) && !err.contains("panicked"),
            "{file}: {out}{err}"
        );
        assert!(
            err.starts_with("antt: nothing in this file was checked: "),
            "{err}"
        );
        let (code, out, err) =
            under_limit_with_input(under, &["info", &spec, "--json", "--no-cache"], b"");
        assert_eq!(code, Some(3), "{file} --json under {under}: {out}{err}");
        assert!(
            out.contains(r#""refused":"nothing in this file was checked: "#),
            "{file}: {out}{err}"
        );
        // the other commands that only look say the same by their status (a core file has no blanks and no holes)
        let asks: &[&str] = match file.ends_with(".core.antt") {
            true => &["tokens"],
            false => &["tokens", "info"],
        };
        for ask in asks {
            let (code, out, err) = under_limit_with_input(under, &[ask, "--no-cache", &file], b"");
            assert_eq!(code, Some(3), "{ask} {file} under {under}: {out}{err}");
        }
        // the language server: open one document, ask about it twice, then leave
        let messages = [
            r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#
                .to_string(),
            r#"{"jsonrpc":"2.0","method":"initialized","params":{}}"#.to_string(),
            format!(
                r#"{{"jsonrpc":"2.0","method":"textDocument/didOpen","params":{{"textDocument":{{"uri":"{uri}","languageId":"antt","version":1,"text":"x : Type 1\nx = Type 0\n"}}}}}}"#
            ),
            format!(
                r#"{{"jsonrpc":"2.0","id":3,"method":"textDocument/hover","params":{{"textDocument":{{"uri":"{uri}"}},"position":{{"line":0,"character":0}}}}}}"#
            ),
            format!(
                r#"{{"jsonrpc":"2.0","id":4,"method":"textDocument/semanticTokens/full","params":{{"textDocument":{{"uri":"{uri}"}}}}}}"#
            ),
            r#"{"jsonrpc":"2.0","id":2,"method":"shutdown"}"#.to_string(),
            r#"{"jsonrpc":"2.0","method":"exit"}"#.to_string(),
        ];
        let input: String = messages
            .iter()
            .map(|m| format!("Content-Length: {}\r\n\r\n{m}", m.len()))
            .collect();
        let (code, out, err) = under_limit_with_input(under, &["lsp"], input.as_bytes());
        assert_eq!(code, Some(0), "{uri} under {under}: {out}{err}");
        assert!(
            out.contains("textDocument/publishDiagnostics")
                && out.contains(
                    "nothing in this file was checked: cannot open a session's term arena"
                )
                && !out.contains("\"error\"")
                && !out.contains("internal error")
                && !err.contains("panic"),
            "{uri}: {out}{err}"
        );
    }
}

/// Where memory is refused to code that cannot go on without it, Rust says how much was asked for and aborts. antt then
/// says in its own words that memory ran out, and exits 3: it is not killed by the abort's signal, which a shell shows
/// as 134. `antt info` of a file of 100,000 small definitions asks for tens of megabytes at a time. Which allocation
/// meets the limit moves with the limit and the build, so three limits are tried: under none may the process die of a
/// signal, and under one at least it must end in this way.
#[test]
fn memory_refused_to_code_that_cannot_go_on_is_exit_3_and_no_abort() {
    let dir = std::env::temp_dir().join(format!("antt-aslimit-many-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let text: String = (0..100_000)
        .map(|k| format!("d{k} : (x{k} : Type 0) → Type 1\nd{k} = λ x{k}. Type 0\n"))
        .collect();
    let file = dir.join("Many.antt");
    common::write(&file, text).unwrap();
    let file = file.to_str().unwrap().to_string();
    let mut ended_so = 0;
    for kib in [3_000_000, 3_250_000, 3_500_000] {
        let (code, err) = under_limit(kib, &["info", "--no-cache", &file]);
        assert!(code.is_some(), "under {kib} KiB: died of a signal: {err}");
        if err.contains("memory allocation of") {
            assert_eq!(code, Some(3), "under {kib} KiB: {err}");
            assert!(
                err.contains("antt: out of memory: the system refused this process more memory"),
                "under {kib} KiB: {err}"
            );
            ended_so += 1;
        }
    }
    assert!(
        ended_so > 0,
        "none of the limits that were tried made Rust abort on a refused allocation"
    );
    let _ = std::fs::remove_dir_all(&dir);
}

/// An abort with no refusal of memory before it is not dressed up as one: the process dies of the signal, as ever.
/// (Here the signal comes from outside, to a language server that waits for its second message.)
#[test]
fn an_abort_for_anything_else_is_still_death_by_the_signal() {
    use std::io::{BufRead, Write};
    use std::os::unix::process::ExitStatusExt;
    // (no core file: the shell sets that and becomes the server, so the pid is the server's)
    let mut server = Command::new("sh")
        .args(["-c", "ulimit -c 0 && exec \"$0\" lsp --stdio"])
        .arg(common::antt_program())
        .stdin(std::process::Stdio::piped())
        .stdout(std::process::Stdio::piped())
        .stderr(std::process::Stdio::piped())
        .spawn()
        .expect("antt lsp starts");
    // once it has answered a message, `main` has long set its handler
    let hello = r#"{"jsonrpc":"2.0","id":1,"method":"initialize","params":{"capabilities":{}}}"#;
    let mut to_it = server.stdin.take().expect("piped");
    write!(to_it, "Content-Length: {}\r\n\r\n{hello}", hello.len()).expect("written");
    to_it.flush().expect("sent");
    // (the reader is kept until the server has ended: the rest of its answer must find the pipe open)
    let mut from_it = std::io::BufReader::new(server.stdout.take().expect("piped"));
    let mut answer = String::new();
    from_it.read_line(&mut answer).expect("an answer");
    assert!(answer.starts_with("Content-Length:"), "{answer}");
    let sent = Command::new("kill")
        .args(["-ABRT", &server.id().to_string()])
        .status()
        .expect("kill runs");
    assert!(sent.success());
    // (a server that survived the signal would wait for its next message for ever)
    let patience = std::time::Instant::now() + std::time::Duration::from_secs(30);
    while server.try_wait().expect("it can be waited for").is_none() {
        if std::time::Instant::now() > patience {
            let _ = server.kill();
            panic!("the server survived SIGABRT");
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
    let ended = server.wait_with_output().expect("it has ended");
    let err = String::from_utf8_lossy(&ended.stderr);
    assert_eq!(
        (ended.status.code(), ended.status.signal()),
        (None, Some(6)),
        "{err}"
    );
    assert!(!err.contains("out of memory"), "{err}");
}

/// A comparison whose stack of pending judgments outgrows the address-space limit is refused at
/// its declaration with "could not allocate more memory", exit 3, never aborted by the allocator:
/// the conversion machine's vectors grow by `store::table::push_doubling`. The program compares
/// two unary numerals of about four million constructors, which differ at the far end. Which
/// allocation meets the limit first moves with the limit, so three limits are tried (each one
/// aborted when `pending` grew by `Vec::push`); with room to spare the comparison finishes and
/// the declaration is an ordinary mismatch, exit 1. In between, the kernel's comparison finishes and the elaborator's, which is made
/// afterward for the refusal's words, meets the limit: then the kernel's refusal stands, exit 1, and a note quotes the limit.
#[test]
fn a_comparison_too_large_for_the_limit_is_refused_not_aborted() {
    let dir = std::env::temp_dir().join(format!("antt-aslimit-conv-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    common::scratch_project(&dir);
    let nest = |depth: usize| format!("{}suc zero{}", "dbl (".repeat(depth), ")".repeat(depth));
    let text = format!(
        "data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev dbl : ℕ → ℕ\ndbl zero = zero\n\
         dbl (suc n) = suc (suc (dbl n))\n\nabbrev big : ℕ\nbig = {}\n\ndata P : ℕ → Type 0 where\n  \
         mk : (n : ℕ) → P n\n\nabbrev have : P big\nhave = mk big\n\nabbrev bad : P (suc big)\nbad = have\n",
        nest(22)
    );
    let file = dir.join("Big.antt");
    common::write(&file, text).unwrap();
    let file = file.to_str().unwrap().to_string();
    let (mut refused, mut reported) = (0, 0);
    for kib in [3_000_000, 4_000_000, 6_500_000] {
        let (code, out, err) = under_limit_with_input(
            kib,
            &["check", "--no-cache", "--step-limit", "2000000000", &file],
            b"",
        );
        let shown = format!("{out}{err}");
        assert!(
            matches!(code, Some(1 | 3)) && !shown.contains("memory allocation of"),
            "under {kib} KiB: {code:?} {shown}"
        );
        if shown.contains("bad") && shown.contains("could not allocate more memory") {
            // (the machine's memory is the run's room: no rejection, unless the kernel had refused already)
            let kernels = shown.contains("the kernel refused this declaration");
            let expected = if kernels { 1 } else { 3 };
            assert_eq!(code, Some(expected), "under {kib} KiB: {shown}");
            refused += 1;
        }
        // the refusal says the steps that its task had taken
        let (_, out, _) = under_limit_with_input(
            kib,
            &["report", "--no-cache", "--step-limit", "2000000000", &file],
            b"",
        );
        let report: serde_json::Value = serde_json::from_str(&out).unwrap_or_default();
        let decls = report["declarations"]
            .as_array()
            .cloned()
            .unwrap_or_default();
        for bad in decls.iter().filter(|d| d["errors"][0]["limit"] == "memory") {
            let taken = |task: &str| bad["steps"][task].as_u64().unwrap_or(0);
            assert!(
                taken("elaboration") + taken("kernel") > 500_000,
                "under {kib} KiB: {}",
                bad["steps"]
            );
            reported += 1;
        }
    }
    // (with the allocator's start-up reservation a run meets the limit in all three)
    assert!(refused > 0, "no run met the memory refusal");
    assert!(reported > 0, "no report had the memory refusal");
    let _ = std::fs::remove_dir_all(&dir);
}

/// A thread to fetch with takes room from the heap, so under a limit fetching ahead starts none that the limit has no room for, and says nothing of it.
#[test]
fn fetching_ahead_starts_no_thread_that_the_limit_has_no_room_for() {
    let dir = std::env::temp_dir().join(format!("antt-limit-fetch-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    let lib = format!("{}/lib", root());
    let (code, err) = under_limit_in(4 << 20, &dir, false, &["check", "-j", "8", &lib]);
    assert_eq!(code, Some(0), "{err}");
    assert!(!err.contains("the system started only"), "{err}");
    let _ = std::fs::remove_dir_all(&dir);
}
