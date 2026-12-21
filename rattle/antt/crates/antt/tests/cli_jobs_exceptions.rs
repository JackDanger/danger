// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! THE EXCEPTIONS to "what antt says of a library does not depend on `-j`" (docs/parallelism.md, "The
//! exceptions"), pinned AS THEY ARE: what `-j 1` says and what `-j 4` says. A change that cures one fails
//! its test here, and takes the exception out of the docs with the test. An exception that nobody knows
//! of has no test here: tests/schedule_oracle.rs and tests/walks_oracle.rs are to catch it (neither
//! sets `--arena-nodes`: whatever a term arena that fills does is under the first exception).
//!
//! One more case of the first, a run that a full arena ends at every `-j`, is pinned in
//! tests/cli_dir_cache.rs, `an_arena_that_fills_while_a_cached_module_loads_retires_no_artifact`.

mod common;

use std::path::{Path, PathBuf};

/// A project of one library `p` with these modules, written afresh under the temporary directory.
fn project(tag: &str, modules: &[(String, String)]) -> PathBuf {
    let root = std::env::temp_dir().join(format!("antt-exceptions-{tag}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&root);
    std::fs::create_dir_all(root.join("src")).expect("a directory");
    let file = r#"{ "name": "p" }"#;
    common::write(root.join(antt_elab::project::PROJECT_FILE), file).expect("written");
    for (module, text) in modules {
        common::write(root.join(format!("src/{module}.antt")), text).expect("written");
    }
    root
}

/// `antt check -j threads flags… root`: the exit status, and both streams, standard output first, less
/// the seconds.
fn check(
    root: &Path,
    cache: Option<&Path>,
    threads: usize,
    flags: &[&str],
) -> (Option<i32>, String) {
    let mut c = std::process::Command::new(common::antt_program());
    c.args(["check", "-j", &threads.to_string()]).args(flags);
    match cache {
        Some(dir) => c.env("ANTT_CACHE_DIR", dir),
        None => c.arg("--no-cache"),
    };
    let out = (c.arg(root).env_remove("ANTT_CACHE_DEBUG").output()).expect("antt runs");
    let (said, err) = (
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let lines: Vec<&str> = (said.lines().chain(err.lines()))
        .map(|l| l.rsplit_once(", in ").map_or(l, |(before, _)| before))
        .collect();
    (out.status.code(), lines.join("\n"))
}

/// The artifacts under `cache` go, the record packs stay.
fn leave_the_records_alone(cache: &Path) {
    let mut dirs = vec![cache.to_path_buf()];
    while let Some(d) = dirs.pop() {
        for e in std::fs::read_dir(&d).expect("a directory").flatten() {
            let p = e.path();
            if p.is_dir() {
                dirs.push(p);
            } else if !p.to_string_lossy().ends_with(".decls.oantt") {
                common::remove_file(p).expect("removed");
            }
        }
    }
}

/// The names that items keep (here: what the clauses call the argument after the one that they match on) all stay in the one session.
/// So under an arena set small `-j 4` is refused as `-j 1` is.
#[test]
fn a_small_arena_serves_four_threads_no_better_than_one() {
    let mut modules = vec![(
        "Two".to_string(),
        "pub data Two : Type 0 where\n  ff tt : Two\n".to_string(),
    )];
    for m in 0..18 {
        let mut text = "from p.Two use Two, ff, tt\n".to_string();
        for d in 0..60 {
            text += &format!(
                "\nabbrev g{d} : Two → Two → Two\ng{d} ff y{d}m{m} = y{d}m{m}\ng{d} tt z{d}m{m} = z{d}m{m}\n"
            );
        }
        modules.push((format!("M{m:02}"), text));
    }
    let root = project("arena", &modules);
    let small = ["--arena-nodes", "250000"];
    // (declarations are refused one by one, and the run goes to its end)
    let (alone, said) = check(&root, None, 1, &small);
    // (the arena is the run's room: `out-of-memory`, exit 3)
    assert_eq!(alone, Some(3), "{said}");
    assert!(
        said.contains(": ResourceLimit: ")
            && said.contains("term arena is full: its table of binder and field names has no room"),
        "{said}"
    );
    let (four, said) = check(&root, None, 4, &small);
    assert_eq!(four, Some(3), "{said}");
    let _ = std::fs::remove_dir_all(root);
}

/// Items' full names take no room in the arena, so a run that reads or writes the cache
/// needs no more of it for them than one that only elaborates. (It did, and that was
/// an exception, until the loader of an artifact's items stopped interning every string of the
/// file's table.)
#[test]
fn long_item_names_take_no_room_in_the_arena_however_a_module_comes_in() {
    let long = "ANameThatWouldTakeAGoodDealOfRoomInTheArenasTableOfNameBytes";
    let mut modules = vec![(
        "Two".to_string(),
        "pub data Two : Type 0 where\n  ff tt : Two\n".to_string(),
    )];
    for m in 0..12 {
        let mut text = format!("from p.Two use Two, ff\n\n{long}0 : Two\n{long}0 = ff\n");
        for d in 1..=60 {
            text += &format!("\nabbrev {long}{d} : Two\n{long}{d} = {long}{}\n", d - 1);
        }
        modules.push((format!("{long}{m:02}"), text));
    }
    let root = project("names", &modules);
    // (all of these pass at 65536, the least the command takes; before, they needed 0.07 million
    // without a cache at `-j 1`, 2.8 at `-j 4` and warm, 5.6 over an empty cache at `-j 1`)
    let small = ["--arena-nodes", "400000"];
    let cache = root.join("cache");
    for threads in [1, 4] {
        let (cold, said) = check(&root, None, threads, &small);
        assert_eq!(cold, Some(0), "without a cache, -j {threads}: {said}");
        let _ = std::fs::remove_dir_all(&cache);
        for state in ["an empty cache", "a warm cache"] {
            let (ended, said) = check(&root, Some(&cache), threads, &small);
            assert_eq!(ended, Some(0), "over {state}, -j {threads}: {said}");
        }
    }
    let _ = std::fs::remove_dir_all(root);
}

/// No exception: over a cache that has a module's records and not its artifact, the unchanged groups are installed on trust, on whichever thread. The clause on native
/// code says the same, there and without a cache.
#[test]
fn the_clause_on_native_code_is_the_same_on_threads() {
    let native = "from Prim.Native.Nat use ℕ, ◌+◌\n";
    let root = project(
        "ledger",
        &[
            (
                "N1".to_string(),
                format!(
                    "{native}\nabbrev sum : Id ℕ (2 + 3) 5\nsum = refl\n\nabbrev pub five : ℕ\nfive = 2 + 3\n"
                ),
            ),
            (
                "N2".to_string(),
                format!(
                    "{native}from p.N1 use five\n\nabbrev pub ten : Id ℕ (five + five) 10\nten = refl\n"
                ),
            ),
            // (`Z0` is ready when `N1` is, and `Z1` when `N2` is, so there is work side by side. Nothing uses `Z1`'s line, and no checked file says so.)
            (
                "Z0".to_string(),
                "data One : Type 0 where\n  one : One\n".to_string(),
            ),
            (
                "Z1".to_string(),
                "use p.N1\n\npub data One : Type 0 where\n  one : One\n".to_string(),
            ),
        ],
    );
    let flags = ["--allow-native-ext", "nat"];
    let said_at = |threads: usize| -> String {
        let cache = root.join(format!("cache-{threads}"));
        assert_eq!(check(&root, Some(&cache), 1, &flags).0, Some(0));
        leave_the_records_alone(&cache);
        let (status, said) = check(&root, Some(&cache), threads, &flags);
        assert_eq!(status, Some(0), "{said}");
        said
    };
    let (alone, on_threads) = (said_at(1), said_at(4));
    let none = "it answered in none of the checks by which this session admitted an item of this library or of what it reaches, and the items admitted on trust had no check in it";
    assert!(alone.contains(none), "{alone}");
    assert_eq!(alone, on_threads);
    let some =
        "it answered in the checks of 3 kernel item(s) of this library or of what it reaches";
    let [alone, on_threads] = [1, 4].map(|threads| check(&root, None, threads, &flags).1);
    assert!(alone.contains(some), "{alone}");
    assert_eq!(alone, on_threads);
    let _ = std::fs::remove_dir_all(root);
}

/// Nor for a file that is loaded whole: the note of `nf --shared` says on how many items taken on trust the answer rests.
#[test]
fn nfs_note_counts_the_same_items_on_threads() {
    let root = project(
        "note",
        &[
            (
                "A".to_string(),
                "pub data Two : Type 0 where\n  ff tt : Two\n\nabbrev pub a : Two\na = ff\n"
                    .to_string(),
            ),
            (
                "B".to_string(),
                "from p.A use Two, a\nuse p.Z\n\nabbrev pub b : Two\nb = a\n".to_string(),
            ),
            // (so that `A` gets a copy: it would get none with nothing else ready beside it)
            (
                "Z".to_string(),
                "data One : Type 0 where\n  one : One\n".to_string(),
            ),
        ],
    );
    // the note's number, and everything printed with the number cut out
    let said_at = |threads: usize| -> (usize, String) {
        let cache = root.join(format!("cache-{threads}"));
        assert_eq!(check(&root, Some(&cache), 1, &[]).0, Some(0));
        leave_the_records_alone(&cache);
        let mut c = std::process::Command::new(common::antt_program());
        c.args(["nf", "--shared", "-j", &threads.to_string()]);
        c.arg(root.join("src/B.antt")).arg("b");
        c.env("ANTT_CACHE_DIR", &cache)
            .env_remove("ANTT_CACHE_DEBUG");
        let out = c.output().expect("antt runs");
        let all = format!(
            "{:?}\n{}\n{}",
            out.status.code(),
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let (before, rest) = all.split_once("this answer rests on ").expect(&all);
        let (number, after) = rest
            .split_once(" kernel item(s) admitted on trust")
            .expect(&all);
        (number.parse().expect(&all), format!("{before}{after}"))
    };
    let ((alone, said), (on_threads, theirs)) = (said_at(1), said_at(4));
    assert!(alone == on_threads && alone > 0, "{on_threads}\n{said}");
    assert_eq!(said, theirs);
    let _ = std::fs::remove_dir_all(root);
}

/// `the_command_says_the_same` in tests/schedule_oracle.rs would pass if the command walked no module on another thread. The witness: the cache's debug line on the time of the
/// thread that chooses, printed only where it has.
#[test]
fn at_j4_four_modules_are_walked_side_by_side() {
    let beside = |n: usize| {
        (
            format!("M{n}"),
            "data One : Type 0 where\n  one : One\n".to_string(),
        )
    };
    let root = project("witness", &[beside(0), beside(1), beside(2), beside(3)]);
    let told = |threads: usize| -> usize {
        let mut c = std::process::Command::new(common::antt_program());
        c.args(["check", "-j", &threads.to_string()]).arg(&root);
        c.env("ANTT_CACHE_DIR", root.join(format!("cache-{threads}")));
        let out = c.env("ANTT_CACHE_DEBUG", "1").output().expect("antt runs");
        String::from_utf8_lossy(&out.stderr)
            .lines()
            .filter(|l| l.contains("the time of the thread that chooses"))
            .count()
    };
    assert_eq!((told(1), told(4)), (0, 1), "[needs a calm machine]");
    let _ = std::fs::remove_dir_all(root);
}
