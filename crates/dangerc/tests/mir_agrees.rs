//! Compares the MIR explorer with an exhaustive run of random programs that has every moment a claim
//! speaks of. It needs a Rattle toolchain, so it runs only when asked:
//! `DANGER_TOOLCHAIN=.. cargo test --release --test mir_agrees -- --ignored`.
#[path = "support/start.rs"]
mod start;
#[path = "support/messages.rs"]
#[allow(dead_code)]
mod messages;
#[path = "support/orders.rs"]
mod orders;
#[path = "support/programs.rs"]
#[allow(dead_code)]
mod programs;
#[path = "support/regions.rs"]
#[allow(dead_code)]
mod regions;

use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |v| v.parse().unwrap())
}

/// What the random programs are about.
const KINDS: [&str; 4] = ["regions", "messages", "liveness and specs", "acquire and release"];

/// The exit code and the output of a check that explores a bounded number of states.
fn checked(file: &Path, target: &Path, explorer: &str, mode: &[&str]) -> (Option<i32>, String) {
    let out = start::with_toolchain()
        .env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .env("DANGER_TARGET_DIR", target)
        .args(["check", "--explorer", explorer, "--max-states", &setting("DANGER_MIR_STATES", 60_000).to_string()])
        .args(mode)
        .arg(file)
        .output()
        .unwrap();
    (out.status.code(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

/// A program for this seed, whether some run of it fails, and what such a run needs. Nothing where the run is
/// too long. One in four of those with messages fails only because a mailbox loses or repeats them. `kind` is a
/// place in `KINDS`.
fn chosen(kind: usize, seed: u64) -> Option<(String, bool, String)> {
    let mut rng = programs::Rng::new(seed);
    if kind > 1 {
        let (program, fails) = (0..50).find_map(|_| orders::Program::random(&mut rng, 1_500).filter(|(p, _)| p.is_weak() == (kind == 3)))?;
        return Some((program.source(), fails, program.kind().to_owned()));
    }
    let (source, fails, needs) = if kind == 0 {
        let program = regions::Program::borrowing(&mut rng);
        let seen = program.run(true, 1_000)?;
        (program.source(), seen.panic || seen.deadlock || seen.broken.contains(&true), "no message".to_owned())
    } else {
        let fails = |program: &messages::Program| match program.run(1_000) {
            messages::Outcome::Unfinished => None,
            messages::Outcome::Broken => Some(true),
            messages::Outcome::Holds { stopped } => Some(stopped),
        };
        if seed.is_multiple_of(2) {
            let only_by_network = |p: &messages::Program| fails(p) == Some(true) && fails(&p.delivered()) == Some(false);
            let program = (0..200).map(|_| messages::Program::borrowing(&mut rng, true)).find(only_by_network)?;
            return Some((program.source(), true, program.needs()));
        }
        let program = messages::Program::borrowing(&mut rng, false);
        (program.source(), fails(&program)?, program.needs())
    };
    Some((source, fails, needs))
}

/// The comparisons of one kind of program in one mode, by how they ended.
#[derive(Default, Debug)]
struct Tally {
    found: AtomicU64,
    passed: AtomicU64,
    cut_short: AtomicU64,
    refused: AtomicU64,
    /// Failures that no run has.
    invented: AtomicU64,
}

#[test]
#[ignore = "needs a Rattle toolchain"]
fn the_mir_explorer_sees_every_moment_that_a_claim_speaks_of() {
    let count = setting("DANGER_MIR_PROGRAMS", 120);
    let first = setting("DANGER_SOUNDNESS_SEED", 1);
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("mir_agrees");
    std::fs::create_dir_all(&folder).unwrap();
    let named: Option<Vec<u64>> = std::env::var("DANGER_MIR_SEEDS").ok().map(|s| s.split(',').map(|s| s.trim().parse().unwrap()).collect());
    let seeds = named.unwrap_or_else(|| (first..first + count).collect());
    let next = AtomicU64::new(0);
    let tallies: [[Tally; 2]; 4] = Default::default();
    let explorer = std::env::var("DANGER_COMPARED").unwrap_or_else(|_| "mir".to_owned());
    let kinds: Vec<usize> = std::env::var("DANGER_MIR_KINDS").map_or_else(|_| (0..4).collect(), |s| s.split(',').map(|s| s.parse().unwrap()).collect());
    let (wrong, refusals) = (std::sync::Mutex::new(Vec::new()), std::sync::Mutex::new(std::collections::BTreeMap::new()));
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| while let Some(&seed) = seeds.get(next.fetch_add(1, Ordering::Relaxed) as usize) {
                let kind = kinds[seed as usize % kinds.len()];
                let Some((source, fails, needs)) = chosen(kind, seed / kinds.len() as u64) else { continue };
                let file = folder.join(format!("m{seed}.dg"));
                std::fs::write(&file, &source).unwrap();
                for (mode, tally) in [&[][..], &["--fine"]].iter().zip(&tallies[kind]) {
                    let (code, text) = checked(&file, &folder.join("cache"), &explorer, mode);
                    let ended = if text.contains("RESULT: FAIL") && code != Some(0) {
                        if fails { &tally.found } else { &tally.invented }
                    } else if text.contains("No failure was found, but") || text.contains("RESULT: PASS") && code == Some(0) {
                        &tally.passed
                    } else if text.contains("RESULT: INCOMPLETE") {
                        &tally.cut_short
                    } else {
                        let why = text.lines().find(|l| l.contains("error:")).unwrap_or(&text).to_owned();
                        *refusals.lock().unwrap().entry(why).or_insert(0) += 1;
                        &tally.refused
                    };
                    ended.fetch_add(1, Ordering::Relaxed);
                    if fails && std::ptr::eq(ended, &tally.passed) || std::ptr::eq(ended, &tally.invented) {
                        wrong.lock().unwrap().push(format!("seed {seed} {mode:?}: {}\n{source}", if fails { format!("a run breaks it, by {needs}") } else { format!("no run breaks it, by {needs}") }));
                    }
                }
            });
        }
    });
    let wrong = wrong.into_inner().unwrap();
    for (kind, [coarse, fine]) in KINDS.iter().zip(&tallies) {
        println!("{explorer}, {kind}, coarse: {coarse:?}\n{explorer}, {kind}, fine: {fine:?}");
    }
    println!("refusals: {:#?}", refusals.into_inner().unwrap());
    assert!(wrong.is_empty(), "{} disagree\n{}", wrong.len(), wrong.join("\n"));
    let sum = |of: fn(&Tally) -> &AtomicU64| tallies.iter().flatten().map(|t| of(t).load(Ordering::Relaxed)).sum::<u64>();
    assert!(sum(|t| &t.found) > 0 && sum(|t| &t.passed) > 0, "too few to mean anything");
}

/// Whether both explorers in both modes say that `c` is broken in just the models that are said to fail.
fn answers(name: &str, models: &[(String, bool)]) {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&folder).unwrap();
    for (n, (source, fails)) in models.iter().enumerate() {
        let file = folder.join(format!("a{n}.dg"));
        std::fs::write(&file, source).unwrap();
        for explorer in ["local", "mir"] {
            for mode in [&[][..], &["--fine"]] {
                let (_, text) = checked(&file, &folder.join("cache"), explorer, mode);
                let broken = text.lines().any(|l| l.split_whitespace().take(2).eq(["BROKEN", "c"]));
                assert!(broken == *fails && (*fails || text.contains("RESULT: PASS")), "{explorer} {mode:?}\n{source}{text}");
            }
        }
    }
}

#[test]
#[ignore = "needs a Rattle toolchain"]
fn no_claim_is_judged_at_a_choose_or_at_what_a_held_lock_guards() {
    let model = |(body, fails): (&str, bool)| {
        let source = format!("use std::sync::Mutex;\nshared m: Mutex<u8> = 0;\nshared x: u8 = 0;\naux g: u8 = 0;\nproc p {{\n    let mut a: u8 = 0;\n    {body}\n}}\ninvariant c: g != 1;\n");
        (source, fails)
    };
    let bodies = [
        ("lock v = m { aux { g = 1; } a = choose(0..2); aux { g = 2; } }", false),
        ("store x = 1; aux { g = 1; } a = choose(0..2); aux { g = 2; }", false),
        ("lock v = m { aux { g = 1; } *v = 2; a = *v; aux { g = 2; } }", false),
        ("lock v = m { aux { g = 1; } a = choose(0..2); store x = 1; aux { g = 2; } }", true),
        ("lock v = m { aux { g = 1; } a = choose(0..2); } aux { g = 2; }", true),
    ];
    answers("mir_local", &bodies.map(model));
}

#[test]
#[ignore = "needs a Rattle toolchain"]
fn a_claim_is_judged_between_a_release_and_the_change_of_a_local_behind_it() {
    let set = |n: u8| format!("{{ let v: u8 = {n}; let r = &mut a; *r = v; }}");
    let model = |(body, fails): (String, bool)| {
        let source = format!("use std::sync::Mutex;\nshared m: Mutex<u8> = 0;\nshared y: u8 = 0;\nproc p {{\n    let mut a: u8 = 0;\n    let mut b: u8 = 0;\n    {body}\n}}\ninvariant c: p[0].a != 2;\n");
        (source, fails)
    };
    let bodies = [
        ("lock v = m { a = 2; } a = 0;".to_owned(), true),
        (format!("lock v = m {{ {} }} {}", set(2), set(0)), true),
        ("lock v = m { a = 2; } b = 1; (a, b) = (0, b);".to_owned(), true),
        ("lock v = m { b = 1; } a = 2; store y = 1; a = 0;".to_owned(), true),
        (format!("lock v = m {{ b = 1; }} {} store y = 1; a = 0;", set(2)), true),
        ("store y = 1; a = 2; a = 0;".to_owned(), false),
        ("lock v = m { a = 2; a = 0; }".to_owned(), false),
    ];
    answers("mir_release", &bodies.map(model));
}

#[test]
#[ignore = "needs a Rattle toolchain"]
fn one_run_of_the_mir_explorer_finds_every_claim_that_breaks() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("mir_failures");
    std::fs::create_dir_all(&folder).unwrap();
    let file = folder.join("several.dg");
    let source = "shared x: u8 = 0;\nproc p[i in 0..2] { store x = 1; store x = 2; let v: u8 = load x; assert!(v != 1); }\n\
                  invariant one: x != 1;\ninvariant two: x != 2;\ninvariant holds: x <= 2;\n";
    std::fs::write(&file, source).unwrap();
    let (code, text) = checked(&file, &folder.join("cache"), "mir", &[]);
    assert_eq!(code, Some(1), "{text}");
    let says = |claim: &str, word: &str| text.lines().any(|l| l.split_whitespace().take(2).eq([word, claim]));
    for claim in ["one", "two", "panic"] {
        assert!(says(claim, "BROKEN"), "{claim}: {text}");
    }
    assert!(says("holds", "OPEN"), "{text}");
    assert_eq!(text.matches("Counterexample:").count(), 3, "{text}");
}
