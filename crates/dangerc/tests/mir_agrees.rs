//! Compares the MIR explorer with an exhaustive run of random programs that has every moment a claim
//! speaks of. It needs a Rattle toolchain, so it runs only when asked:
//! `DANGER_TOOLCHAIN=.. cargo test --release --test mir_agrees -- --ignored`.
#[path = "support/axioms.rs"]
mod axioms;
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
const KINDS: [&str; 8] = ["regions", "messages", "liveness and specs", "acquire and release", "relaxed", "liveness and specs beside locks", "caught panics", "acquire and release beside seqcst"];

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
    if (2..6).contains(&kind) || kind == 7 {
        let (program, fails) = (0..50).find_map(|_| match kind {
            2 => orders::Program::dressed(orders::Strength::SeqCst, &mut rng, 1_500),
            3 => orders::Program::dressed(orders::Strength::Ordered, &mut rng, 1_500),
            4 => orders::Program::dressed(orders::Strength::Relaxed, &mut rng, 1_500),
            7 => orders::Program::dressed(orders::Strength::Apart, &mut rng, 1_500),
            _ => orders::Program::waiting(&mut rng, 1_500),
        })?;
        return Some((program.source(), fails, program.kind().to_owned()));
    }
    let (source, fails, needs) = if kind != 1 {
        let program = if kind == 0 { regions::Program::borrowing(&mut rng) } else { regions::Program::unwinding(&mut rng) };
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

/// Every state of such a model is larger than the one before, so that no bound on their number ends the search soon.
#[test]
#[ignore = "needs a Rattle toolchain"]
fn a_model_that_sends_for_ever_is_unbounded_to_both_explorers() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("mir_unbounded");
    std::fs::create_dir_all(&folder).unwrap();
    let source = |sends: &str| format!("enum Msg {{ A }}\nproc p0 daemon mailbox<Msg> {{\n    label idle;\n}}\nproc p1 {{\n    {sends} {{ send to p0: Msg::A; }}\n}}\n");
    for (name, sends, is_bounded) in [("at_most", "for i in 0..32", true), ("past", "for i in 0..33", false), ("forever", "loop", false)] {
        let file = folder.join(format!("{name}.dg"));
        std::fs::write(&file, source(sends)).unwrap();
        for (explorer, mode) in [("local", &[][..]), ("mir", &[]), ("mir", &["--fine"])] {
            let (code, text) = checked(&file, &folder.join("cache"), explorer, mode);
            let is_said = text.contains("grew past 32 messages: the model is unbounded");
            assert_eq!(is_said, !is_bounded, "{name} {explorer} {mode:?}: {text}");
            let is_broken = code == Some(1) && text.lines().any(|l| l.contains("BROKEN") && l.contains("panic"));
            assert_eq!(is_broken, !is_bounded, "{name} {explorer} {mode:?}: {text}");
        }
    }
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
    let tallies: [[Tally; 2]; KINDS.len()] = Default::default();
    let explorer = std::env::var("DANGER_COMPARED").unwrap_or_else(|_| "mir".to_owned());
    let kinds: Vec<usize> = std::env::var("DANGER_MIR_KINDS").map_or_else(|_| (0..KINDS.len()).collect(), |s| s.split(',').map(|s| s.parse().unwrap()).collect());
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
                    } else if text.contains("has not passed the comparison") || text.contains("RESULT: PASS") && code == Some(0) {
                        &tally.passed
                    } else if text.contains("RESULT: INCOMPLETE") {
                        &tally.cut_short
                    } else {
                        let why = text.lines().find(|l| l.contains("error:") || l.contains("No failure was found, but")).unwrap_or(&text).to_owned();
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

/// Tests of weak memory with answers that C++20 without load buffering gives. Each has the bodies of its
/// processes, an outcome when all have ended, and whether some run has it.
const LITMUS: &[(&str, &[&str], &str, bool)] = &[
    ("message passing", &["store@relaxed x = 1; store@release y = 1;", "a = load@acquire y; b = load@relaxed x;"], "p1[0].a == 1 && p1[0].b == 0", false),
    ("message passing, relaxed store", &["store@relaxed x = 1; store@relaxed y = 1;", "a = load@acquire y; b = load@relaxed x;"], "p1[0].a == 1 && p1[0].b == 0", true),
    ("message passing, relaxed load", &["store@relaxed x = 1; store@release y = 1;", "a = load@relaxed y; b = load@relaxed x;"], "p1[0].a == 1 && p1[0].b == 0", true),
    ("store buffering", &["store@relaxed x = 1; a = load@relaxed y;", "store@relaxed y = 1; a = load@relaxed x;"], "p0[0].a == 0 && p1[0].a == 0", true),
    ("store buffering, release and acquire", &["store@release x = 1; a = load@acquire y;", "store@release y = 1; a = load@acquire x;"], "p0[0].a == 0 && p1[0].a == 0", true),
    ("load buffering", &["a = load@relaxed x; store@relaxed y = 1;", "a = load@relaxed y; store@relaxed x = 1;"], "p0[0].a == 1 && p1[0].a == 1", false),
    ("two reads of one word", &["store@relaxed x = 1;", "a = load@relaxed x; b = load@relaxed x;"], "p1[0].a == 1 && p1[0].b == 0", false),
    ("a read behind the same process's write", &["store@relaxed x = 1; a = load@relaxed x;", "store@relaxed x = 2;"], "p0[0].a == 0", false),
    ("two readers in opposite orders", &["store@relaxed x = 1;", "store@relaxed x = 2;", "a = load@relaxed x; b = load@relaxed x;", "a = load@relaxed x; b = load@relaxed x;"], "p2[0].a == 1 && p2[0].b == 2 && p3[0].a == 2 && p3[0].b == 1", false),
    ("independent reads of independent writes", &["store@release x = 1;", "store@release y = 1;", "a = load@acquire x; b = load@acquire y;", "a = load@acquire y; b = load@acquire x;"], "p2[0].a == 1 && p2[0].b == 0 && p3[0].a == 1 && p3[0].b == 0", true),
    ("two writes each", &["store@relaxed x = 1; store@relaxed y = 2;", "store@relaxed y = 1; store@relaxed x = 2;"], "x == 1 && y == 1", true),
    ("a read passed on", &["store@relaxed x = 1;", "a = load@relaxed x; store@release y = 1;", "a = load@acquire y; b = load@relaxed x;"], "p1[0].a == 1 && p2[0].a == 1 && p2[0].b == 0", false),
    ("a read passed on, relaxed", &["store@relaxed x = 1;", "a = load@relaxed x; store@relaxed y = 1;", "a = load@acquire y; b = load@relaxed x;"], "p1[0].a == 1 && p2[0].a == 1 && p2[0].b == 0", true),
    ("a write behind an acquire", &["store@relaxed x = 2; store@release y = 1;", "a = load@acquire y; store@relaxed x = 1;"], "p1[0].a == 1 && x == 2", false),
    ("a write behind a relaxed load", &["store@relaxed x = 2; store@release y = 1;", "a = load@relaxed y; store@relaxed x = 1;"], "p1[0].a == 1 && x == 2", true),
    ("an update between", &["store@relaxed x = 1; store@release y = 1;", "a = fetch@relaxed y += 1;", "a = load@acquire y; b = load@relaxed x;"], "p1[0].a == 1 && p2[0].a == 2 && p2[0].b == 0", false),
    ("a store between", &["store@relaxed x = 1; store@release y = 1;", "a = load@acquire y; store@relaxed y = 2;", "a = load@acquire y; b = load@relaxed x;"], "p1[0].a == 1 && p2[0].a == 2 && p2[0].b == 0", true),
    ("a later store of the same process", &["store@relaxed x = 1; store@release y = 1; store@relaxed y = 2;", "a = load@acquire y; b = load@relaxed x;"], "p1[0].a == 2 && p1[0].b == 0", true),
];

#[test]
#[ignore = "needs a Rattle toolchain"]
fn the_mir_explorer_gives_the_known_answers_about_weak_memory() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("mir_litmus");
    std::fs::create_dir_all(&folder).unwrap();
    let mut wrong = Vec::new();
    for (n, (name, procs, outcome, happens)) in LITMUS.iter().enumerate() {
        let mut source = String::from("shared x: u8 = 0;\nshared y: u8 = 0;\n");
        for (p, body) in procs.iter().enumerate() {
            source.push_str(&format!("proc p{p} {{ let mut a: u8 = 0; let mut b: u8 = 0; {body} }}\n"));
        }
        let done: Vec<String> = (0..procs.len()).map(|p| format!("p{p}[0].done()")).collect();
        source.push_str(&format!("invariant never: !({} && {outcome});\n", done.join(" && ")));
        let file = folder.join(format!("l{n}.dg"));
        std::fs::write(&file, &source).unwrap();
        let (_, text) = checked(&file, &folder.join("cache"), "mir", &[]);
        let found = text.contains("INVARIANT VIOLATED: `never`");
        let passed = text.contains("No failure was found, but") || text.contains("RESULT: PASS");
        if found != *happens || found == passed {
            wrong.push(format!("{name}: {}\n{text}", if *happens { "some run has it" } else { "no run has it" }));
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Runs litmus tests that state every outcome, and compares those that some run has with those that the
/// axioms allow.
#[test]
#[ignore = "needs a Rattle toolchain"]
fn the_mir_explorer_finds_just_the_outcomes_that_the_axioms_allow() {
    let count = setting("DANGER_MIR_LITMUS", 60);
    let first = setting("DANGER_SOUNDNESS_SEED", 1);
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("mir_axioms");
    std::fs::create_dir_all(&folder).unwrap();
    let next = AtomicU64::new(first);
    let (wrong, outcomes) = (std::sync::Mutex::new(Vec::new()), [AtomicU64::new(0), AtomicU64::new(0)]);
    std::thread::scope(|scope| {
        for _ in 0..3 {
            scope.spawn(|| loop {
                let seed = next.fetch_add(1, Ordering::Relaxed);
                if seed >= first + count {
                    return;
                }
                let mix = if seed.is_multiple_of(2) { axioms::Mix::Weak } else { axioms::Mix::Apart };
                let (source, allowed) = axioms::Litmus::random(&mut programs::Rng::new(seed), mix).source();
                let file = folder.join(format!("x{seed}.dg"));
                std::fs::write(&file, &source).unwrap();
                let (_, text) = checked(&file, &folder.join("cache"), "mir", &[]);
                let ended = text.contains("RESULT: FAIL") || text.contains("No failure was found, but") || text.contains("RESULT: PASS");
                for (k, allowed) in allowed.into_iter().enumerate() {
                    let found = text.lines().any(|l| l.split_whitespace().take(2).eq(["BROKEN", &format!("o{k}")]));
                    outcomes[usize::from(found)].fetch_add(1, Ordering::Relaxed);
                    if found != allowed || !ended {
                        let said = if allowed { "allowed but not found" } else { "found but not allowed" };
                        wrong.lock().unwrap().push(format!("seed {seed}, o{k}: {said}\n{source}{}", if ended { "" } else { &text }));
                    }
                }
            });
        }
    });
    println!("outcomes: {} never, {} in some run", outcomes[0].load(Ordering::Relaxed), outcomes[1].load(Ordering::Relaxed));
    let wrong = wrong.into_inner().unwrap();
    assert!(wrong.is_empty(), "{} disagree\n{}", wrong.len(), wrong.join("\n"));
}

#[test]
#[ignore = "needs a Rattle toolchain"]
fn a_process_that_saw_a_newer_write_can_wait_forever_for_an_older_one() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("mir_waits");
    std::fs::create_dir_all(&folder).unwrap();
    let programs = [("acquire", "store@release x = 2;", true), ("relaxed", "store@relaxed x = 2;", true), ("acquire", "store@release x = 2; store@release x = 0;", false)];
    for (n, (order, writes, hangs)) in programs.iter().enumerate() {
        let file = folder.join(format!("a{n}.dg"));
        let source = format!("shared x: u8 = 0;\nproc p {{ let mut a: u8 = 0; a = load@{order} x until |v| v == 0; }}\nproc q {{ {writes} }}\n");
        std::fs::write(&file, &source).unwrap();
        for mode in [&[][..], &["--fine"]] {
            let (_, text) = checked(&file, &folder.join("cache"), "mir", mode);
            let found = text.lines().any(|l| l.split_whitespace().take(2).eq(["BROKEN", "deadlock"]));
            assert!(found == *hangs && (found || text.contains("RESULT: PASS")), "{mode:?}\n{source}{text}");
        }
    }
}

#[test]
#[ignore = "needs a Rattle toolchain"]
fn a_panic_that_reaches_the_root_of_a_process_fails_unless_the_process_may_panic() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("mir_roots");
    std::fs::create_dir_all(&folder).unwrap();
    let late = "proc q { let v = load x; assert!(v != 1); }";
    let programs = [
        (format!("proc p {{ loop {{ store x = 1; store x = 2; }} }}\n{late}"), Some("panic")),
        (format!("proc p daemon {{ loop {{ store x = 1; store x = 2; }} }}\n{late}"), Some("panic")),
        (format!("proc p {{ store x = 1; }}\n{late}"), Some("panic")),
        (format!("proc p {{ store x = 1; }}\n#[may_panic]\n{late}"), None),
        ("#[may_panic]\nproc p { store x = 1; store x = 2; }\nproc q { let v = load x; aux { g = v; } }\ninvariant c: g != 1;".to_owned(), Some("c")),
        ("#[may_panic]\nproc p { store x = 1; store x = 2; }\nproc q { let v = load x; aux { g = v; } }\ninvariant c: g != 3;".to_owned(), None),
    ];
    for (n, (program, broken)) in programs.iter().enumerate() {
        let file = folder.join(format!("a{n}.dg"));
        let source = format!("#![panic(unwind)]\nshared x: u8 = 0;\naux g: u8 = 0;\n{program}\n");
        std::fs::write(&file, &source).unwrap();
        for mode in [&[][..], &["--fine"]] {
            let (_, text) = checked(&file, &folder.join("cache"), "mir", mode);
            let found = text.lines().find_map(|l| l.trim().strip_prefix("BROKEN")?.split_whitespace().next());
            assert!(found == *broken && (found.is_some() || text.contains("No failure was found") || text.contains("RESULT: PASS")), "{mode:?}\n{source}{text}");
        }
    }
}

/// Both workers add one, though the second panics under the lock behind that, and the last process looks
/// once both are done.
const COUNTED: &str = "#![panic(unwind)]
shared total: Mutex<u8> = 0;
shared done: u8 = 0;
proc worker[i in 0..2] {
    let caught = std::panic::catch_unwind(|| {
        lock g = total { *g += 1; if i == 1 { panic!(\"late\"); } }
    });
    if caught.is_err() { fetch done += 1; } else { fetch done += 1; }
}
proc last {
    load done until |d| d == 2;
    lock g = total { aux { assert!(*g == 2, \"both\"); } }
}
invariant few: done <= 3;
expect [] => pass;
";

#[test]
#[ignore = "needs a Rattle toolchain"]
fn no_claim_is_judged_while_a_panic_writes_its_message() {
    let folder = Path::new(env!("CARGO_TARGET_TMPDIR")).join("mir_message");
    std::fs::create_dir_all(&folder).unwrap();
    let source = |fails: &str, between: &str| format!("#![panic(unwind)]\nshared x: u8 = 0;\naux g: u8 = 0;\nproc p {{\n    let mut a: u8 = 0;\n    {{\n        let caught = std::panic::catch_unwind(|| {{ aux {{ g = 2; }} {fails} }});\n        {between}\n        if caught.is_err() {{ aux {{ g = 1; }} }}\n    }}\n}}\nproc q {{ store x = 1; }}\ninvariant c: g != 2;\n");
    let panics = "if a == 0 { panic!(\"stop\"); }";
    for (name, fails, between, holds) in [("hidden", panics, "", true), ("asserted", "assert!(a == 1);", "", true), ("overflowed", "a -= 1;", "", true), ("seen", panics, "store x = 2;", false)] {
        let file = folder.join(format!("{name}.dg"));
        std::fs::write(&file, source(fails, between)).unwrap();
        for mode in [&[][..], &["--fine"]] {
            let (_, text) = checked(&file, &folder.join("cache"), "mir", mode);
            let passed = text.contains("No failure was found, but") || text.contains("RESULT: PASS");
            assert!(passed == holds && (passed || text.contains("RESULT: FAIL")), "{name} {mode:?}\n{text}");
        }
    }
}

#[test]
#[ignore = "needs a Rattle toolchain"]
fn an_audit_of_a_program_that_catches_panics_answers_as_a_check_of_each_broken_program_does() {
    let home = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let dir = std::env::temp_dir().join(format!("danger-mir-audit-{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    let counted = dir.join("counted.dg");
    std::fs::write(&counted, COUNTED).unwrap();
    let known: [(&Path, &[(&str, &str)]); 2] = [
        (
            &home.join("examples/unwind_worker.dg"),
            &[
                ("break_worker_unlocked_ledger", "unnoticed"),
                ("break_worker_held_ledger", "noticed"),
                ("break_worker_bound_round", "unnoticed"),
                ("break_auditor_unlocked_ledger", "unnoticed"),
                ("break_auditor_held_ledger", "noticed"),
            ],
        ),
        (
            &counted,
            &[
                ("break_worker_unlocked_total", "noticed"),
                ("break_worker_held_total", "noticed"),
                ("break_worker_split_done", "noticed"),
                ("break_worker_drop_done", "noticed"),
                ("break_last_nowait_done", "noticed"),
                ("break_few_turned_done", "noticed"),
            ],
        ),
    ];
    for (file, expected) in known {
        let out = start::with_toolchain().env("DANGER_HOME", &home).env("DANGER_TARGET_DIR", dir.join("target")).args(["audit", "--json"]).arg(file).output().unwrap();
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        for (id, status) in expected {
            let found = text.split("{\"id\":").find(|part| part.starts_with(&format!("\"{id}\"")));
            assert!(found.is_some_and(|part| part.contains(&format!("\"status\":\"{status}\""))), "{id} is not {status}:\n{text}{}", String::from_utf8_lossy(&out.stderr));
        }
    }
    let _ = std::fs::remove_dir_all(&dir);
}

/// No other check runs the cases of these two files. It fails too once a pass stands for unwinding: take the note
/// about that out of both files then.
#[test]
#[ignore = "needs a Rattle toolchain"]
fn the_unwind_examples_end_as_they_expect_and_a_pass_stays_unconfirmed() {
    let home = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let cache = Path::new(env!("CARGO_TARGET_TMPDIR")).join("mir_unwind_examples");
    let cases: [(&str, &[&str], &str); 4] = [
        ("unwind_linear.dg", &[], "RESULT: FAIL"),
        ("unwind_linear.dg", &["--variant", "no_ticket"], "No failure was found, but"),
        ("unwind_worker.dg", &["--variant", "torn"], "RESULT: FAIL"),
        ("unwind_worker.dg", &[], "No failure was found, but"),
    ];
    for (name, variant, said) in cases {
        for fine in [&[][..], &["--fine"]] {
            let (_, text) = checked(&home.join("examples").join(name), &cache, "mir", &[variant, fine].concat());
            assert!(text.contains(said) && !text.contains("RESULT: PASS"), "{name} {variant:?} {fine:?}\n{text}");
            assert!(said != "RESULT: FAIL" || text.contains(if variant.is_empty() { "barrier" } else { "balanced" }), "{name} {fine:?}\n{text}");
        }
    }
}
