//! The checker agrees with the exhaustive runs that `formal/soundness.rs`
//! holds the proofs against, and never breaks a claim that `--prove` accepts.

#[path = "support/start.rs"]
mod start;
#[path = "support/programs.rs"]
mod programs;
#[path = "support/faults.rs"]
mod faults;
#[path = "../src/formal/soundness/placing.rs"]
mod placing;

#[path = "support/messages.rs"]
mod messages;

#[path = "support/telling.rs"]
mod telling;

#[path = "support/regions.rs"]
mod regions;

#[path = "support/typed.rs"]
mod typed;

use programs::{Outcome, Program, Rng};

fn check(path: &std::path::Path, prove: bool) -> (bool, String) {
    let mut command = start::prover();
    command.arg("check").arg(path);
    if prove {
        command.arg("--prove");
    }
    let out = command.output().unwrap();
    (out.status.success(), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

/// `DANGER_SOUNDNESS_CHECKS` and `DANGER_SOUNDNESS_SEED` widen the search.
fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().map_or(default, |v| v.parse().unwrap())
}

#[test]
fn proofs_hold_in_the_checker() {
    start::needs_z3();
    let dir = std::env::temp_dir().join(format!("danger_soundness_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("random.dg");
    let wanted = setting("DANGER_SOUNDNESS_CHECKS", 4);
    let (mut proved, mut broken, mut refused) = (0, 0, 0);
    for seed in setting("DANGER_SOUNDNESS_SEED", 1).. {
        if proved >= wanted && broken >= wanted {
            break;
        }
        let program = Program::random(&mut Rng::new(seed), true);
        let outcome = program.run(false, 5_000);
        if !program.starts_true() || outcome == Outcome::Unfinished {
            continue;
        }
        let source = program.source();
        std::fs::write(&path, &source).unwrap();
        if outcome == Outcome::Broken {
            if broken < wanted {
                broken += 1;
                let (passed, report) = check(&path, false);
                assert!(!passed, "seed {seed}: the checker misses a broken claim\n{report}\n{source}");
            }
        } else if proved < wanted {
            let (accepted, report) = check(&path, true);
            if report.contains("error: --prove") {
                continue;
            }
            assert!(!report.contains("invariant `claim` violated"), "seed {seed}\n{report}\n{source}");
            // The checker gives up on a process that turns for ever without touching shared state.
            if report.contains("RESULT: REFUSED") || report.contains("local transitions in one step") {
                refused += 1;
                continue;
            }
            proved += 1;
            assert_eq!(accepted, outcome == Outcome::Holds { stopped: false }, "seed {seed}\n{report}\n{source}");
        }
    }
    println!("{proved} proofs and {broken} broken claims checked, {refused} not compared: the program was refused");
    for name in ["random.dg", "Cargo.toml"] {
        std::fs::remove_file(dir.join(name)).unwrap();
    }
}

/// The checker counts the most steps that a run needs. A proof with one less is false, whichever
/// of the two miscounts.
#[test]
fn a_bound_on_steps_is_never_proved_one_too_low() {
    start::needs_z3();
    let dir = std::env::temp_dir().join(format!("danger_bounds_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("random.dg");
    let wanted = setting("DANGER_SOUNDNESS_BOUNDS", 4);
    let first = setting("DANGER_SOUNDNESS_SEED", 1);
    let (mut proved, mut tight, mut tried) = (0, 0, 0);
    for seed in first..first + 40 * wanted {
        if proved >= wanted {
            break;
        }
        let source = Program::random(&mut Rng::new(seed), true).source();
        let plain: String = source.lines().filter(|l| !l.starts_with("invariant ")).map(|l| format!("{l}\n")).collect();
        let done = if source.contains("proc p0[") { "p0[0].done()" } else { "p0.done()" };
        let form = ["eventually DONE", "x != 0 leads_to DONE", "always eventually DONE"][seed as usize % 3].replace("DONE", done);
        let says = |most: usize, command: &str| {
            std::fs::write(&path, format!("{plain}property soon: {form} within {most};\n")).unwrap();
            let out = start::prover().arg(command).arg(&path).output().unwrap();
            format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr))
        };
        let report = says(60, "check");
        let Some(most) = report.split("liveness `soon` holds within ").nth(1).and_then(|r| r.split(' ').next()?.parse::<usize>().ok()) else { continue };
        if most == 0 {
            continue;
        }
        tried += 1;
        let holds = |report: &str| report.contains("`soon`: proved");
        let short = says(most - 1, "prove");
        assert!(!holds(&short), "seed {seed}: proved with {}, and a run takes {most}\n{short}\n{plain}{form}", most - 1);
        tight += u64::from(holds(&says(most, "prove")));
        proved = tight;
    }
    println!("{tight} of {tried} bounds proved at the most that a run takes");
    assert!(proved >= wanted.min(2), "too few to mean anything: {proved} of {tried}");
    for name in ["random.dg", "Cargo.toml"] {
        std::fs::remove_file(dir.join(name)).unwrap();
    }
}

/// Without this the proofs would be held against the wrong meaning of a network.
#[test]
fn message_runs_agree_with_the_checker() {
    let dir = std::env::temp_dir().join(format!("danger_messages_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("random.dg");
    let wanted = setting("DANGER_SOUNDNESS_CHECKS", 4);
    let (mut holding, mut broken) = (0, 0);
    for seed in setting("DANGER_SOUNDNESS_SEED", 1).. {
        if holding >= wanted && broken >= wanted {
            break;
        }
        let program = messages::Program::random(&mut Rng::new(seed), seed % 2 == 0);
        let outcome = program.run(3_000);
        let kind = match outcome {
            messages::Outcome::Unfinished => continue,
            _ if !program.starts_true() => continue,
            messages::Outcome::Broken => &mut broken,
            messages::Outcome::Holds { .. } => &mut holding,
        };
        if *kind >= wanted {
            continue;
        }
        *kind += 1;
        let source = program.source();
        std::fs::write(&path, &source).unwrap();
        let (passed, report) = check(&path, false);
        assert!(report.contains("RESULT:"), "seed {seed}: the checker did not run\n{report}\n{source}");
        match outcome {
            messages::Outcome::Broken => assert!(!passed, "seed {seed}: the checker misses a broken claim\n{report}\n{source}"),
            messages::Outcome::Holds { stopped } => {
                assert!(!report.contains("`claim` violated"), "seed {seed}: the checker breaks a claim that holds\n{report}\n{source}");
                assert_eq!(passed, !stopped, "seed {seed}\n{report}\n{source}");
            }
            messages::Outcome::Unfinished => {}
        }
    }
    println!("{holding} claims that hold and {broken} broken ones checked");
    for name in ["random.dg", "Cargo.toml"] {
        std::fs::remove_file(dir.join(name)).unwrap();
    }
}

/// Without this the proofs would be held against the wrong meaning of a set or of a claim about
/// messages.
#[test]
fn claims_about_sets_and_messages_agree_with_the_checker() {
    let dir = std::env::temp_dir().join(format!("danger_telling_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("random.dg");
    let wanted = setting("DANGER_SOUNDNESS_CHECKS", 4);
    let (mut holding, mut broken) = (0, 0);
    for seed in setting("DANGER_SOUNDNESS_SEED", 1).. {
        if holding >= wanted && broken >= wanted {
            break;
        }
        let telling = telling::Telling::random(&mut Rng::new(seed));
        let Some(verdicts) = telling.broken(true, 5_000) else { continue };
        let breaks = verdicts.iter().any(|b| b.despite(true));
        let kind = if breaks { &mut broken } else { &mut holding };
        if *kind >= wanted {
            continue;
        }
        *kind += 1;
        let source = telling.source();
        std::fs::write(&path, &source).unwrap();
        let (passed, report) = check(&path, false);
        assert!(report.contains("RESULT:"), "seed {seed}: the checker did not run\n{report}\n{source}");
        assert!(!(breaks && passed), "seed {seed}: the checker misses a broken claim\n{report}\n{source}");
        let late = verdicts.iter().any(|b| b.despite(false));
        assert!(breaks || late || !report.contains("INVARIANT VIOLATED"), "seed {seed}: the checker breaks a claim that holds\n{report}\n{source}");
    }
    println!("{holding} programs whose claims hold and {broken} with a broken one checked");
    for name in ["random.dg", "Cargo.toml"] {
        std::fs::remove_file(dir.join(name)).unwrap();
    }
}

/// The moment after a release is one where another process can act, however the checker joins steps.
#[test]
fn the_checker_sees_the_moment_after_a_release() {
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("regions");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("random.dg");
    let wanted = setting("DANGER_SOUNDNESS_CHECKS", 3);
    let mut kinds = [0; 3];
    for seed in setting("DANGER_SOUNDNESS_SEED", 1).. {
        if kinds.iter().all(|n| *n >= wanted) {
            break;
        }
        let program = regions::Program::random(&mut Rng::new(seed));
        let (Some(seen), Some(coarse)) = (program.run(true, 5_000), program.run(false, 5_000)) else { continue };
        let fails = |s: &regions::Seen| s.panic || s.deadlock || s.broken.contains(&true);
        let kind = usize::from(fails(&seen)) + usize::from(fails(&seen) && !fails(&coarse));
        if kinds[kind] >= wanted {
            continue;
        }
        kinds[kind] += 1;
        let source = if kinds[kind] % 2 == 0 { program.arrays() } else { program.source() };
        std::fs::write(&path, &source).unwrap();
        for fine in [false, true] {
            let out = start::prover().arg("check").arg(&path).args(fine.then_some("--fine")).output().unwrap();
            let report = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
            assert!(report.contains("RESULT:"), "seed {seed}: the checker did not run\n{report}\n{source}");
            assert_eq!(out.status.success(), !fails(&seen), "seed {seed}, fine {fine}: {seen:?}\n{report}\n{source}");
        }
    }
    println!("{} programs that pass, {} that fail, {} that fail only right after a release", kinds[0], kinds[1], kinds[2]);
}

/// What the report says of a claim, as `outcome`.
fn outcome<'t>(report: &'t str, id: &str) -> &'t str {
    let of = report.split(&format!("\"id\":\"{id}\"")).nth(1).unwrap_or_else(|| panic!("no `{id}` in {report}"));
    of.split("\"outcome\":\"").nth(1).unwrap().split('"').next().unwrap()
}

#[test]
fn the_checker_finds_the_faults_that_a_plain_run_finds() {
    start::needs_z3();
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("faults");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("random.dg");
    let (wanted, mut tried) = (setting("DANGER_SOUNDNESS_CHECKS", 4), 0);
    for seed in setting("DANGER_SOUNDNESS_SEED", 1).. {
        if tried == wanted {
            break;
        }
        let program = faults::Program::random(&mut Rng::new(seed));
        let seen = program.run(faults::MODEL, false, true, 5_000);
        if seen.cut {
            continue;
        }
        tried += 1;
        let source = program.source();
        std::fs::write(&path, &source).unwrap();
        let out = start::prover().args(["check", "--json"]).args(if tried % 2 == 0 { &["--prove"][..] } else { &[] }).arg(&path).output().unwrap();
        let report = String::from_utf8_lossy(&out.stdout).into_owned();
        if report.contains("this operation will panic at runtime") {
            continue;
        }
        if report.contains("\"outcome\":\"error\"") {
            assert!(seen.panic || seen.overflow, "seed {seed}: the checker did not run\n{report}\n{source}");
            continue;
        }
        let faults = [("panic", seen.panic), ("overflow", seen.overflow), ("deadlock", seen.deadlock), (faults::CLAIMS[0], seen.broken[0]), (faults::CLAIMS[1], seen.broken[1])];
        for (id, reached) in faults {
            match outcome(&report, id) {
                "broken" => assert!(reached, "seed {seed}: no run breaks `{id}`\n{report}\n{source}"),
                "settled" => assert!(!reached, "seed {seed}: a run breaks `{id}`\n{report}\n{source}"),
                _ => {}
            }
        }
        let clean = faults.iter().all(|(_, reached)| !reached);
        assert_eq!(clean, !faults.iter().any(|(id, _)| outcome(&report, id) == "broken"), "seed {seed}\n{report}\n{source}");
    }
}

#[test]
fn the_checker_agrees_with_a_plain_run_wherever_an_expression_stands() {
    start::needs_z3();
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("places");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("random.dg");
    let (wanted, mut tried) = (setting("DANGER_SOUNDNESS_CHECKS", 4), 0);
    for seed in setting("DANGER_SOUNDNESS_SEED", 1).. {
        if tried == wanted {
            break;
        }
        let placed = placing::Placed::random(&mut Rng::new(seed));
        if !placed.starts() {
            continue;
        }
        let source = placed.source();
        std::fs::write(&path, &source).unwrap();
        let out = start::prover().args(["check", "--json", "--prove"]).arg(&path).output().unwrap();
        let report = String::from_utf8_lossy(&out.stdout).into_owned();
        if report.contains("\"outcome\":\"error\"") {
            continue;
        }
        tried += 1;
        let seen = placed.reached(true, true, false);
        for (k, broken) in placed.broken(true).iter().enumerate() {
            assert!(!seen.broken[k] || broken.somehow(), "seed {seed}: `c{k}`\n{source}");
            assert!(!broken.despite([true, true]) || seen.broken[k], "seed {seed}: `c{k}`\n{source}");
        }
        let claims = seen.broken.iter().enumerate().map(|(k, broken)| (format!("c{k}"), *broken));
        for (id, reached) in claims.chain([("panic".to_owned(), seen.panic), ("overflow".to_owned(), seen.overflow)]) {
            match outcome(&report, &id) {
                "broken" => assert!(reached, "seed {seed}: no run breaks `{id}`\n{report}\n{source}"),
                "settled" => assert!(!reached, "seed {seed}: a run breaks `{id}`\n{report}\n{source}"),
                _ => {}
            }
        }
    }
}

#[test]
fn proofs_about_typed_rust_hold_in_the_checker() {
    start::needs_z3();
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join(format!("typed_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("random.dg");
    let (wanted, first) = (setting("DANGER_SOUNDNESS_TYPED", 6), setting("DANGER_SOUNDNESS_SEED", 1));
    let (mut tried, mut proved, mut refuted) = (0, 0, 0);
    for seed in first..first + 20 * wanted {
        if tried == wanted {
            break;
        }
        let source = typed::source(&mut Rng::new(seed));
        std::fs::write(&path, &source).unwrap();
        let out = start::prover().args(["check", "--json"]).arg(&path).output().unwrap();
        let seen = String::from_utf8_lossy(&out.stdout).into_owned();
        if !seen.contains("\"id\":\"c0\"") || seen.contains("\"outcome\":\"error\"") {
            continue;
        }
        let out = start::prover().args(["prove", "--fresh"]).arg(&path).output().unwrap();
        let said = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        if said.contains("cannot prove") {
            continue;
        }
        tried += 1;
        let stops = ["panic", "overflow"].iter().any(|id| outcome(&seen, id) == "broken");
        for k in 0..typed::CLAIMS {
            let of = outcome(&seen, &format!("c{k}"));
            let says = |what: &str| said.lines().any(|line| line.contains(&format!("invariant `c{k}`{what}")));
            if says(": proved") || says(" proved") {
                proved += 1;
                assert_ne!(of, "broken", "seed {seed}: `c{k}` is proved, and a run breaks it\n{said}\n{source}");
            } else if says(" is not proved: a run reaches") {
                refuted += 1;
                assert!(stops || of != "settled", "seed {seed}: no run breaks `c{k}`\n{said}\n{source}");
            }
        }
    }
    assert!(tried == wanted && proved > 0 && refuted > 0, "{tried} programs, {proved} proved and {refuted} refuted claims compare too little");
    println!("{tried} programs: {proved} proved and {refuted} refuted claims compared");
    for name in ["random.dg", "Cargo.toml"] {
        std::fs::remove_file(dir.join(name)).unwrap();
    }
}

/// The bitwise `!` of a literal takes the type of its use, as rustc gives it: `!255` is `0xff00` in a
/// `u16` and `-256` in an `i32`. `prove` once read it as the literal -256 wherever it stood and
/// refused `x & !255` on an unsigned `x`; it now settles each claim as `check` does.
#[test]
fn the_bitwise_not_of_a_literal_is_read_alike_by_check_and_prove() {
    start::needs_z3();
    let dir = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("bitwise_not");
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let programs = [
        // `x` is 0 and then 256: `(0 + 300) & 0xff00`.
        "shared x: u16 = 0;\nshared y: i32 = 0;\nproc p { let v = load x; store x = (v + 300) & !255; store y = !255; }\n\
         invariant low_clear: (x & 255) == 0;\ninvariant masked: x == 0 || x == 256;\ninvariant wrong: x != 256;\n\
         invariant signed: y == 0 || y == -256;\ninvariant wide_mask: x != 0 || (x | !255) == 65280;\n\
         invariant narrow_mask: x != 0 || (x | !255) == 255;\n",
        // The shape of the SharedMergeTree model that met it: a mask inside an `if` inside an `|`.
        "shared x: u64 = 0;\nshared reset: bool = false;\nproc p { let v = load x; let c = load reset; store x = 1 | (if c { 0 } else { (v + 1000) & !255 }); }\n\
         invariant top: x == 0 || x == 769;\ninvariant flat: x != 769;\ninvariant every_bit: x != 0 || !0 == 18446744073709551615u64;\n",
        "shared x: u8 = 0;\nproc p { let v = load x; store x = v | !15; }\n\
         invariant high: x == 0 || x == 240;\ninvariant low: x == 0 || x == 15;\n",
        "shared x: i64 = 0;\nproc p { let v = load x; store x = (v - 3) & !1; }\n\
         invariant even: x & 1 == 0;\ninvariant reached: x == 0 || x == -4;\ninvariant above: x >= 0;\n",
    ];
    for (k, source) in programs.iter().enumerate() {
        let path = dir.join(format!("not{k}.dg"));
        std::fs::write(&path, source).unwrap();
        let out = start::prover().args(["check", "--json"]).arg(&path).output().unwrap();
        let seen = String::from_utf8_lossy(&out.stdout).into_owned();
        let out = start::prover().args(["prove", "--fresh", "--json"]).arg(&path).output().unwrap();
        let said = String::from_utf8_lossy(&out.stdout).into_owned();
        assert_ne!(out.status.code(), Some(3), "prove refused\n{said}\n{source}");
        let claims = source.lines().filter_map(|line| line.strip_prefix("invariant ")?.split(':').next());
        let mut compared = 0;
        for id in claims {
            let checked = outcome(&seen, id);
            let finding = said.split(&format!("\"claim\":\"{id}\"")).nth(1).unwrap_or_else(|| panic!("no `{id}` in {said}"));
            let proved = finding.split("\"message\":\"").nth(1).unwrap().split('"').next().unwrap();
            match checked {
                "settled" => assert!(proved.contains("proved for runs of every length"), "`{id}`: check settles it, prove says {proved}\n{source}"),
                "broken" => assert!(proved.contains("a run reaches a state that violates it"), "`{id}`: a run breaks it, prove says {proved}\n{source}"),
                other => panic!("`{id}`: check says {other}\n{seen}"),
            }
            compared += 1;
        }
        assert!(compared >= 2, "{source}");
    }
}

/// Statements of a loop that turns `ROUNDS` times, in one of the ways a program counts.
fn turning(rng: &mut Rng) -> String {
    let mut pick = |all: &[&str]| all[rng.below(all.len())].to_owned();
    let step = |pick: &mut dyn FnMut(&[&str]) -> String| pick(&["store x = 1;", "store x = 2;", "store y = 1;", "let a = load x; store y = a;", "let b = load y; if b == 1 { store x = 3; }", "if r % 2 == 0 { store x = 4; }", "if r > 1 { store x = 4; }", "if r == 2 { store y = 5; }", "store y = r;"]);
    let (one, two) = (step(&mut pick), step(&mut pick));
    match pick(&["loop", "while", "for", "last"]).as_str() {
        "loop" => format!("let mut r: u8 = 0; loop {{ r += 1; if r > ROUNDS {{ break; }} {one} {two} }}"),
        "while" => format!("let mut r: u8 = 0; while r < ROUNDS {{ {one} r += 1; {two} }}"),
        "for" => format!("for r in 0..ROUNDS {{ {one} {two} }}"),
        _ => format!("let mut r: u8 = 0; loop {{ {one} if r >= ROUNDS {{ break; }} r += 1; {two} }}"),
    }
}

/// What a search says of every number of turns holds at each number that is tried.
#[test]
fn what_holds_for_every_number_of_turns_holds_for_each() {
    let dir = std::env::temp_dir().join(format!("danger_turns_{}", std::process::id()));
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("Cargo.toml"), "[workspace]\n").unwrap();
    let path = dir.join("turns.dg");
    std::fs::write(dir.join("turns.proof"), "solver \"every state\";\nproof claim {\n}\n").unwrap();
    let (mut covered, mut open, mut agreed) = (0, 0, 0);
    let wanted = setting("DANGER_SOUNDNESS_CHECKS", 4);
    for seed in setting("DANGER_SOUNDNESS_SEED", 1).. {
        if covered >= wanted {
            break;
        }
        let rng = &mut Rng::new(seed);
        let all = ["x != 3", "x != 4", "x != 4", "y != 5", "x != 4 || y != 1"];
        let claim = format!("invariant claim: {};\n", all[rng.below(all.len())]);
        let source = |rounds: u8, (p, q): (&str, &str)| format!("param ROUNDS: u8 = {rounds};\nshared x: u8 = 0;\nshared y: u8 = 0;\nproc p {{\n    {p}\n}}\nproc q {{\n    {q}\n}}\n{claim}");
        let (p, q) = (turning(rng), turning(rng));
        std::fs::write(&path, source(1, (&p, &q))).unwrap();
        // The file asks for the search, which the prover would otherwise come before.
        let out = start::prover().arg("prove").arg(&path).arg("--check").output().unwrap();
        let text = String::from_utf8_lossy(&out.stdout).into_owned();
        if !text.contains("whose loops may stop at any turn") {
            open += 1;
            assert!(open < 40 * (covered + 1), "nothing is covered\n{text}\n{}", source(1, (&p, &q)));
            continue;
        }
        covered += 1;
        for rounds in [0, 2, 3, 5] {
            std::fs::write(&path, source(rounds, (&p, &q))).unwrap();
            let out = start::prover().arg("check").arg(&path).output().unwrap();
            let text = String::from_utf8_lossy(&out.stdout).into_owned();
            assert!(!text.lines().any(|l| l.contains("BROKEN") && l.contains(" claim ")), "seed {seed}: the claim breaks at ROUNDS = {rounds}\n{text}\n{}", source(rounds, (&p, &q)));
            agreed += 1;
        }
    }
    println!("{covered} programs covered every number of turns and {open} did not, {agreed} runs agree");
    for name in ["turns.dg", "turns.proof", "Cargo.toml"] {
        std::fs::remove_file(dir.join(name)).unwrap();
    }
}
