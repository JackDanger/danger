//! Holds every proof the engines accept against an exhaustive run of the program.

#[path = "../../tests/support/programs.rs"]
mod programs;
mod counting;
mod locking;
mod looping;
mod naming;
mod placing;
mod racing;
mod refining;
mod searches;
mod waiting;
#[path = "../../tests/support/faults.rs"]
mod faults;

#[path = "../../tests/support/messages.rs"]
mod messages;
#[path = "../../tests/support/orders.rs"]
#[allow(dead_code)]
mod orders;
#[path = "../../tests/support/telling.rs"]
mod telling;
#[path = "../../tests/support/regions.rs"]
mod regions;

use super::{Arithmetic, Certificate, ParamScope, Severity, claims, control, inductive, unbounded};
use crate::{lexer, parser};
use danger_rt::claims::{Kind, Status};
use programs::{Outcome, Program, Rng};
use std::sync::atomic::{AtomicU64, Ordering};

/// `DANGER_SOUNDNESS_PROGRAMS` and `DANGER_SOUNDNESS_SEED` widen the search.
fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().map_or(default, |v| v.parse().unwrap())
}

/// The program that every command proves things about.
fn parse(source: &str) -> crate::ast::Program {
    parser::parse(lexer::lex(source).unwrap()).unwrap_or_else(|e| panic!("{e:?}\n{source}")).for_build(crate::ast::Only::Model)
}

/// The same, whose steps show what `facts` ask about, as `--try` has it.
fn told(source: &str, facts: &[String]) -> crate::ast::Program {
    let facts = control::read(facts);
    parser::parse(lexer::lex(source).unwrap()).unwrap_or_else(|e| panic!("{e:?}\n{source}")).told(&facts).for_build(crate::ast::Only::Model)
}

/// The program whose steps `check --fine` takes.
fn split(source: &str) -> crate::ast::Program {
    let mut program = parser::parse(lexer::lex(source).unwrap()).unwrap_or_else(|e| panic!("{e:?}\n{source}")).for_search();
    crate::moments::defer(&mut program);
    program
}

/// Runs `f` once for each seed in `first..first + count`, across up to `max_workers` threads.
/// Caps inner concurrency at half the available cores (minimum 1) so parallel `cargo test`
/// runs do not oversubscribe small CI runners with too many concurrent Z3 processes.
fn for_each_seed(first: u64, count: u64, max_workers: usize, f: impl Fn(u64) + Sync) {
    let next = AtomicU64::new(first);
    let workers = std::thread::available_parallelism()
        .map_or(1, |n| (n.get() / 2).max(1).min(max_workers).max(1));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                let seed = next.fetch_add(1, Ordering::Relaxed);
                if seed >= first + count {
                    return;
                }
                f(seed);
            });
        }
    });
}

/// Counts the proofs among `count` programs. `proves` says whether one covers runs whose
/// arithmetic wraps.
fn sweep(name: &str, count: u64, workers: usize, proves: impl Fn(&crate::ast::Program) -> Option<bool> + Sync) -> u64 {
    assert!(
        std::process::Command::new("z3").arg("--version").output().is_ok_and(|o| o.status.success()),
        "install z3 and put it on PATH: without it this test checks nothing"
    );
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let (accepted, unfinished) = (AtomicU64::new(0), AtomicU64::new(0));
    for_each_seed(first, count, workers, |seed| {
        let program = Program::random(&mut Rng::new(seed), name == "control");
        if !program.starts_true() {
            return;
        }
        let source = program.source();
        let Some(wraps) = proves(&parse(&source)) else { return };
        accepted.fetch_add(1, Ordering::Relaxed);
        match program.run(wraps, 60_000) {
            Outcome::Broken => panic!("{name}, seed {seed}: proved, and a run breaks it\n{source}"),
            Outcome::Unfinished => drop(unfinished.fetch_add(1, Ordering::Relaxed)),
            Outcome::Holds { .. } => {}
        }
    });
    let accepted = accepted.into_inner();
    println!("{name}: {count} programs, {accepted} proved, {} of them run in part", unfinished.into_inner());
    accepted
}

/// Programs that send each other messages, over networks that lose, duplicate and reorder them.
/// Every claim that some run breaks goes to the induction without the simulation, which would
/// refute most of them first. A few that hold say whether the engine proves anything at all.
#[test]
fn message_proofs_hold_in_every_run() {
    let count = setting("DANGER_SOUNDNESS_MESSAGES", 48);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let budget = setting("DANGER_SOUNDNESS_BUDGET", 2_000_000);
    let tally = [const { AtomicU64::new(0) }; 4];
    for_each_seed(first, count, 4, |seed| {
        let program = messages::Program::random(&mut Rng::new(seed), seed % 8 != 0);
        if !program.starts_true() {
            return;
        }
        let outcome = program.run(20_000);
        let source = program.source();
        if outcome == messages::Outcome::Broken {
            tally[0].fetch_add(1, Ordering::Relaxed);
            assert!(!control::proves_blind(&parse(&source), budget), "messages, seed {seed}: proved, and a run breaks it\n{source}");
            assert!(!control::proves_blind(&split(&source), budget), "messages, seed {seed}: proved with fine steps, and a run breaks it\n{source}");
        } else if seed % 8 == 0 {
            tally[1].fetch_add(1, Ordering::Relaxed);
            tally[2].fetch_add(u64::from(control::proves(&parse(&source), budget).is_some()), Ordering::Relaxed);
            tally[3].fetch_add(u64::from(control::proves(&split(&source), budget).is_some()), Ordering::Relaxed);
        }
    });
    let [broken, holding, accepted, fine] = tally.map(AtomicU64::into_inner);
    println!("messages: {count} programs, {broken} broken claims refused, {accepted} of {holding} others proved, {fine} with fine steps");
    assert!(broken * 3 > count && accepted * 10 > holding && fine * 10 > holding, "too few to mean anything: {broken} broken, {accepted} of {holding} proved");
}

/// Every claim about the order of two kinds of message, over programs where the order decides most of
/// them.
#[test]
fn order_proofs_hold_in_every_run() {
    let count = setting("DANGER_SOUNDNESS_ORDERS", 6);
    let first = setting("DANGER_SOUNDNESS_SEED", 6000);
    let budget = setting("DANGER_SOUNDNESS_BUDGET", 40_000_000);
    let tally = [const { AtomicU64::new(0) }; 3];
    for_each_seed(first, count, 4, |seed| {
        for program in messages::Program::lining_up(&mut Rng::new(seed)) {
            let source = program.source();
            match program.run(20_000) {
                messages::Outcome::Broken => {
                    tally[0].fetch_add(1, Ordering::Relaxed);
                    assert!(!control::proves_blind(&parse(&source), budget), "order, seed {seed}: proved, and a run breaks it\n{source}");
                    assert!(!control::proves_blind(&split(&source), budget), "order, seed {seed}: proved with fine steps, and a run breaks it\n{source}");
                }
                messages::Outcome::Holds { .. } => {
                    tally[1].fetch_add(1, Ordering::Relaxed);
                    tally[2].fetch_add(u64::from(control::proves(&parse(&source), budget).is_some()), Ordering::Relaxed);
                }
                messages::Outcome::Unfinished => {}
            }
        }
    });
    let [broken, holding, accepted] = tally.map(AtomicU64::into_inner);
    println!("order: {count} programs, {broken} broken claims refused, {accepted} of {holding} others proved");
    assert!(broken > count && accepted * 3 > holding, "too few to mean anything: {broken} broken, {accepted} of {holding} proved");
}

#[test]
fn scalar_proofs_hold_in_every_run() {
    let count = setting("DANGER_SOUNDNESS_PROGRAMS", 5000);
    let accepted = sweep("scalar", count, 6, |program| {
        let findings = unbounded::analyze_with_smt("random", program, Some(&unbounded::lower_program(program)), &[]);
        (findings.iter().any(|f| f.severity == Severity::Pass) && findings.iter().all(|f| f.severity != Severity::Error)).then_some(true)
    });
    assert!(accepted * 50 > count, "too few proofs to mean anything: {accepted} of {count}");
}

#[test]
fn control_proofs_hold_in_every_run() {
    let count = setting("DANGER_SOUNDNESS_CONTROL", 30);
    let accepted = sweep("control", count, 2, |program| control::proves(program, 60_000_000));
    assert!(accepted * 20 > count, "too few proofs to mean anything: {accepted} of {count}");
}

/// What a claim says it rests on has to be enough: a run may break it only by an overflow that
/// the claim lists.
#[test]
fn proved_claims_hold_in_every_run_they_cover() {
    let count = setting("DANGER_SOUNDNESS_CLAIMS", 20);
    let accepted = sweep("control", count, 2, |program| {
        let answers = claims::answers(&inductive("random", program, &[]), program, &[]);
        let given: Option<Vec<_>> = answers
            .iter()
            .filter(|c| c.kind == Kind::Invariant)
            .map(|c| match &c.status {
                Status::Proved { given, .. } => Some(given),
                _ => None,
            })
            .collect();
        let given = given.filter(|all| all.len() == program.invariants.len() && !all.is_empty())?;
        assert!(given.iter().all(|g| g.iter().all(|id| id == "overflow")), "{given:?}");
        Some(given.iter().all(|g| g.is_empty()))
    });
    assert!(accepted * 20 > count, "too few proofs to mean anything: {accepted} of {count}");
}

/// Starts each proof from facts that are random, false or taken from another program. The claim and
/// every fact that the engine calls proved must then hold in every run.
#[test]
fn facts_of_unknown_worth_prove_nothing_false() {
    let count = setting("DANGER_SOUNDNESS_FACTS", 40);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let (mut claims, mut facts, mut lies, mut borrowed) = (0, 0, 0, Vec::new());
    for seed in first..first + count {
        let mut rng = Rng::new(seed);
        let program = Program::random(&mut rng, true);
        if !program.starts_true() {
            continue;
        }
        let source = program.source();
        let others = program.claiming(&mut rng, 5);
        let mut given: Vec<String> = others.iter().map(|(text, _)| text.clone()).collect();
        given.extend(["false", "x == y", "!(p0[0].done() || p0.done())", "x + y >= x"].map(str::to_owned));
        given.append(&mut borrowed);
        let search = seed % 4 == 0;
        let Some(helped) = control::helped(&parse(&source), 60_000_000, &given, search) else { continue };
        borrowed = helped.saved;
        if helped.proved {
            claims += 1;
            assert!(program.run(helped.wraps, 60_000) != Outcome::Broken, "seed {seed}: proved, and a run breaks it\n{given:#?}\n{source}");
        }
        assert!(helped.facts[others.len()].is_none(), "seed {seed}: `false` is proved\n{source}");
        for ((text, other), proved) in others.iter().zip(&helped.facts) {
            let broken = !other.starts_true() || other.run(proved.unwrap_or(helped.wraps), 60_000) == Outcome::Broken;
            facts += u64::from(proved.is_some());
            lies += u64::from(broken);
            assert!(!(proved.is_some() && broken), "seed {seed}: `{text}` is proved, and a run breaks it\n{source}");
        }
    }
    println!("facts: {count} programs, {claims} claims and {facts} facts proved, {lies} false facts turned down");
    assert!(claims * 20 > count && facts > 0 && lies > 0, "too few to mean anything: {claims}, {facts}, {lies} of {count}");
}

/// Starts each proof of a program with mailboxes from facts that are random, false or saved from
/// another program. Every claim and every fact that the engine calls proved must hold in every run.
#[test]
fn facts_about_messages_prove_nothing_false() {
    let count = setting("DANGER_SOUNDNESS_TOLD", 10);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let budget = setting("DANGER_SOUNDNESS_BUDGET", 40_000_000);
    let (mut claims, mut facts, mut lies, mut borrowed) = (0, 0, 0, Vec::new());
    for seed in first..first + count {
        let mut rng = Rng::new(seed);
        let program = messages::Program::random(&mut rng, seed % 2 == 0);
        if !program.starts_true() {
            continue;
        }
        let source = program.source();
        let others = program.claiming(&mut rng, 6);
        let mut given: Vec<String> = others.iter().map(|(text, _)| text.clone()).collect();
        given.push("false".to_owned());
        given.append(&mut borrowed);
        // The usual steps hide the moments between sends that no claim asks about, so what is proved of a fact
        // there is no word on those.
        let shown = seed % 4 != 3;
        let model = if shown { told(&source, &given) } else { parse(&source) };
        let Some(helped) = control::helped(&model, budget, &given, seed % 4 == 1) else { continue };
        borrowed = helped.saved;
        if helped.proved {
            claims += 1;
            assert!(program.run(60_000) != messages::Outcome::Broken, "seed {seed}: proved, and a run breaks it\n{given:#?}\n{source}");
        }
        assert!(helped.facts[others.len()].is_none(), "seed {seed}: `false` is proved\n{source}");
        for ((text, other), proved) in others.iter().zip(&helped.facts) {
            let broken = !other.starts_true() || other.run(60_000) == messages::Outcome::Broken;
            facts += u64::from(proved.is_some() && shown);
            lies += u64::from(broken && shown);
            assert!(!(proved.is_some() && broken && shown), "seed {seed}: `{text}` is proved, and a run breaks it\n{source}");
        }
    }
    println!("facts about messages: {count} programs, {claims} claims and {facts} facts proved, {lies} false facts turned down");
    assert!(claims * 20 > count && facts > 0 && lies > 0, "too few to mean anything: {claims}, {facts}, {lies} of {count}");
}

/// A search that ends without a proof of every claim says what the facts given to it came to. Two processes cannot
/// break the first of these, three do, and the search forgot that it had looked at two.
#[test]
fn a_search_that_ends_early_says_for_how_many_processes_a_fact_holds() {
    let source = "param N: usize = 2;\nshared x: u64 = 0;\nshared y: u64 = 0;\n\
        proc p[w in 0..N] {\n    let mut t: u64 = 0;\n    loop {\n        t = fetch x += 1;\n        \
        loop { let d = load y; if d == t + 0 { break; } }\n        t = load y;\n    }\n}\n\
        invariant c0: ((0..N).filter(|i| p[*i].done() || p[*i].t == 0).count() as u64) <= (2);\n\
        invariant c1: x <= y + N as u64 + 1;\n";
    let texts = ["((0..N).filter(|i| p[*i].done() || p[*i].t == 0).count() as u64) <= (2)", "x <= y + N as u64 + 1"].map(String::from);
    assert_eq!(control::covers(&parse(source), 5_000_000, &texts, true), Some(vec![Some(true), None]));
}

/// Protocols that hand out numbers, whose claims need facts that count. What is proved must hold
/// for every number of processes that the proof covers.
#[test]
fn counts_hold_for_every_number_of_processes() {
    let count = setting("DANGER_SOUNDNESS_COUNTS", 40);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let tally = [const { AtomicU64::new(0) }; 3];
    for_each_seed(first, count, 4, |seed| {
        let protocol = counting::Protocol::random(&mut Rng::new(seed));
        let source = protocol.source();
        let texts: Vec<String> = protocol.claims.iter().map(|c| c.0.clone()).collect();
        let blind = control::blind(seed % 4 != 0);
        let pinned = control::covers(&parse(&source), 20_000_000, &texts, seed % 2 == 0);
        drop(blind);
        let Some(pinned) = pinned else { return };
        for ((text, claim), pinned) in protocol.claims.iter().zip(pinned) {
            let broken = |sizes: std::ops::RangeInclusive<usize>| sizes.into_iter().find(|n| !protocol.holds(*claim, *n, 20_000));
            tally[1].fetch_add(u64::from(broken(1..=3).is_some()), Ordering::Relaxed);
            let Some(pinned) = pinned else { continue };
            tally[0].fetch_add(1, Ordering::Relaxed);
            tally[2].fetch_add(u64::from(protocol.near_the_end()), Ordering::Relaxed);
            let run = if pinned { broken(2..=2) } else { broken(1..=4) };
            assert!(run.is_none(), "seed {seed}: `{text}` is proved, and a run of {run:?} processes breaks it\n{source}");
        }
    });
    let [proved, false_claims, near] = tally.map(AtomicU64::into_inner);
    println!("counts: {count} programs, {proved} claims proved, {near} of them near the end of a word, {false_claims} are false");
    assert!(proved * 20 > count && false_claims > 0, "too few to mean anything: {proved}, {false_claims} of {count}");
}

/// A quantifier over a range, and a literal whose type its use decides, must mean the same to the
/// proof and to a run wherever they stand. Three programs in four are proved without a look at a
/// real run, which would hide a proof that is wrong.
#[test]
fn an_expression_means_the_same_in_every_place() {
    let count = setting("DANGER_SOUNDNESS_PLACES", 60);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let wrong = std::sync::Mutex::new(Vec::new());
    let refused = std::sync::Mutex::new(std::collections::BTreeMap::<String, u64>::new());
    let tally = [const { AtomicU64::new(0) }; 2];
    for_each_seed(first, count, 4, |seed| {
        let placed = placing::Placed::random(&mut Rng::new(seed));
        if !placed.starts() {
            return;
        }
        let source = placed.source();
        let blind = control::blind(seed % 4 != 0);
        let answers = control::answered(&parse(&source), 20_000_000);
        drop(blind);
        let answers = match answers {
            Ok(answers) => answers,
            Err(why) => {
                let key = why.split_once(": ").map_or(why.clone(), |(_, what)| what.split(';').next().unwrap_or(what).to_owned());
                *refused.lock().unwrap().entry(key).or_insert(0) += 1;
                return;
            }
        };
        let (here, anywhere) = (placed.broken(true), placed.broken(false));
        tally[1].fetch_add(anywhere.iter().filter(|b| b.somehow()).count() as u64, Ordering::Relaxed);
        for (k, limits) in answers.into_iter().enumerate().filter_map(|(k, a)| Some((k, a?))) {
            tally[0].fetch_add(1, Ordering::Relaxed);
            if (if limits.pinned { &here } else { &anywhere })[k].despite(limits.given) {
                wrong.lock().unwrap().push(format!("seed {seed}: `c{k}` is proved but for {limits:?}, and a run breaks it\n{source}"));
            }
        }
    });
    let [proved, lies] = tally.map(AtomicU64::into_inner);
    let wrong = wrong.into_inner().unwrap();
    let refused = refused.into_inner().unwrap();
    println!("places: {count} programs, {proved} claims proved, {lies} are false, refused: {refused:#?}");
    assert!(wrong.is_empty(), "{} of them are false\n{}", wrong.len(), wrong.join("\n"));
    assert!(proved * 20 > count && lies > 0, "too few to mean anything: {proved}, {lies} of {count}");
}

/// A search whose outcome the engine does not know must not count as one, in a step or at any
/// position of a claim.
#[test]
fn searches_of_unknown_ranges_prove_nothing_false() {
    let count = setting("DANGER_SOUNDNESS_SEARCHES", 150);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let tally = [const { AtomicU64::new(0) }; 4];
    for_each_seed(first, count, 4, |seed| {
        let program = searches::Program::random(&mut Rng::new(seed));
        let source = program.source();
        let mut parsed = parse(&source);
        parsed.apply_model(None).unwrap();
        let (panics, overflows) = program.faults();
        for proof in control::findings(&parsed, 4_000_000).into_iter().filter_map(|f| f.certificate) {
            let broken = match proof.kind {
                Kind::Panic => panics,
                Kind::Overflow => overflows,
                _ => continue,
            };
            tally[3].fetch_add(1, Ordering::Relaxed);
            assert!(!broken, "seed {seed}: {proof:?} is proved, and a run breaks it\n{source}");
        }
        let blind = control::blind(seed % 4 != 0);
        let (settled, stopped) = control::proofs(&parse(&source), 4_000_000, "has to be exact");
        drop(blind);
        tally[2].fetch_add(u64::from(stopped), Ordering::Relaxed);
        for k in 0..program.claims.len() {
            tally[1].fetch_add(u64::from(!program.holds(k, true)), Ordering::Relaxed);
            let Some(wraps) = settled.get(&format!("c{k}")) else { continue };
            tally[0].fetch_add(1, Ordering::Relaxed);
            assert!(program.holds(k, *wraps), "seed {seed}: `c{k}` is proved, and a run breaks it\n{source}");
        }
    });
    let [proved, lies, refused, clean] = tally.map(AtomicU64::into_inner);
    println!("searches: {count} programs, {refused} refused, {proved} claims proved, {lies} are false, {clean} times no panic or no overflow");
    assert!(proved * 20 > count && lies > 0 && refused * 20 <= count && clean * 20 > count, "too few to mean anything: {proved}, {lies}, {refused} of {count}");
}

/// Holds the claims that one proof attempt settles, or says that a run breaks, against every run
/// with up to three processes in each set. Counts the proofs by claim, then those that cover
/// every number of processes and rest on nothing.
fn hold(seed: u64, tally: &[AtomicU64; 6]) {
    let program = faults::Program::random(&mut Rng::new(seed));
    let claim = |id: &str| faults::CLAIMS.iter().position(|c| *c == id).unwrap();
    let source = program.source();
    let mut parsed = parse(&source);
    parsed.apply_model(None).unwrap();
    let findings = control::findings(&parsed, 60_000_000);
    let runs = |wraps: bool| (0..4).map(|n| (n, program.run(n, wraps, false, 20_000))).collect::<Vec<_>>();
    let (wrapping, stopping) = (runs(true), runs(false));
    let certificates: Vec<&Certificate> = findings.iter().filter_map(|f| f.certificate.as_ref()).collect();
    for proof in certificates {
        let limited = source.contains("constraint");
        assert!(limited || proof.assumptions.is_empty(), "seed {seed}: {proof:?}");
        let held = proof.params.iter().any(|(_, scope)| *scope != ParamScope::Every);
        let until = proof.arithmetic != Arithmetic::Wraps;
        for (n, seen) in if until { &stopping } else { &wrapping } {
            if held && *n != faults::MODEL {
                continue;
            }
            let broken = match proof.kind {
                Kind::Panic => seen.panic,
                Kind::Overflow => seen.overflow || seen.unseen,
                Kind::Deadlock => seen.deadlock,
                Kind::Invariant => seen.broken[claim(&proof.invariant)],
                _ => false,
            };
            assert!(!broken, "seed {seed}: {proof:?} is proved, and a run with N = {n} breaks it\n{source}");
        }
        let slot = match proof.kind {
            Kind::Panic => 0,
            Kind::Overflow => 1,
            Kind::Deadlock => 2,
            Kind::Invariant => 3,
            _ => continue,
        };
        tally[slot].fetch_add(1, Ordering::Relaxed);
        if !held && !until && proof.outlives_panics {
            tally[4].fetch_add(1, Ordering::Relaxed);
        }
    }
    for about in findings.iter().filter_map(|f| f.subject.as_ref()).filter(|s| control::breaks(s)) {
        let size = about.run.iter().flatten().find(|(name, _)| name == "N").map_or(5, |(_, n)| *n);
        if about.elsewhere && size > crate::search::LARGE {
            continue;
        }
        let cut = std::cell::Cell::new(false);
        let shows = |wraps: &faults::Seen, stops: &faults::Seen| {
            cut.set(cut.get() || wraps.cut);
            match about.kind {
                Kind::Panic => wraps.panic,
                Kind::Overflow => wraps.overflow,
                Kind::Deadlock => wraps.deadlock || stops.deadlock,
                Kind::Invariant => wraps.broken[claim(&about.id)] || stops.broken[claim(&about.id)],
                _ => true,
            }
        };
        let mut small = wrapping.iter().zip(&stopping).filter(|((n, _), _)| about.elsewhere || *n == faults::MODEL);
        let shown = small.any(|((_, wraps), (_, stops))| shows(wraps, stops));
        let larger = |n: u8| shows(&program.run(n, true, false, 200_000), &program.run(n, false, false, 200_000));
        let shown = shown || (about.elsewhere && (4..=size.max(5) as u8).any(larger));
        assert!(shown || cut.get(), "seed {seed}: no run shows {about:?}\n{source}");
        tally[5].fetch_add(u64::from(shown), Ordering::Relaxed);
    }
}

/// The checker of the program with these values of its params.
/// The program with these values for its params.
fn valued(source: &str, values: &[(String, u64)]) -> crate::ast::Program {
    let mut program = parse(source);
    let mut chosen = program.models.iter().find(|m| m.name.is_none()).cloned().unwrap_or(crate::ast::ModelConfig { name: None, values: Vec::new(), constraints: Vec::new(), line: 0 });
    for (name, v) in values {
        chosen.values.retain(|(n, _)| n != name);
        chosen.values.push((name.clone(), crate::sugar::toks(&v.to_string(), 0)));
    }
    program.models = vec![chosen];
    program
}

fn checker(source: &str, values: &[(String, u64)]) -> String {
    let mut program = valued(source, values);
    let constraints = program.apply_model(None).unwrap();
    let (symbols, infos) = crate::sema::analyze(&program).unwrap();
    crate::model::generated(&program, &symbols, &infos, &constraints, "random", None).unwrap()
}

#[test]
fn a_run_that_the_interpreter_repeats_is_one_of_the_program() {
    let count = setting("DANGER_SOUNDNESS_REPLAYS", 150);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let (mut named, mut repeated) = (0, 0);
    for seed in first..first + count {
        let program = Program::random(&mut Rng::new(seed), true);
        if !program.starts_true() {
            continue;
        }
        let source = program.source();
        let found = control::findings(&parse(&source), 1_000_000);
        for about in found.iter().filter_map(|f| f.subject.as_ref()).filter(|s| s.run.is_some() && !s.movers.is_empty()) {
            named += 1;
            let text = checker(&source, about.run.as_ref().unwrap());
            for movers in [&about.movers[..], &about.movers[..about.movers.len() / 2]] {
                let answer = crate::interpret::replayed(&text, &[], movers, &about.id);
                let broken = !matches!(program.run(true, 60_000), Outcome::Holds { .. }) || program.run(false, 60_000) == Outcome::Broken;
                assert!(answer != Ok(true) || broken, "seed {seed}: no run shows {about:?}\n{source}");
                if movers.len() < about.movers.len() {
                    continue;
                }
                repeated += u32::from(answer == Ok(true));
                if answer != Ok(true) {
                    println!("seed {seed}: {answer:?} {about:?}\n{source}");
                }
            }
        }
    }
    println!("replays: {named} runs named, {repeated} repeated");
    assert!(named > 5 && repeated * 10 >= named * 9, "the interpreter repeats only {repeated} of {named} runs");
}

/// Five counters that nothing bounds: no search from the first state gets as deep as the run.
#[test]
fn a_deep_run_is_repeated_by_its_own_steps() {
    let mut source = String::new();
    for name in ["a", "b", "c", "d", "e"] {
        source += &format!("shared {name}: u8 = 0;\nproc p{name} {{ loop {{ let x = load {name}; if x < 200 {{ store {name} = x + 1; }} }} }}\n");
    }
    source += "invariant small: a < 40;\n";
    let found = control::findings(&parse(&source), 60_000_000);
    let about = found.iter().filter_map(|f| f.subject.as_ref()).find(|s| s.id == "small").unwrap();
    assert!(about.run.is_some() && about.movers.len() > 80, "{about:?}");
    let text = checker(&source, &[]);
    let begun = std::time::Instant::now();
    assert_eq!(crate::interpret::replayed(&text, &[], &about.movers, "small"), Ok(true));
    println!("{} steps in {:?}", about.movers.len(), begun.elapsed());
    let last = about.movers.iter().rposition(|m| m == "pa").unwrap();
    assert_eq!(crate::interpret::replayed(&text, &[], &about.movers[..last], "small"), Ok(false), "the last step of `pa` is what breaks it");
}

#[test]
fn settled_builtin_claims_hold_in_every_run() {
    let count = setting("DANGER_SOUNDNESS_FAULTS", 40);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let tally = [const { AtomicU64::new(0) }; 6];
    for_each_seed(first, count, 2, |seed| hold(seed, &tally));
    let [panic, overflow, deadlock, invariant, whole, real] = tally.map(AtomicU64::into_inner);
    println!("faults: {count} programs, proved: {panic} panic, {overflow} overflow, {deadlock} deadlock, {invariant} invariant, {whole} of them outright; {real} shown to break");
    for proved in [panic, overflow, deadlock, invariant, real] {
        assert!(proved * 20 > count, "too few proofs to mean anything");
    }
}

/// In one state of this program `c0` reads past the end of an array and `c1` shifts by too much. A proof
/// up to the first overflow says nothing of that state, though a run that goes on breaks `c0` there.
#[test]
fn a_claim_that_panics_where_another_overflows_is_past_what_a_proof_covers() {
    let placed = placing::Placed::random(&mut Rng::new(2_200_190));
    assert!(placed.reached(false, true, false).broken[0]);
    assert!(!placed.reached(false, false, false).broken[0]);
}

/// Here the claim that shifts by too much has a quantifier. Only a proof up to the first overflow ends there.
#[test]
fn a_claim_with_a_quantifier_that_overflows_ends_only_a_proof_up_to_there() {
    let placed = placing::Placed::random(&mut Rng::new(3_200_111));
    assert!(placed.reached(false, false, false).panic);
    assert!(!placed.reached(false, false, true).panic);
}

/// The same programs, with every claim that a program makes by itself.
#[test]
fn builtin_claims_mean_the_same_in_every_place() {
    let count = setting("DANGER_SOUNDNESS_PLACES", 60);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let tally = [const { AtomicU64::new(0) }; 6];
    let add = |slot: usize| _ = tally[slot].fetch_add(1, Ordering::Relaxed);
    for_each_seed(first, count, 2, |seed| {
        let placed = placing::Placed::random(&mut Rng::new(seed));
        if !placed.starts() {
            return;
        }
        let source = placed.source();
        let mut parsed = parse(&source);
        parsed.apply_model(None).unwrap();
        for finding in control::findings(&parsed, 20_000_000) {
            if let Some(proof) = &finding.certificate {
                let pinned = proof.params.iter().any(|(_, scope)| *scope != ParamScope::Every);
                let runs = placed.reached(pinned, false, proof.arithmetic == Arithmetic::UntilOverflow);
                let (slot, broken) = match proof.kind {
                    Kind::Panic => (0, runs.panic),
                    Kind::Overflow => (1, runs.overflow),
                    Kind::Invariant => (2, runs.broken[proof.invariant[1..].parse::<usize>().unwrap()]),
                    _ => continue,
                };
                add(slot);
                assert!(!broken, "seed {seed}: {proof:?} is proved, and a run breaks it\n{source}");
            }
            if let Some(about) = finding.subject.as_ref().filter(|s| control::breaks(s)) {
                let runs = placed.reached(!about.elsewhere, true, false);
                let shown = match about.kind {
                    Kind::Panic => runs.panic,
                    Kind::Overflow => runs.overflow,
                    Kind::Invariant => runs.broken[about.id[1..].parse::<usize>().unwrap()],
                    _ => continue,
                };
                add(if shown { 3 } else { 5 });
                assert!(shown || about.elsewhere, "seed {seed}: no run shows {about:?}\n{source}");
            }
        }
        add(4);
    });
    let [panic, overflow, invariant, real, ran, far] = tally.map(AtomicU64::into_inner);
    println!("places: {ran} programs, proved: {panic} panic, {overflow} overflow, {invariant} invariant; {real} shown to break, {far} said to at other values");
    for proved in [panic, overflow, invariant] {
        assert!(proved * 20 > ran, "too few proofs to mean anything");
    }
}

/// A set or a network that a proof knows only in part must mean the same to it as to a run,
/// wherever it is asked about. Three programs in four are proved without a look at a real run,
/// which would hide a proof that is wrong.
#[test]
fn sets_and_messages_mean_the_same_in_every_place() {
    let count = setting("DANGER_SOUNDNESS_TELLING", 60);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let budget = setting("DANGER_SOUNDNESS_BUDGET", 20_000_000);
    let wrong = std::sync::Mutex::new(Vec::new());
    let refused = std::sync::Mutex::new(std::collections::BTreeMap::<String, u64>::new());
    let tally = [const { AtomicU64::new(0) }; 2];
    for_each_seed(first, count, 4, |seed| {
        let telling = telling::Telling::random(&mut Rng::new(seed));
        let source = telling.source();
        let blind = control::blind(seed % 4 != 0);
        let answers = control::answered(&parse(&source), budget);
        drop(blind);
        let answers = match answers {
            Ok(answers) => answers,
            Err(why) => {
                let what = why.rsplit(" computes with ").next().unwrap_or(&why);
                *refused.lock().unwrap().entry(what.split(';').next().unwrap_or(what).to_owned()).or_insert(0) += 1;
                return;
            }
        };
        let Some(here) = telling.broken(true, 100_000) else { return };
        let anywhere = telling.broken(false, 100_000).unwrap_or_else(|| here.clone());
        tally[1].fetch_add(anywhere.iter().filter(|b| b.despite(true)).count() as u64, Ordering::Relaxed);
        for (k, limits) in answers.into_iter().enumerate().filter_map(|(k, a)| Some((k, a?))) {
            tally[0].fetch_add(1, Ordering::Relaxed);
            if (if limits.pinned { &here } else { &anywhere })[k].despite(limits.given[1]) {
                wrong.lock().unwrap().push(format!("seed {seed}: `c{k}` is proved but for {limits:?}, and a run breaks it\n{source}"));
            }
        }
    });
    let [proved, lies] = tally.map(AtomicU64::into_inner);
    let wrong = wrong.into_inner().unwrap();
    let refused = refused.into_inner().unwrap();
    println!("sets and messages: {count} programs, {proved} claims proved, {lies} are false, refused: {refused:#?}");
    assert!(wrong.is_empty(), "{} of them are false\n{}", wrong.len(), wrong.join("\n"));
    assert!(proved * 20 > count && lies > 0, "too few to mean anything: {proved}, {lies} of {count}");
}

/// A process may take a lock at once when another releases it, before that one goes on. With fine
/// steps a release waits until the step is over, which no claim can tell from the moment before it.
#[test]
fn proofs_hold_right_after_a_release() {
    right_after_a_release(regions::Program::source);
}

#[test]
fn proofs_about_an_array_of_locks_hold_right_after_a_release() {
    right_after_a_release(regions::Program::arrays);
}

fn right_after_a_release(written: fn(&regions::Program) -> String) {
    let count = setting("DANGER_SOUNDNESS_REGIONS", 80);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let budget = setting("DANGER_SOUNDNESS_BUDGET", 3_000_000);
    let tally = [const { AtomicU64::new(0) }; 4];
    for_each_seed(first, count, 4, |seed| {
        let program = regions::Program::random(&mut Rng::new(seed));
        let source = written(&program);
        let (Some(seen), Some(coarse)) = (program.run(true, 60_000), program.run(false, 60_000)) else { return };
        tally[2].fetch_add(seen.broken.iter().filter(|b| **b).count() as u64, Ordering::Relaxed);
        tally[3].fetch_add(seen.broken.iter().zip(&coarse.broken).filter(|(fine, coarse)| **fine && !**coarse).count() as u64, Ordering::Relaxed);
        let blind = control::blind(seed % 4 != 0);
        let answers = [control::answered(&parse(&source), budget), control::answered(&split(&source), budget)];
        drop(blind);
        for (slot, answers) in answers.into_iter().enumerate() {
            let answers = answers.unwrap_or_else(|why| {
                assert!(why.contains("work limit"), "seed {seed}: {why}\n{source}");
                Vec::new()
            });
            for (k, _) in answers.iter().enumerate().filter(|(_, a)| a.is_some()) {
                tally[slot].fetch_add(1, Ordering::Relaxed);
                assert!(!seen.broken[k], "seed {seed}: `c{k}` is proved, and a run breaks it\n{source}");
            }
        }
    });
    let [proved, fine, lies, hidden] = tally.map(AtomicU64::into_inner);
    println!("regions: {count} programs, {proved} claims proved, {fine} with fine steps, {lies} are false, {hidden} of them only right after a release");
    assert!(proved * 10 > count && fine * 10 > count && hidden * 20 > count, "too few to mean anything: {proved}, {hidden} of {count}");
}

/// A proof knows a set or a network only at the members and messages that it names, so a panic, an
/// overflow or a deadlock may hide behind the rest. What it says of them must hold in every run.
#[test]
fn builtin_claims_hold_beside_sets_and_messages() {
    let count = setting("DANGER_SOUNDNESS_BESIDE", 18);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let budget = setting("DANGER_SOUNDNESS_BUDGET", 20_000_000);
    let proved = [const { AtomicU64::new(0) }; 3];
    let broken = [const { AtomicU64::new(0) }; 3];
    let slot = |kind: Kind| [Kind::Panic, Kind::Overflow, Kind::Deadlock].iter().position(|k| *k == kind);
    let certificates = |source: &str| {
        let mut parsed = parse(source);
        parsed.apply_model(None).unwrap();
        control::findings(&parsed, budget).into_iter().filter_map(|f| f.certificate).collect::<Vec<_>>()
    };
    let check_seed = |seed: u64| {
        let mut rng = Rng::new(seed);
        let mut program = messages::Program::random(&mut rng, seed.is_multiple_of(2));
        for _ in 0..if seed.is_multiple_of(3) { 0 } else { 12 } {
            if !program.faults(2_000).1 {
                break;
            }
            program = messages::Program::random(&mut rng, seed.is_multiple_of(2));
        }
        let (panics, stuck) = program.faults(20_000);
        let faults = [panics, false, stuck];
        let source = program.patient();
        (0..3).for_each(|k| {
            broken[k].fetch_add(u64::from(faults[k]), Ordering::Relaxed);
        });
        for proof in certificates(&source) {
            let Some(k) = slot(proof.kind) else { continue };
            proved[k].fetch_add(1, Ordering::Relaxed);
            assert!(!faults[k], "messages, seed {seed}: {proof:?} is proved, and a run breaks it\n{source}");
        }
        let telling = telling::Telling::random(&mut Rng::new(seed));
        let (Some(here), Some(anywhere)) = (telling.faults(true, 50_000), telling.faults(false, 50_000)) else { return };
        let source = telling.source();
        broken[0].fetch_add(u64::from(anywhere.0 != telling::Broken::default()), Ordering::Relaxed);
        broken[1].fetch_add(u64::from(anywhere.1), Ordering::Relaxed);
        for proof in certificates(&source) {
            let Some(k) = slot(proof.kind) else { continue };
            let held = proof.params.iter().any(|(_, scope)| *scope != ParamScope::Every);
            let (panics, overflows) = if held { here } else { anywhere };
            let faults = [panics.despite(proof.arithmetic != Arithmetic::Wraps), overflows, false];
            proved[k].fetch_add(u64::from(k < 2), Ordering::Relaxed);
            assert!(!faults[k], "telling, seed {seed}: {proof:?} is proved, and a run breaks it\n{source}");
        }
    };
    for_each_seed(first, count, 4, check_seed);
    let mut ran = count;
    for seed in first + count..first + 6 * count {
        if proved.iter().chain(&broken).all(|n| n.load(Ordering::Relaxed) > 0) {
            break;
        }
        check_seed(seed);
        ran += 1;
    }
    let proved = proved.map(AtomicU64::into_inner);
    let broken = broken.map(AtomicU64::into_inner);
    println!("built-in claims beside sets and messages: {ran} programs of each kind, {proved:?} proved of no panic, no overflow and no deadlock, {broken:?} broken");
    assert!(proved.iter().all(|n| *n > 0) && broken.iter().all(|n| *n > 0), "too few to mean anything: {proved:?}, {broken:?} of {ran}");
}

/// The programs that `mir_agrees` runs are what `covered` lists, except for claims about messages.
#[test]
fn a_pass_of_the_mir_explorer_can_stand_for_what_is_compared() {
    let mut covered = [0; 3];
    for seed in 0..400 {
        let mut rng = Rng::new(seed);
        let orders = (0..50).find_map(|_| orders::Program::random(&mut rng, 1_500)).unwrap().0;
        let sources = [regions::Program::random(&mut Rng::new(seed)).source(), messages::Program::random(&mut Rng::new(seed), false).source(), orders.source()];
        for (source, covered) in sources.iter().zip(&mut covered) {
            match crate::covered::first_uncovered(source) {
                None => *covered += 1,
                Some(what) => assert!(what.starts_with("what was sent"), "seed {seed}: {what}\n{source}"),
            }
        }
    }
    assert!(covered.iter().all(|n| *n > 100), "{covered:?}");
}

/// Each name leads to the number that it stands for, however the code came to it.
#[test]
fn a_reference_with_many_names_is_still_one() {
    let count = setting("DANGER_SOUNDNESS_NAMES", 60);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let (mut proved, mut refuted) = (0, 0);
    for seed in first..first + count {
        let named = naming::Named::random(&mut Rng::new(seed));
        let holds = |ends: [[u8; 2]; 2]| {
            let source = named.source(ends);
            let blind = control::blind(seed % 4 != 0);
            let answers = control::answered(&parse(&source), 100_000_000);
            drop(blind);
            answers.unwrap_or_else(|e| panic!("seed {seed}: {e}\n{source}"))[0].is_some()
        };
        let ends = named.ends();
        proved += u64::from(holds(ends));
        if ends[0] != ends[1] {
            for part in ends {
                assert!(!holds([part; 2]), "seed {seed}: it may end otherwise than {part:?}\n{}", named.source([part; 2]));
            }
            refuted += 1;
        }
    }
    println!("names: {count} programs, {proved} proved, {refuted} with two ends");
    assert!(proved * 10 > count * 9 && refuted * 5 > count, "too few to mean anything: {proved}, {refuted} of {count}");
}

/// A proof about a spec, or beside a refinement, speaks of what the explorer computes: the spec's own
/// runs, and every action from each state that the program's stands for.
#[test]
fn a_spec_is_proved_as_it_runs() {
    let count = setting("DANGER_SOUNDNESS_SPECS", 60);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let (mut proved, mut lies, mut clean, mut faulty, mut refused) = (0, 0, 0, 0, 0);
    for seed in first..first + count {
        let made = refining::Refining::random(&mut Rng::new(seed));
        let source = made.source();
        let program = parse(&source);
        let check = |program: &crate::ast::Program, holds: &[bool], faults: &std::collections::HashSet<refining::Fault>| {
            let blind = control::blind(seed % 4 != 0);
            let found = control::findings(program, 4_000_000);
            drop(blind);
            let mut counts = (0, 0);
            for proof in found.into_iter().filter_map(|f| f.certificate) {
                let (fault, other, id) = match proof.kind {
                    Kind::Panic => (refining::Fault::Panic, refining::Fault::Overflow, "overflow"),
                    Kind::Overflow => (refining::Fault::Overflow, refining::Fault::Panic, "panic"),
                    Kind::Invariant => {
                        let k: usize = proof.invariant[1..].parse().unwrap();
                        assert!(holds[k], "seed {seed}: `c{k}` is proved, and a run breaks it\n{source}");
                        counts.0 += 1;
                        continue;
                    }
                    _ => continue,
                };
                let excused = proof.given.iter().any(|g| g == id) && faults.contains(&other);
                assert!(excused || !faults.contains(&fault), "seed {seed}: {proof:?} is proved, and a run breaks it\n{source}");
                counts.1 += 1;
            }
            counts
        };
        let beside = made.faults();
        faulty += u64::from(!beside.is_empty());
        clean += check(&program, &[], &beside).1;
        let Ok(alone) = crate::spec_proof::lower(&program, &program.specs[0]) else {
            refused += 1;
            continue;
        };
        let (holds, faults) = made.run();
        lies += holds.iter().filter(|h| !**h).count();
        proved += check(&alone, &holds, &faults).0;
    }
    println!("specs: {count} programs, {proved} claims proved, {lies} are false, {clean} times no panic or no overflow beside a refinement, {faulty} have one, {refused} refused");
    assert!(proved * 5 > count && lies > 0 && clean * 5 > count && faulty * 5 > count && refused * 3 < count * 2, "too few to mean anything: {proved}, {lies}, {clean}, {faulty}, {refused} of {count}");
}

/// An answer that is proved to come at last does so in every fair run of the explorer, whatever the
/// number of processes.
#[test]
fn a_promise_that_is_proved_is_kept_in_every_fair_run() {
    let count = setting("DANGER_SOUNDNESS_PROMISES", 100);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let tally = [const { AtomicU64::new(0) }; 4];
    for_each_seed(first, count, 4, |seed| {
        let made = waiting::Waiting::random(&mut Rng::new(seed));
        let blind = control::blind(seed % 4 != 0);
        let found = control::findings(&parse(&made.source), 4_000_000);
        drop(blind);
        let proof = found.into_iter().filter_map(|f| f.certificate).find(|c| c.kind == Kind::LeadsTo);
        let every = proof.as_ref().is_some_and(|p| p.params.iter().all(|(_, s)| *s == ParamScope::Every));
        let mut kept = true;
        for n in if made.sized && every { 1..=3 } else { 2..=2 } {
            let values = if made.sized { vec![("N".to_owned(), n)] } else { Vec::new() };
            let said = crate::audit::judged(&valued(&made.source, &values)).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", made.source));
            let broken = said.lines().any(|l| l.starts_with("original\tbroken\tp\t"));
            assert!(proof.is_none() || !broken, "seed {seed}: {proof:?} is proved, and a fair run of {n} breaks it\n{}", made.source);
            kept &= said.starts_with("original\tpass");
            tally[3].fetch_add(u64::from(broken), Ordering::Relaxed);
        }
        if kept && proof.is_none() {
            println!("seed {seed}: kept, and not proved\n{}", made.source);
        }
        tally[0].fetch_add(u64::from(proof.is_some()), Ordering::Relaxed);
        tally[1].fetch_add(u64::from(proof.is_some() && made.sized && every), Ordering::Relaxed);
        tally[2].fetch_add(u64::from(kept), Ordering::Relaxed);
    });
    let [proved, sized, kept, broken] = tally.map(AtomicU64::into_inner);
    println!("promises: {count} programs, {proved} proved, {sized} for every number of processes, {kept} kept, {broken} broken");
    assert!(proved * 10 > count && sized * 40 > count && broken * 10 > count, "too few to mean anything: {proved}, {sized}, {broken} of {count}");
}

/// Where locks are taken inside locks and `deadlock` is proved, no run of the explorer ends with every
/// process waiting, whatever the number of processes and the length of the array.
#[test]
fn locks_that_are_proved_free_of_deadlock_are_so_in_every_run() {
    let count = setting("DANGER_SOUNDNESS_LOCKS", 12);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let tally = [const { AtomicU64::new(0) }; 3];
    for_each_seed(first, count, 4, |seed| {
        let made = locking::Locking::random(&mut Rng::new(seed));
        let blind = control::blind(seed % 4 != 0);
        let found = control::findings(&parse(&made.source), 1_000_000_000);
        drop(blind);
        let open: Vec<String> = found.iter().filter(|f| f.subject.as_ref().is_some_and(|s| s.id == "deadlock")).map(|f| f.message.clone()).collect();
        let proof = found.into_iter().filter_map(|f| f.certificate).find(|c| c.invariant == "deadlock" && c.given.is_empty());
        let every = |name: &str| proof.as_ref().is_some_and(|p| p.params.iter().all(|(n, s)| n != name || *s == ParamScope::Every));
        let mut free = true;
        for (n, l) in [(1, 2), (2, 2), (2, 3), (3, 2)] {
            if (n != 2 && !every("N")) || (made.long && l != 2 && !every("L")) || (!made.long && l == 3) {
                continue;
            }
            let mut values = vec![("N".to_owned(), n)];
            values.extend(made.long.then(|| ("L".to_owned(), l)));
            let said = crate::audit::judged(&valued(&made.source, &values)).unwrap_or_else(|e| panic!("seed {seed}: {e}\n{}", made.source));
            let stuck = said.lines().any(|l| l.starts_with("original\tbroken\tdeadlock\t"));
            assert!(proof.is_none() || !stuck, "seed {seed}: {proof:?} is proved, and a run of {n} with {l} locks ends in a deadlock\n{}", made.source);
            free &= !stuck;
        }
        if free && proof.is_none() {
            println!("seed {seed}: free, and not proved: {open:?}\n{}", made.source);
        }
        tally[0].fetch_add(u64::from(proof.is_some()), Ordering::Relaxed);
        tally[1].fetch_add(u64::from(proof.is_some() && made.long && every("L")), Ordering::Relaxed);
        tally[2].fetch_add(u64::from(!free), Ordering::Relaxed);
    });
    let [proved, long, stuck] = tally.map(AtomicU64::into_inner);
    println!("locks: {count} programs, {proved} proved, {long} for every length of the array, {stuck} can deadlock");
    assert!(proved * 10 > count && long * 20 > count && stuck * 10 > count, "too few to mean anything: {proved}, {long}, {stuck} of {count}");
}

/// A program whose weak accesses are said not to race has no race in any interleaving, at 1, 2 and 3
/// processes. `DANGER_SOUNDNESS_RACES` widens the search.
#[test]
fn accesses_that_are_proved_not_to_race_never_do() {
    if !crate::formal::live_z3() {
        return;
    }
    let count = setting("DANGER_SOUNDNESS_RACES", 24);
    let first = setting("DANGER_SOUNDNESS_SEED", 9000);
    let found = [const { AtomicU64::new(0) }; 3];
    for_each_seed(first, count, 4, |seed| {
        let program = racing::Racing::random(&mut Rng::new(seed));
        let source = program.source();
        let races: Vec<Option<bool>> = (1..=3).map(|n| program.races(n, 60_000)).collect();
        let Some(proofs) = control::calm(&parse(&source)) else { return };
        let every = |c: &Certificate| c.params.iter().all(|(_, s)| *s == ParamScope::Every);
        let covered = |n: usize| !proofs.is_empty() && proofs.iter().all(|c| every(c) || n == 2);
        for (n, raced) in races.iter().enumerate() {
            assert!(!covered(n + 1) || *raced != Some(true), "seed {seed}: no race of {} processes is claimed, and an interleaving has one\n{source}\n{proofs:?}", n + 1);
        }
        let calm = !proofs.is_empty();
        let kind = if calm { 0 } else { usize::from(races.contains(&Some(true))) + 1 };
        if kind == 1 {
            println!("seed {seed}: not proved, and no run of up to 3 processes races: {races:?}\n{source}");
        }
        found[kind].fetch_add(1, Ordering::Relaxed);
    });
    let [calm, open, racy] = found.map(AtomicU64::into_inner);
    println!("{count} programs: {calm} proved free of races, {open} open, {racy} with a race");
    assert!(calm > 0 && racy > 0, "the programs tell nothing apart");
}

#[test]
fn loops_that_count_never_prove_a_false_claim() {
    if !crate::formal::live_z3() {
        return;
    }
    let count = setting("DANGER_SOUNDNESS_LOOPS", 48);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let budget = setting("DANGER_SOUNDNESS_BUDGET", 6_000_000);
    let broken_tested = [const { AtomicU64::new(0) }; 4];
    let holding_proved = AtomicU64::new(0);
    for_each_seed(first, count, 4, |seed| {
        let family = (seed % 4) as usize;
        let made = looping::Looping::random_family(&mut Rng::new(seed), family);
        let source = made.source();
        let eval = made.evaluate();
        if !eval.raw_claim_holds {
            broken_tested[eval.family].fetch_add(1, Ordering::Relaxed);
        }
        let blind = control::blind(seed % 2 == 0);
        let found = control::findings(&parse(&source), budget);
        drop(blind);
        for cert in found.into_iter().filter_map(|f| f.certificate) {
            match cert.kind {
                Kind::Invariant => {
                    if cert.outlives_panics && (cert.arithmetic == Arithmetic::Wraps || !eval.overflows) {
                        assert!(
                            eval.raw_claim_holds,
                            "seed {seed} family {}: proved `{}` ({cert:?}), eval={eval:?}\n{source}",
                            eval.family, cert.invariant
                        );
                        if eval.raw_claim_holds {
                            holding_proved.fetch_add(1, Ordering::Relaxed);
                        }
                    }
                }
                Kind::Panic => {
                    let excused = cert.given.iter().any(|g| g == "overflow") && eval.overflows;
                    assert!(
                        excused || !eval.inv_panics,
                        "seed {seed} family {}: proved panic-free ({cert:?}), eval={eval:?}\n{source}",
                        eval.family
                    );
                }
                Kind::Overflow => {
                    let excused = cert.given.iter().any(|g| g == "panic") && eval.inv_panics;
                    assert!(
                        excused || !eval.overflows,
                        "seed {seed} family {}: proved overflow-free ({cert:?}), eval={eval:?}\n{source}",
                        eval.family
                    );
                }
                _ => {}
            }
        }
    });
    let broken = broken_tested.map(AtomicU64::into_inner);
    let proved = holding_proved.into_inner();
    println!("loops: {count} programs, broken tested per family={broken:?}, holding proved={proved}");
    for (family, &n) in broken.iter().enumerate() {
        assert!(n > 0, "family {family} tested no broken claims");
    }
    assert!(proved > 0, "loops: no holding claims proved");
}
