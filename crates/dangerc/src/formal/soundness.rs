//! Holds every proof the engines accept against an exhaustive run of the program.

#[path = "../../tests/support/programs.rs"]
mod programs;
mod counting;
mod placing;
mod searches;

#[path = "../../tests/support/messages.rs"]
mod messages;
#[path = "../../tests/support/telling.rs"]
mod telling;

use super::{Severity, claims, control, inductive, unbounded};
use crate::{lexer, parser};
use danger_rt::claims::Status;
use programs::{Outcome, Program, Rng};
use std::sync::atomic::{AtomicU64, Ordering};

/// `DANGER_SOUNDNESS_PROGRAMS` and `DANGER_SOUNDNESS_SEED` widen the search.
fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).ok().map_or(default, |v| v.parse().unwrap())
}

fn parse(source: &str) -> crate::ast::Program {
    parser::parse(lexer::lex(source).unwrap()).unwrap_or_else(|e| panic!("{e:?}\n{source}"))
}

/// Counts the proofs among `count` programs. `proves` says whether one covers runs whose
/// arithmetic wraps.
fn sweep(name: &str, count: u64, workers: usize, proves: impl Fn(&crate::ast::Program) -> Option<bool> + Sync) -> u64 {
    assert!(
        std::process::Command::new("z3").arg("--version").output().is_ok_and(|o| o.status.success()),
        "install z3 and put it on PATH: without it this test checks nothing"
    );
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let (next, accepted, unfinished) = (AtomicU64::new(first), AtomicU64::new(0), AtomicU64::new(0));
    let workers = std::thread::available_parallelism().map_or(1, |n| n.get().min(workers));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let seed = next.fetch_add(1, Ordering::Relaxed);
                    if seed >= first + count {
                        return;
                    }
                    let program = Program::random(&mut Rng::new(seed), name == "control");
                    if !program.starts_true() {
                        continue;
                    }
                    let source = program.source();
                    let Some(wraps) = proves(&parse(&source)) else { continue };
                    accepted.fetch_add(1, Ordering::Relaxed);
                    match program.run(wraps, 60_000) {
                        Outcome::Broken => panic!("{name}, seed {seed}: proved, and a run breaks it\n{source}"),
                        Outcome::Unfinished => drop(unfinished.fetch_add(1, Ordering::Relaxed)),
                        Outcome::Holds { .. } => {}
                    }
                }
            });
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
    let _alone = control::alone();
    let count = setting("DANGER_SOUNDNESS_MESSAGES", 48);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let budget = setting("DANGER_SOUNDNESS_BUDGET", 2_000_000);
    let (mut broken, mut holding, mut accepted) = (0, 0, 0);
    for seed in first..first + count {
        let program = messages::Program::random(&mut Rng::new(seed), seed % 8 != 0);
        if !program.starts_true() {
            continue;
        }
        let outcome = program.run(20_000);
        let source = program.source();
        if outcome == messages::Outcome::Broken {
            broken += 1;
            assert!(!control::proves_blind(&parse(&source), budget), "messages, seed {seed}: proved, and a run breaks it\n{source}");
        } else if seed % 8 == 0 {
            holding += 1;
            accepted += u64::from(control::proves(&parse(&source), budget).is_some());
        }
    }
    println!("messages: {count} programs, {broken} broken claims refused, {accepted} of {holding} others proved");
    assert!(broken * 3 > count && accepted * 10 > holding, "too few to mean anything: {broken} broken, {accepted} of {holding} proved");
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
    let _alone = control::alone();
    let count = setting("DANGER_SOUNDNESS_CONTROL", 30);
    let accepted = sweep("control", count, 2, |program| control::proves(program, 60_000_000));
    assert!(accepted * 20 > count, "too few proofs to mean anything: {accepted} of {count}");
}

/// What a claim says it rests on has to be enough: a run may break it only by an overflow that
/// the claim lists.
#[test]
fn proved_claims_hold_in_every_run_they_cover() {
    let _alone = control::alone();
    let count = setting("DANGER_SOUNDNESS_CLAIMS", 20);
    let accepted = sweep("control", count, 2, |program| {
        let answers = claims::answers(&inductive("random", program, &[]), program, &[]);
        let given: Option<Vec<_>> = answers
            .iter()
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
    let _alone = control::alone();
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
        assert!(!helped.facts[others.len()], "seed {seed}: `false` is proved\n{source}");
        for ((text, other), proved) in others.iter().zip(&helped.facts) {
            let broken = !other.starts_true() || other.run(helped.wraps, 60_000) == Outcome::Broken;
            facts += u64::from(*proved);
            lies += u64::from(broken);
            assert!(!(*proved && broken), "seed {seed}: `{text}` is proved, and a run breaks it\n{source}");
        }
    }
    println!("facts: {count} programs, {claims} claims and {facts} facts proved, {lies} false facts turned down");
    assert!(claims * 20 > count && facts > 0 && lies > 0, "too few to mean anything: {claims}, {facts}, {lies} of {count}");
}

/// Protocols that hand out numbers, whose claims need facts that count. What is proved must hold
/// for every number of processes that the proof covers.
#[test]
fn counts_hold_for_every_number_of_processes() {
    let _alone = control::alone();
    let count = setting("DANGER_SOUNDNESS_COUNTS", 40);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let (mut proved, mut false_claims, mut near) = (0, 0, 0);
    for seed in first..first + count {
        let protocol = counting::Protocol::random(&mut Rng::new(seed));
        let source = protocol.source();
        let texts: Vec<String> = protocol.claims.iter().map(|c| c.0.clone()).collect();
        control::BLIND.store(seed % 4 != 0, Ordering::Relaxed);
        let pinned = control::covers(&parse(&source), 20_000_000, &texts, seed % 2 == 0);
        control::BLIND.store(false, Ordering::Relaxed);
        let Some(pinned) = pinned else { continue };
        for ((text, claim), pinned) in protocol.claims.iter().zip(pinned) {
            let broken = |sizes: std::ops::RangeInclusive<usize>| sizes.into_iter().find(|n| !protocol.holds(*claim, *n, 20_000));
            false_claims += u64::from(broken(1..=3).is_some());
            let Some(pinned) = pinned else { continue };
            proved += 1;
            near += u64::from(protocol.near_the_end());
            let run = if pinned { broken(2..=2) } else { broken(1..=4) };
            assert!(run.is_none(), "seed {seed}: `{text}` is proved, and a run of {run:?} processes breaks it\n{source}");
        }
    }
    println!("counts: {count} programs, {proved} claims proved, {near} of them near the end of a word, {false_claims} are false");
    assert!(proved * 20 > count && false_claims > 0, "too few to mean anything: {proved}, {false_claims} of {count}");
}

/// A quantifier over a range, and a literal whose type its use decides, must mean the same to the
/// proof and to a run wherever they stand. Three programs in four are proved without a look at a
/// real run, which would hide a proof that is wrong.
#[test]
fn an_expression_means_the_same_in_every_place() {
    let _alone = control::alone();
    let count = setting("DANGER_SOUNDNESS_PLACES", 60);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let mut wrong = Vec::new();
    let (mut proved, mut lies, mut refused) = (0, 0, std::collections::BTreeMap::<String, u64>::new());
    for seed in first..first + count {
        let placed = placing::Placed::random(&mut Rng::new(seed));
        if !placed.starts() {
            continue;
        }
        let source = placed.source();
        control::BLIND.store(seed % 4 != 0, Ordering::Relaxed);
        let answers = control::answered(&parse(&source), 20_000_000);
        control::BLIND.store(false, Ordering::Relaxed);
        let answers = match answers {
            Ok(answers) => answers,
            Err(why) => {
                *refused.entry(why.split_once(": ").map_or(why.clone(), |(_, what)| what.split(';').next().unwrap_or(what).to_owned())).or_insert(0) += 1;
                continue;
            }
        };
        let (here, anywhere) = (placed.broken(true), placed.broken(false));
        lies += anywhere.iter().filter(|b| b.somehow()).count() as u64;
        for (k, limits) in answers.into_iter().enumerate().filter_map(|(k, a)| Some((k, a?))) {
            proved += 1;
            if (if limits.pinned { &here } else { &anywhere })[k].despite(limits.given) {
                wrong.push(format!("seed {seed}: `c{k}` is proved but for {limits:?}, and a run breaks it\n{source}"));
            }
        }
    }
    println!("places: {count} programs, {proved} claims proved, {lies} are false, refused: {refused:#?}");
    assert!(wrong.is_empty(), "{} of them are false\n{}", wrong.len(), wrong.join("\n"));
    assert!(proved * 20 > count && lies > 0, "too few to mean anything: {proved}, {lies} of {count}");
}

/// A search whose outcome the engine does not know must not count as one, in a step or at any
/// position of a claim.
#[test]
fn searches_of_unknown_ranges_prove_nothing_false() {
    let _alone = control::alone();
    let count = setting("DANGER_SOUNDNESS_SEARCHES", 150);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let (mut proved, mut lies, mut refused) = (0, 0, 0);
    for seed in first..first + count {
        let program = searches::Program::random(&mut Rng::new(seed));
        let source = program.source();
        let (settled, stopped) = control::proofs(&parse(&source), 4_000_000, "has to be exact");
        refused += u64::from(stopped);
        for k in 0..program.claims.len() {
            lies += u64::from(!program.holds(k, true));
            let Some(wraps) = settled.get(&format!("c{k}")) else { continue };
            proved += 1;
            assert!(program.holds(k, *wraps), "seed {seed}: `c{k}` is proved, and a run breaks it\n{source}");
        }
    }
    println!("searches: {count} programs, {refused} refused, {proved} claims proved, {lies} are false");
    assert!(proved * 20 > count && lies > 0 && refused > 0, "too few to mean anything: {proved}, {lies}, {refused} of {count}");
}

/// A set or a network that a proof knows only in part must mean the same to it as to a run,
/// wherever it is asked about. Three programs in four are proved without a look at a real run,
/// which would hide a proof that is wrong.
#[test]
fn sets_and_messages_mean_the_same_in_every_place() {
    let _alone = control::alone();
    let count = setting("DANGER_SOUNDNESS_TELLING", 60);
    let first = setting("DANGER_SOUNDNESS_SEED", 4000);
    let budget = setting("DANGER_SOUNDNESS_BUDGET", 20_000_000);
    let mut wrong = Vec::new();
    let (mut proved, mut lies, mut refused) = (0, 0, std::collections::BTreeMap::<String, u64>::new());
    for seed in first..first + count {
        let telling = telling::Telling::random(&mut Rng::new(seed));
        let source = telling.source();
        control::BLIND.store(seed % 4 != 0, Ordering::Relaxed);
        let answers = control::answered(&parse(&source), budget);
        control::BLIND.store(false, Ordering::Relaxed);
        let answers = match answers {
            Ok(answers) => answers,
            Err(why) => {
                let what = why.rsplit(" computes with ").next().unwrap_or(&why);
                *refused.entry(what.split(';').next().unwrap_or(what).to_owned()).or_insert(0) += 1;
                continue;
            }
        };
        let Some(here) = telling.broken(true, 100_000) else { continue };
        let anywhere = telling.broken(false, 100_000).unwrap_or_else(|| here.clone());
        lies += anywhere.iter().filter(|b| b.despite(true)).count() as u64;
        for (k, limits) in answers.into_iter().enumerate().filter_map(|(k, a)| Some((k, a?))) {
            proved += 1;
            if (if limits.pinned { &here } else { &anywhere })[k].despite(limits.given[1]) {
                wrong.push(format!("seed {seed}: `c{k}` is proved but for {limits:?}, and a run breaks it\n{source}"));
            }
        }
    }
    println!("sets and messages: {count} programs, {proved} claims proved, {lies} are false, refused: {refused:#?}");
    assert!(wrong.is_empty(), "{} of them are false\n{}", wrong.len(), wrong.join("\n"));
    assert!(proved * 20 > count && lies > 0, "too few to mean anything: {proved}, {lies} of {count}");
}
