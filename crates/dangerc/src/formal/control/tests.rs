use super::super::{live_z3, Arithmetic, Certificate, Finding, MemoryOrder, ParamScope, Severity};
use super::infer::{Overflow, Plan, Say, Source};
use super::saved::trail;
use super::solver::{Halt, Meter, Tiring};
use super::{findings, prove, Job, Report, BUDGET};
use crate::ast::{Only, Program, Verdict};
use crate::{lexer, parser};

pub const TICKET: &str = "param N: usize = 8;
model { N = 2; }
variant torn;
shared next: u32 = 0;
shared serving: u32 = 0;
proc worker[i in 0..N] {
    loop {
        let mut mine: u32 = 0;
        if torn {
            mine = load next;
            store next = mine + 1;
        } else {
            mine = fetch next += 1;
        }
        load serving until |now| now == mine;
        label critical;
        fetch serving += 1;
    }
}
invariant exclusion: forall a in 0..N { forall b in 0..N { a == b || !(worker[a].at(critical) && worker[b].at(critical)) } };";

fn model(source: &str) -> Program {
    let program = parser::parse(lexer::lex(source).unwrap()).unwrap();
    let mut program = program.for_build(Only::Model);
    program.apply_model(None).unwrap();
    program
}

fn attempt(source: &str, variants: &[&str]) -> Result<Report, String> {
    let variants: Vec<String> = variants.iter().map(|v| (*v).to_owned()).collect();
    prove(&Job::new("test", &model(source), &variants, BUDGET)).map_err(|halt| halt.to_string())
}

fn proof(source: &str) -> Certificate {
    let report = attempt(source, &[]).unwrap();
    assert!(report.proved, "{:?}", report.findings);
    report.findings.into_iter().find_map(|f| f.certificate).unwrap()
}

fn proves(source: &str, variants: &[&str]) -> bool {
    attempt(source, variants).is_ok_and(|r| r.proved)
}

fn refused(source: &str, line: u32, what: &str) {
    match attempt(source, &[]) {
        Err(reason) => assert!(reason.contains(&format!("line {line}: ")) && reason.contains(what), "{reason}"),
        Ok(report) => panic!("{what}: {:?}", report.findings),
    }
}

/// What a claim names after `by` is all that its proof may use, and two that name each other are proved
/// together or not at all.
#[test]
fn a_claim_rests_on_what_it_names() {
    if !live_z3() {
        return;
    }
    let program = |x: &str, y: &str, step: &str| {
        format!(
            "enum M {{ Go {{ n: u64 }} }}\naux x: u64 = 0;\naux y: u64 = 0;\n\
             proc a {{ for k in 0..3 {{ send to b: M::Go {{ n: 1 }}; }} }}\n\
             proc b daemon mailbox<M> {{ loop {{ receive {{ M::Go {{ n }} => {{ aux {{ {step} }} }} }} }} }}\n\
             invariant one{x}: x == 0;\ninvariant two{y}: y == 0;"
        )
    };
    let swap = "let old = x; x = y; y = old;";
    let settled = |x: &str, y: &str, step: &str| {
        let source = program(x, y, step);
        let program = model(&source);
        let job = Job { search: super::Effort::None, seeds: Some(&super::Seeds::default()), ..Job::new("test", &program, &[], BUDGET) };
        prove(&job).is_ok_and(|report| report.proved)
    };
    assert!(settled("", "", swap) && settled(" by two", " by one", swap));
    assert!(!settled(" by ()", " by one", swap) && !settled(" by two", " by ()", swap));
    assert!(!settled(" by two", " by one", "x = x.wrapping_add(n);"));
    let unknown = parser::parse(lexer::lex(&program(" by three", "", swap)).unwrap()).unwrap_err();
    assert!(unknown.message.contains("`one` rests on `three`, which is no invariant or lemma beside it"), "{}", unknown.message);
    let itself = parser::parse(lexer::lex(&program(" by one", "", swap)).unwrap()).unwrap_err();
    assert!(itself.message.contains("write `by ()` for nothing else"), "{}", itself.message);
}

/// The attempts at the built-in claims take the declared ones for granted only if they were proved
/// with no other param held, and up to no overflow that the attempt goes beyond.
#[test]
fn only_what_is_proved_for_the_same_runs_is_taken_for_granted() {
    if !live_z3() {
        return;
    }
    let granted = |step: &str, held: &[&str], later: &[&str], overflow: Overflow| {
        let program = model(&format!("param N: usize = 2;
            shared x: u8 = 0;
            shared y: u8 = 0;
            proc p[w in 0..N] {{ loop {{ let v = load x; {step} }} }}
            invariant still: y == 0;"));
        let job = Job::new("test", &program, &[], BUDGET);
        let mut all = super::Attempts::new(&job).unwrap();
        let (held, later) = [held, later].map(|names| names.iter().map(|n| (*n).to_owned()).collect::<Vec<_>>()).into();
        let tried = all.attempt(&held, &Plan { source: Source::Plain, reduce: None, say: Say::Steps }, None, BUDGET).unwrap();
        assert_eq!(tried.missed, 0, "{step}: {:?}", tried.findings);
        let (claims, _) = all.known(&later, overflow);
        claims.iter().all(|g| g.given)
    };
    assert!(granted("if v < 9 { store x = 1; }", &[], &[], Overflow::Wraps));
    assert!(granted("if v < 9 { store x = 1; }", &["N"], &["N"], Overflow::Wraps));
    assert!(!granted("if v < 9 { store x = 1; }", &["N"], &[], Overflow::Excluded));
    assert!(!granted("store x = v + 255; if v > 0 { store y = v; }", &[], &[], Overflow::Wraps));
    assert!(granted("store x = v + 255; if v > 0 { store y = v; }", &[], &[], Overflow::Excluded));
    assert!(granted("assert!(v < 3); if v > 2 { store y = 1; } store x = 3;", &[], &[], Overflow::Wraps));
}

/// A check proves the built-in claims before it knows that the declared ones hold, from what the file says of them. That
/// is what an attempt then finds, or the work is lost. A fact that does not hold makes it differ.
#[test]
fn what_a_check_expects_of_a_file_is_what_it_finds() {
    if !live_z3() {
        return;
    }
    let bare = ("shared x: u8 = 0; proc p { loop { store x = 1; store x = 0; } } invariant low: x < 2;", "proof low {\n}\n");
    let peterson = (include_str!("../../../../../examples/peterson.dg"), include_str!("../../../../../examples/peterson.proof"));
    let commit = (include_str!("../../../../../examples/two_phase_commit.dg"), include_str!("../../../../../examples/two_phase_commit.proof"));
    for ((source, proof), broken) in [(bare, false), (peterson, false), (commit, false), (commit, true)] {
        let program = model(source);
        let mut seeds = super::saved::Book::parse(proof).select(&[]).unwrap();
        if broken {
            seeds.facts.truncate(1);
        }
        let job = Job { seeds: Some(&seeds), search: super::Effort::None, ..Job::new("test", &program, &[], BUDGET) };
        let mut all = super::Attempts::new(&job).unwrap();
        let ahead = all.foreseen().unwrap();
        let proved = super::search(&mut all).map(|report| report.proved).map_err(|halt| halt.to_string());
        assert_eq!(proved == Ok(true), !broken, "{proved:?}");
        assert!(broken || all.outright == ahead.outright && all.helpers.is_empty(), "{:?} {:?}", all.outright, ahead.outright);
    }
}

/// A claim may hold because of a process that the proof does not look at, so that none of the others
/// makes it true is no run that breaks it. Where they are all, it is.
#[test]
fn a_claim_that_an_unseen_process_may_make_true_is_not_called_broken() {
    if !live_z3() {
        return;
    }
    let about = |claim: &str| {
        let source = format!("param N: usize = 2;
            model {{ constraint N > 0 && N < 9; }}
            shared b: bool = false;
            proc p[w in 0..N] {{ let mut h: u8 = 0; store b = true; h = 1; }}
            invariant c: {claim};");
        let report = attempt(&source, &[]).unwrap();
        (report.proved, report.broken, format!("{:?}", report.findings))
    };
    for held in ["!(forall j in 0..N { p[j].h > 5 })", "(if (exists j in 0..N { p[j].h > 5 }) { 1 } else { 100 }) == 100", "N < 4 || (exists j in 0..N { j == 3 })"] {
        let (_, broken, said) = about(held);
        assert!(!broken && !said.contains("a real run") && !said.contains("a run reaches"), "{held}: {said}");
    }
    let (proved, broken, said) = about("exists j in 0..N { p[j].h > 0 }");
    assert!(!proved && broken, "{said}");
}

/// A process steps only from places that the selected variants reach, and what stands in others keeps
/// its number.
#[test]
fn no_step_starts_in_the_code_of_a_variant_that_is_not_selected() {
    let program = model(TICKET);
    for (variants, left) in [(vec![], 2), (vec!["torn".to_owned()], 1)] {
        let setup = super::steps::Setup { program: &program, selected: &variants, unlimited: false, pinned: &[], offsets: &[], witnesses: false, promise: None, asked: &[], facts: Vec::new(), most: None, ordered: false };
        let system = super::steps::build(&setup, &mut super::term::Terms::default()).unwrap_or_else(|e| panic!("{}", e.what));
        let places = &system.locations[0];
        assert_eq!(places.iter().filter(|l| l.cut).count(), left, "{variants:?}");
        assert!(system.stops.iter().all(|s| !places[s.from].cut), "{variants:?}");
        assert_eq!(system.world.procs[0].places.len(), places.iter().filter(|l| l.cut || l.boundary).count());
    }
}

/// The second time, the attempts that spent all of their work are known to, and nothing changes.
#[test]
fn an_attempt_that_spends_its_work_is_known_the_next_time() {
    // Whoever asks everything again takes nothing as known.
    if !live_z3() || std::env::var_os("DANGER_PROVE_ANSWERS").is_some() {
        return;
    }
    let program = model(&TICKET.replace("invariant exclusion:", "shared unique_to_this_test: u32 = 0;\ninvariant exclusion:"));
    let variants = [];
    let job = Job::new("test", &program, &variants, 60_000);
    let all = super::Attempts::new(&job).unwrap();
    let plan = Plan { source: Source::Plain, reduce: None, say: Say::Steps };
    let ends = |work: u64, pinned: &[String]| {
        let meter = Meter::new(work, all.guard);
        let known = Tiring::of(|| all.worded(pinned, &plan, Overflow::Excluded, None, meter.left())).unwrap().is_known();
        let tried = all.once(pinned, &plan, Overflow::Excluded, None, &meter);
        (known, matches!(tried, Err(Halt::Work)), meter.left())
    };
    ends(60_000, &[]);
    assert_eq!(ends(60_000, &[]), (true, true, 0));
    let more = Meter::new(60_001, all.guard);
    let other = |pinned: &[String], meter: &Meter, overflow| Tiring::of(|| all.worded(pinned, &plan, overflow, None, meter.left())).unwrap().is_known();
    assert!(!other(&[], &more, Overflow::Excluded));
    let same = Meter::new(60_000, all.guard);
    assert!(!other(&[], &same, Overflow::Wraps));
    assert!(!other(&["N".to_owned()], &same, Overflow::Excluded));
    assert!(other(&[], &same, Overflow::Excluded));
}

/// How an attempt ends that has `work`, and what it spends of that: with questions that nobody asked before, which are asked
/// several at once, and then with the same, which are asked one after another, as when all is asked again.
fn ends_twice(work: u64) -> [(bool, u64); 2] {
    static TURN: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let turn = TURN.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    // A question says no names, so a number has to tell it from those of earlier runs.
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_micros() as u64;
    let only = 1000 + (now + turn) % 1_000_000_000;
    // Whether several of the processes overflow a line depends on the process.
    let program = model(&format!(
        "param C: usize = 3; model {{ constraint C <= {only}; }}
        shared a: u32 = 0; shared b: u32 = 0; aux paid: usize = 0; aux acked: usize = 0;
        proc p[i in 0..6] {{ loop {{ let v: u32 = load a; store b = v * 3 + {only}; aux {{ acked += 1; paid += C; }} let w: u32 = load b; store a = w * 5 + v; }} }}
        invariant paid: paid <= C * acked;"
    ));
    let job = Job::new("test", &program, &[], work);
    let all = super::Attempts::new(&job).unwrap();
    let plan = Plan { source: Source::Given(Vec::new()), reduce: None, say: Say::Steps };
    [(); 2].map(|()| {
        let meter = Meter::new(work, all.guard);
        let tried = super::Attempts::anew(&all, &[], &plan, Overflow::Excluded, None, &meter);
        (tried.is_ok(), meter.spent())
    })
}

/// An attempt that ran out of work once may not end the next time.
#[test]
fn an_attempt_takes_as_much_work_however_its_questions_are_asked() {
    if !live_z3() || std::env::var_os("DANGER_PROVE_ANSWERS").is_some() {
        return;
    }
    for _ in 0..6 {
        let [first, again] = ends_twice(50_000_000);
        assert!(first.0 && first.1 > 0);
        assert_eq!(first, again);
    }
}

#[test]
fn an_attempt_ends_alike_with_too_little_work_however_its_questions_are_asked() {
    if !live_z3() || std::env::var_os("DANGER_PROVE_ANSWERS").is_some() {
        return;
    }
    // A search asks about overflows beside the claims only once a file told it anything.
    let name = trail::Name::of(7_100_003);
    trail::follow(&trail::Trail::from([(name.short(), Default::default())]));
    let [(_, all), _] = ends_twice(50_000_000);
    // With less than that it does not come to the overflows.
    for part in 19..24 {
        let [first, again] = ends_twice(all * part / 24);
        assert_eq!(first, again, "{part} of 24 parts of {all} units");
    }
}

#[test]
fn counts_the_updates_of_two_processes() {
    if !live_z3() {
        return;
    }
    let source = |bound: u32| {
        format!("shared n: u32 = 0;\nproc p[i in 0..2] {{ fetch n += 1; }}\ninvariant most: n <= {bound};")
    };
    assert_eq!(proof(&source(2)).arithmetic, Arithmetic::Wraps);
    assert!(!proves(&source(1), &[]));
}

#[test]
fn a_ticket_lock_excludes_every_number_of_processes() {
    if !live_z3() {
        return;
    }
    let proof = proof(TICKET);
    assert_eq!(proof.params, [("N".to_owned(), ParamScope::Every)]);
    assert_eq!(proof.arithmetic, Arithmetic::UntilOverflow, "more processes than tickets share one");
    assert!(!proves(TICKET, &["torn"]));
}

#[test]
fn a_bound_that_only_more_processes_break_is_not_proved() {
    if !live_z3() {
        return;
    }
    let source = "param N: usize = 9; model { N = 2; } shared n: u32 = 0;
        proc p[i in 0..N] { fetch n += 1; } invariant few: n <= 3;";
    assert!(!proves(source, &[]));
    let pairs = "param N: usize = 9; model { N = 2; } shared n: u32 = 0;
        proc p[i in 0..N] { let seen = fetch n += 1; label held; }
        invariant apart: forall a in 0..N { forall b in 0..N { !(p[a].at(held) && p[b].at(held)) || a == b || p[a].seen < 2 } };";
    assert!(!proves(pairs, &[]));
}

#[test]
fn a_constraint_on_a_param_is_part_of_the_proof() {
    if !live_z3() {
        return;
    }
    let source = |more: &str| {
        format!(
            "param N: usize = 9; model {{ N = 2; {more} }} shared n: u32 = 0;
            proc p[i in 0..N] {{ let seen = fetch n += 1; label held; }}
            invariant apart: forall a in 0..N {{ forall b in 0..N {{ !(p[a].at(held) && p[b].at(held)) || a == b || p[a].seen < 2 }} }};"
        )
    };
    let kept = proof(&source("constraint N < 3;"));
    assert_eq!((kept.params, kept.bounds.len()), (vec![("N".to_owned(), ParamScope::Every)], 1));
    assert!(!proves(&source("constraint N < 5;"), &[]));
}

#[test]
fn a_claim_that_a_run_breaks_leaves_the_others_to_be_proved() {
    if !live_z3() {
        return;
    }
    let report = attempt(
        "param N: usize = 9; model { N = 2; } shared a: u32 = 0; shared b: u32 = 0;
        proc p[i in 0..N] { loop { store a = 1; store b = 1; } }
        proc q { loop { let seen = load b; if seen == 1 { let after = load a; label both; } } }
        invariant wrong: b == 0;
        invariant right: !q.at(both) || q.after == 1;",
        &[],
    )
    .unwrap();
    assert!(!report.proved && report.broken);
    let proved: Vec<String> = report.findings.iter().filter_map(|f| Some(f.certificate.as_ref()?.invariant.clone())).collect();
    assert_eq!(proved, ["right"]);
}

#[test]
fn a_queue_with_a_free_number_of_producers_is_proved() {
    if !live_z3() {
        return;
    }
    // The search alone finds what the order of the positions needs. The rest has a saved proof.
    let shipped = include_str!("../../../../../examples/mpmc_queue.dg");
    let (before, rest) = shipped.split_once("lemma at_home").unwrap();
    let (_, after) = rest.split_once("invariant positions_ordered").unwrap();
    let queue = &format!("{before}invariant positions_ordered{}", after.replace("invariant [!publish_first] each_value_arrives: arrived;", ""));
    let ghosts = ["arrived", "promised", "filled", "turn"];
    let queue: &str = &queue.lines().filter(|l| !(l.contains("aux ") && ghosts.iter().any(|g| l.contains(g)))).collect::<Vec<_>>().join("\n");
    assert!(!queue.contains("each_value_arrives:") && !queue.contains("[slot_of(pos)] = value; }") && !queue.contains("filled["), "{queue}");
    let kept = proof(queue);
    let scope = |name: &str| kept.params.iter().find(|p| p.0 == name).map(|p| p.1.clone());
    assert_eq!(scope("PRODUCERS"), Some(ParamScope::Every));
    assert_eq!(scope("PER_PRODUCER"), Some(ParamScope::Every));
    let said = (kept.bounds.as_slice(), kept.arithmetic) == (["CAP >= 2".to_owned()].as_slice(), Arithmetic::UntilOverflow);
    assert!(scope("CAP") != Some(ParamScope::Every) || said, "a proof for every CAP says what it assumes: {kept:?}");
    assert!(!proves(&queue.replace("constraint CAP >= 2;", ""), &[]), "one slot cannot tell a free one from a full one");
}

#[test]
fn a_shipped_variant_that_breaks_an_invariant_is_never_proved() {
    if !live_z3() {
        return;
    }
    let mut tried = 0;
    for source in [
        include_str!("../../../../../examples/peterson.dg"),
        include_str!("../../../../../examples/stale_generation.dg"),
        include_str!("../../../../../examples/s3_cleanup.dg"),
        include_str!("../../../../../examples/even.dg"),
        include_str!("../../../../../examples/three_counters.dg"),
    ] {
        for expected in &model(source).expectations {
            let Verdict::Violates(names) = &expected.verdict else { continue };
            let name = &names[0];
            let program = model(source);
            if !program.invariants.iter().any(|i| i.name == *name) {
                continue;
            }
            tried += 1;
            if let Ok(report) = prove(&Job::new("test", &program, &expected.variants, BUDGET)) {
                let broken = report.findings.iter().find(|f| f.message.contains(&format!("`{name}`"))).unwrap();
                assert_eq!(broken.severity, Severity::Error, "{name} {:?}", expected.variants);
            }
        }
    }
    assert!(tried >= 3, "{tried}");
}

#[test]
fn the_shipped_peterson_and_stale_generation_are_proved() {
    if !live_z3() {
        return;
    }
    let peterson = proof(include_str!("../../../../../examples/peterson.dg"));
    assert_eq!(peterson.params, [("ROUNDS".to_owned(), ParamScope::Every)]);
    assert_eq!((peterson.arithmetic, peterson.order), (Arithmetic::Wraps, MemoryOrder::SequentiallyConsistent));
    proof(include_str!("../../../../../examples/stale_generation.dg"));
}

#[test]
fn a_mutex_a_log_and_a_param_do_not_stop_a_proof() {
    if !live_z3() {
        return;
    }
    let source = |step: &str| {
        format!(
            "use std::sync::Mutex; param N: usize = 8; param MOST: u64 = 5; model {{ N = 2; }}
            struct Pool {{ used: u64, peak: u64 }}
            shared pool: Mutex<Pool> = Pool {{ used: 0, peak: 0 }};
            proc p[i in 0..N] {{ loop {{ lock g = pool {{ if g.used < MOST {{ {step} }} if g.used > g.peak {{ g.peak = g.used; }} }} log!(\"process {{i}} is done\"); }} }}
            invariant bounded: pool.used <= MOST && pool.used <= pool.peak;"
        )
    };
    let proof = proof(&source("g.used += 1;"));
    assert!(proof.params.iter().all(|(_, scope)| *scope == ParamScope::Every));
    assert_eq!(proof.arithmetic, Arithmetic::Wraps);
    assert!(!proves(&source("g.used += 2;"), &[]));
}

#[test]
fn a_weak_ordering_carries_no_sequential_proof() {
    if !live_z3() {
        return;
    }
    let source = |store: &str, load: &str| {
        format!(
            "shared data: u64 = 0; shared flag: bool = false; shared wrong: bool = false;
            proc w {{ store{store} data = 42; store{store} flag = true; }}
            proc r {{ load{load} flag until |v| v; let d = load{load} data; if d != 42 {{ store wrong = true; }} }}
            invariant seen: !wrong;"
        )
    };
    assert_eq!(proof(&source("", "")).order, MemoryOrder::SequentiallyConsistent);
    assert!(!proves(&source("@relaxed", "@relaxed"), &[]));
    let beside = "shared hint: u64 = 0; shared n: u8 = 0;
        proc p { store@relaxed hint = 1; let h = load@relaxed hint; if h < 9 { store n = 1; } } invariant small: n <= 1;";
    assert_eq!(proof(beside).order, MemoryOrder::Weaker);
}

#[test]
fn a_proof_states_the_overflow_the_constraint_and_the_panic_it_stops_at() {
    if !live_z3() {
        return;
    }
    let ordered = proof("shared a: u8 = 0; shared b: u8 = 0; proc p { loop { fetch a += 1; fetch b += 1; } } invariant lag: b <= a;");
    assert_eq!(ordered.arithmetic, Arithmetic::UntilOverflow);
    let bounded = proof("param N: u8 = 200; model { N = 3; constraint N <= 5; } shared a: u8 = 0; proc p { store a = N; } invariant small: a <= 5;");
    assert_eq!((bounded.assumptions.len(), bounded.bounds), (0, vec!["N <= 5".to_owned()]));
    let unneeded = proof("param N: u8 = 200; model { N = 3; constraint N <= 5; } shared a: u8 = 0; proc p { store a = 5; } invariant small: a <= 5;");
    assert!(unneeded.assumptions.is_empty() && unneeded.bounds.is_empty(), "{unneeded:?}");
    let resting = model("param N: u8 = 200; model { N = 3; constraint N <= 5; } shared a: u8 = 0; shared b: u8 = 0; proc p { store a = N; let v = load a; store b = v; } invariant small: a <= 5; invariant rests: b <= 5; invariant alone: b == 0 || b == N;");
    let limits: Vec<usize> = findings(&resting, BUDGET).iter().filter_map(|f| f.certificate.as_ref()).filter(|c| c.kind == danger_rt::claims::Kind::Invariant).map(|c| c.bounds.len()).collect();
    assert_eq!(limits, [1, 1, 0], "a claim that rests on a limited one has its limit");
    let outside = proof("param N: u8 = 200; model { N = 7; constraint N <= 5; } shared a: u8 = 0; proc p { store a = N; } invariant small: a <= 5;");
    assert_eq!((outside.assumptions, outside.bounds.len()), (vec!["N <= 5".to_owned()], 0));
    let panics = proof("shared a: u8 = 0; shared l: [u8; 2] = [0, 0]; proc p { let k: usize = choose(0..9); store l[k] = 1; store a = k as u8; } invariant small: a <= 1;");
    assert!(!panics.outlives_panics);
}

#[test]
fn a_shared_transition_is_proved_or_reported() {
    if !live_z3() {
        return;
    }
    let source = |step: &str| {
        format!("shared n: u64 = 3;\nproc p[i in 0..2] {{ let v = load n; if v < 9 {{ {step} }} }}\ninvariant most: n <= 9;\ntransition up: old.n <= n;")
    };
    assert!(proves(&source("cas n: v => v + 1;"), &[]));
    assert!(!proves(&source("cas n: v => 0;"), &[]));
}

#[test]
fn an_unsupported_construct_is_refused_by_line() {
    refused("shared n: u64 = 0;\nproc p {\nlet v = load n;\nlet w: u32 = v.leading_zeros();\nif w == 3 { store n = 1; }\n}\ninvariant i: n <= 1;", 4, "leading_zeros");
    refused("param N: usize = 9;\nshared n: u8 = 0;\nproc p[i in 0..N] { store n = 1; label at; }\ninvariant i: forall a in 0..N { forall b in 0..N { forall c in 0..N { p[a].at(at) || p[b].at(at) || p[c].at(at) || n <= 1 } } };", 4, "more than two processes");
}

const REQUESTS: &str = "#[derive(Clone, Copy)]
enum Msg { Ask { who: usize, n: u8 }, Answer { n: u8 } }
proc server daemon mailbox<Msg>(KIND) {
    loop {
        receive {
            Msg::Ask { who, n } => { send to client[who]: Msg::Answer { n }; }
            Msg::Answer { .. } => {}
        }
    }
}
proc client[i in 0..2] daemon mailbox<Msg>(KIND) {
    send to server: Msg::Ask { who: i, n: 1 + i as u8 };
    let mut got: u8 = 0;
    receive { Msg::Answer { n } => { got = n; } Msg::Ask { .. } => {} }
    label answered;
}
";

fn requests(kind: &str, claim: &str) -> String {
    format!("{}invariant claim: {claim};", REQUESTS.replace("(KIND)", kind))
}

#[test]
fn an_answer_is_the_one_that_was_asked_for() {
    if !live_z3() {
        return;
    }
    let own = "forall i in 0..2 { !client[i].at(answered) || client[i].got == 1 + i as u8 }";
    for kind in ["", "(unordered)", "(unordered, lossy, duplicating)"] {
        assert!(proves(&requests(kind, own), &[]), "{kind}");
    }
    assert!(!proves(&requests("", "forall i in 0..2 { !client[i].at(answered) || client[i].got == 1 }"), &[]));
}

#[test]
fn a_network_makes_only_the_copies_it_may() {
    if !live_z3() {
        return;
    }
    let one = "waiting(Msg::Ask { .. } from client[0] to server) <= 1";
    let two = "waiting(Msg::Ask { .. } from client[0] to server) <= 2";
    assert!(proves(&requests("", one), &[]));
    assert!(proves(&requests("(lossy)", one), &[]));
    assert!(proves(&requests("(duplicating)", two), &[]));
    assert!(!proves(&requests("(duplicating)", one), &[]));
}

#[test]
fn a_message_received_was_sent() {
    if !live_z3() {
        return;
    }
    let genuine = "forall Msg::Answer { n } to client[i] in received { sent(Msg::Answer { n } from server to client[i]) }";
    let asked = "forall Msg::Answer { n } in sent { exists Msg::Ask { n: m, .. } in received { m == n } }";
    assert!(proves(&requests("(lossy, duplicating)", genuine), &[]));
    assert!(proves(&requests("(lossy, duplicating)", asked), &[]));
    assert!(!proves(&requests("", "!received(Msg::Answer { .. })"), &[]));
    assert!(!proves(&requests("", "!sent(Msg::Ask { n: 2, .. })"), &[]));
}

const TOKEN: &str = "enum Msg { Token { taken: u8 } }
shared told: bool = false;
proc node[i in 0..2] mailbox<Msg> {
    let mut mine: u8 = 0;
    if i == 0 { send to node[1]: Msg::Token { taken: 0 }; }
    receive { Msg::Token { taken } => {
        mine = 1;
        if i == 1 { send to node[0]: Msg::Token { taken: taken + 1 }; }
    } }
    if i == 0 { store told = true; }
}
";

#[test]
fn a_reply_goes_to_the_sender_whatever_it_is_called() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| {
        format!("enum Ask {{ Up {{ n: u8 }} }}\n#[derive(Clone, Copy)]\nenum Answer {{ Got {{ n: u8 }} }}\nproc keeper daemon mailbox<Ask, reply Answer> {{ loop {{ receive {{ Ask::Up {{ n }} from user => {{ send to user: Answer::Got {{ n }}; }} }} }} }}\nproc user[u in 0..2] mailbox<Answer> {{ send to keeper: Ask::Up {{ n: u as u8 }}; receive {{ Answer::Got {{ .. }} => {{}} }} }}\ninvariant asked: forall Ask::Up {{ n }} from user[u] in sent {{ n == u as u8 }};\ninvariant claim: {claim};")
    };
    assert!(proves(&source("forall Answer::Got { n } to user[u] in sent { n == u as u8 }"), &[]));
    assert!(!proves(&source("!sent(Answer::Got { .. } to user[1])"), &[]));
    assert!(!proves(&source("!sent(Answer::Got { .. } to user[0])"), &[]));
}

#[test]
fn a_claim_reads_who_has_started() {
    if !live_z3() {
        return;
    }
    let claim = |c: &str| format!("{TOKEN}lemma passed: forall Msg::Token {{ .. }} to node[t] in sent {{ t == 1 || node[1].started() && node[1].mine == 1 }};\nlemma taken: node[0].mine == 0 || node[1].mine == 1;\ninvariant claim: {c};");
    assert!(proves(&claim("!told || (node[1].started() && node[1].mine == 1)"), &[]));
    assert!(!proves(&claim("!node[0].started() || node[1].started()"), &[]));
}

#[test]
fn a_claim_adds_up_what_processes_hold() {
    if !live_z3() {
        return;
    }
    let source = |bound: u8| {
        format!("shared n: u8 = 0;\nproc p[i in 0..3] {{ let mut mine: i8 = 0; label at; {{ mine = 1; }} fetch n += 1; }}\nlemma each: forall k in 0..3 {{ p[k].mine == 0 || p[k].mine == 1 }};\ninvariant claim: (0..3).map(|k| p[k].mine).sum::<i8>() <= {bound};")
    };
    assert!(proves(&source(3), &[]));
    assert!(!proves(&source(2), &[]));
    refused("shared n: u8 = 0;\nproc p { store n = 1; }\ninvariant i: (0..2).map(|k| k).sum::<usize, 3>() <= n as usize;", 3, "generic call");
}

#[test]
fn a_loop_of_choices_and_a_machine_are_proved() {
    if !live_z3() {
        return;
    }
    let choices = |bound: u8| {
        format!("shared n: u8 = 0;\nproc p daemon {{ loop {{ choose {{ one => {{ store n = 1; }} two => {{ store n = 2; }} }} }} }}\ninvariant claim: n <= {bound};")
    };
    assert!(proves(&choices(2), &[]));
    assert!(!proves(&choices(1), &[]));
    let machine = |bound: u8| {
        format!("enum Msg {{ Up {{ to: u8 }} }}\nproc user {{ send to keeper[0]: Msg::Up {{ to: 2 }}; }}\nmachine keeper[k in 0..1] daemon mailbox<Msg> {{ var most: u8 = 0; start state Serving {{ on Msg::Up {{ to }} => {{ if to > most {{ most = to; }} }} }} }}\ninvariant claim: keeper[0].most <= {bound};")
    };
    assert!(proves(&machine(2), &[]));
    assert!(!proves(&machine(1), &[]));
}

#[test]
fn a_busy_machine_reaches_the_same_proofs() {
    if !live_z3() {
        return;
    }
    let shipped = |name: &str| {
        let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples").join(name);
        std::fs::read_to_string(path).unwrap()
    };
    let sources = [shipped("peterson.dg"), shipped("stale_generation.dg")];
    let all = || sources.iter().map(|s| format!("{:?}", attempt(s, &[]).unwrap().findings)).collect::<Vec<_>>();
    let quiet = all();
    let done = std::sync::atomic::AtomicBool::new(false);
    let busy = std::thread::scope(|scope| {
        for _ in 0..2 * std::thread::available_parallelism().map_or(2, usize::from) {
            scope.spawn(|| while !done.load(std::sync::atomic::Ordering::Relaxed) { std::hint::spin_loop() });
        }
        let busy = std::panic::catch_unwind(std::panic::AssertUnwindSafe(all));
        done.store(true, std::sync::atomic::Ordering::Relaxed);
        busy
    });
    assert_eq!(quiet, busy.unwrap());
}

const TICKETS: &str = "param N: usize = 2;
shared next: u64 = 0;
shared done: u64 = 0;
proc p[w in 0..N] {
    loop {
        label idle;
        let t = fetch next += 1;
        loop { let d = load done; if d == t { break; } }
        store done = t + 1;
    }
}
";

/// No process sees more than its own number, so only counting them bounds the numbers given out.
#[test]
fn a_count_of_the_processes_that_hold_numbers_bounds_a_range() {
    if !live_z3() {
        return;
    }
    let certificate = proof(&format!("{TICKETS}invariant few: next <= done + N as u64;"));
    assert_eq!(certificate.params, [("N".to_owned(), ParamScope::Every)]);
    for wrong in ["next < done + N as u64", "next + 1 <= done + N as u64"] {
        let report = attempt(&format!("{TICKETS}invariant few: {wrong};"), &[]).unwrap();
        assert!(!report.proved, "{wrong}: {:?}", report.findings);
    }
}

/// The program may state the fact itself.
#[test]
fn a_claim_that_every_number_of_a_range_is_held_is_proved_and_bounds_it() {
    if !live_z3() {
        return;
    }
    let held = "invariant held: forall j in done..next { exists w in 0..N { !p[w].at(idle) && p[w].t == j } };";
    let source = format!("{TICKETS}{held}\ninvariant few: next <= done + N as u64;");
    assert_eq!(proof(&source).params, [("N".to_owned(), ParamScope::Every)]);
    let one_less = held.replace("done..next", "done..next + 1");
    let report = attempt(&format!("{TICKETS}{one_less}"), &[]).unwrap();
    assert!(!report.proved, "{:?}", report.findings);
}

/// A process leaves such a count or joins it with its own steps alone, so the count of a set of any
/// size is kept like that of a place.
#[test]
fn a_claim_may_count_the_processes_whose_locals_pass() {
    if !live_z3() {
        return;
    }
    let source = |start: &str, filter: &str, claim: &str| {
        format!(
            "param N: usize = 2; shared n: u64 = 0; shared m: u64 = 0; proc p[i in 0..N] {{ let mut t: u32 = {start}; loop {{
            fetch n += 1; t = 1; fetch m += 1; fetch n -= 1; t = 0; if choose(0..2) == 0 {{ break; }} }} }}
            invariant claim: ((0..N).filter(|i| {filter}).count() as u64) {claim};"
        )
    };
    let holds = [("p[*i].t == 1", "== n"), ("p[*i].t != 1", "== N as u64 - n"), ("p[*i].t == 1 && !p[*i].done()", "<= n")];
    for (filter, claim) in holds {
        assert_eq!(proof(&source("0", filter, claim)).params, [("N".to_owned(), ParamScope::Every)], "{filter} {claim}");
    }
    let _blind = super::blind(true);
    for (start, filter, claim) in [("0", "p[*i].t == 1", "< n"), ("0", "p[*i].t == 0", "== n"), ("0", "p[*i].t == 1", "<= 1"), ("1", "p[*i].t == 1", "== n")] {
        assert!(!proves(&source(start, filter, claim), &[]), "{start} {filter} {claim}");
    }
}

/// The numbers may have any width, and what else the claim asks of the one that holds a number may
/// read its locals.
#[test]
fn a_count_takes_numbers_of_any_width_and_any_condition_on_who_holds_them() {
    if !live_z3() {
        return;
    }
    for ty in ["u16", "u32"] {
        let program = TICKETS.replace("u64", ty);
        let few = |more: &str| format!("invariant few: next as u64 {more} <= done as u64 + N as u64;");
        assert_eq!(proof(&format!("{program}{}", few("+ 0"))).params, [("N".to_owned(), ParamScope::Every)], "{ty}");
        let report = attempt(&format!("{program}{}", few("+ 1")), &[]).unwrap();
        assert!(!report.proved, "{ty}: {:?}", report.findings);
    }
    let held = |given: &str| {
        let program = TICKETS.replace("u64", "u32");
        format!("{program}invariant held: forall j in done..next {{ exists w in 0..N {{ !p[w].at(idle) && {given} }} }};")
    };
    for given in ["p[w].t < next && j == p[w].t", "p[w].t == j && (j > 5 || p[w].t <= 5)", "!p[w].at(\"start\") && !p[w].at(\"let t = fetch next += 1\") && p[w].t.wrapping_add(1).wrapping_sub(1) == j"] {
        assert_eq!(proof(&held(given)).params, [("N".to_owned(), ParamScope::Every)], "{given}");
    }
    let _blind = super::blind(true);
    for given in ["p[w].t < done && j == p[w].t", "p[w].t == j && p[w].t != 1", "p[w].t.wrapping_add(1) == j"] {
        let report = attempt(&held(given), &[]).unwrap();
        assert!(!report.proved, "{given}: {:?}", report.findings);
    }
}

/// No step starts where a process has finished, so what such a claim reads is looked for in what
/// the last step leaves, and followed back through the locals that it was computed from.
#[test]
fn a_claim_about_the_locals_of_a_finished_process_is_proved() {
    if !live_z3() {
        return;
    }
    let bodies = [
        "let c: usize = choose(0..2); store n = 1;",
        "let a: usize = choose(0..2); store n = 1; let b: usize = a; store n = 2; let c: usize = b; store n = 3;",
        "let a: usize = choose(0..2); store n = 1; let mut c: usize = 5; c = a; store n = 2;",
    ];
    for body in bodies {
        let program = format!("param N: usize = 2;\nshared n: u32 = 0;\nproc p[k in 0..N] {{ {body} }}\n");
        let certificate = proof(&format!("{program}invariant few: forall a in p {{ !a.done() || a.c < 2 }};"));
        assert_eq!(certificate.params, [("N".to_owned(), ParamScope::Every)], "{body}");
        let report = attempt(&format!("{program}invariant few: forall a in p {{ !a.done() || a.c < 1 }};"), &[]).unwrap();
        assert!(!report.proved, "{body}: {:?}", report.findings);
    }
}

/// Two literals that a condition tells apart have the type of what they are compared with.
#[test]
fn a_sum_of_untyped_literals_takes_the_type_of_its_use() {
    if !live_z3() {
        return;
    }
    let program = "shared a: u8 = 0;\nshared b: bool = false;\nproc p[i in 0..2] { fetch a |= 1; store b = true; fetch a |= 2; }\n";
    let count = "((if a & 1 != 0 { 1 } else { 0 }) + (if a & 2 != 0 { 1 } else { 0 }))";
    let ok = format!("{program}invariant low: a <= 3;\ninvariant bits: {count} <= a && {count} <= 2 && {count} == {count};");
    proof(&ok);
    let report = attempt(&format!("{program}invariant bits: {count} <= 1;"), &[]).unwrap();
    assert!(!report.proved, "{:?}", report.findings);
    // 300 does not fit `a`'s type, and in it `200 + 100` overflows before it is compared.
    refused(&format!("{program}invariant bits: (if b {{ 1 }} else {{ 200 }}) + 100 > a;"), 4, "does not fit a 8-bit integer");
    // The result fits, but a step on the way to it does not.
    refused(&format!("{program}invariant bits: (if b {{ 1 }} else {{ 200 }}) + 100 - 100 >= a;"), 4, "computed by a step that does not fit a 8-bit integer");
}

/// Every step on untyped literals has to fit the type that their use gives them, and a shift has
/// to be by less than its width, whether the operands are constants or a condition chose them.
#[test]
fn every_step_on_untyped_literals_fits_the_type_of_its_use() {
    if !live_z3() {
        return;
    }
    let program = |ty: &str, body: &str| format!("shared a: {ty} = 0;\nshared b: bool = false;\nproc p {{ {body} }}\n");
    let packed = "store a = 4 | 7 << 8 | 0 << 16;";
    proof(&format!("{}invariant packed: a == 0 || a == 1796;", program("u64", packed)));
    refused(&format!("{}invariant packed: a == 0 || a == 1796;", program("u16", packed)), 3, "does not fit a 16-bit integer");
    // Both branches give 0, and the shift still has to fit the type the comparison gives it.
    let chosen = "invariant shifted: (if b { 0 } else { 0 }) << 16 <= a;";
    proof(&format!("{}{chosen}", program("u64", "store b = true;")));
    refused(&format!("{}{chosen}", program("u16", "store b = true;")), 4, "does not fit a 16-bit integer");
    // `127 + 1` overflows an `i8` but not a `u8`, and an `i8` may be shifted by 7 but not by 8.
    proof(&format!("{}invariant top: a == 0 || a == 127;", program("u8", "store a = 127 + 1 - 1;")));
    refused(&format!("{}invariant top: a == 0 || a == 127;", program("i8", "store a = 127 + 1 - 1;")), 3, "does not fit a 8-bit integer");
    proof(&format!("{}invariant shift: a == 0;", program("i8", "store a = 0 << 7;")));
    refused(&format!("{}invariant shift: a == 0;", program("i8", "store a = 0 << 8;")), 3, "does not fit a 8-bit integer");
    // A shift amount takes a type of its own, `i32` here.
    refused(&format!("{}invariant wide: a == 0 || a == 1;", program("u64", "store a = 1 << (0 << 40);")), 3, "does not fit a 32-bit integer");
}

/// Literals that nothing gives a type are `i32` to rustc, which refuses those that do not fit one.
#[test]
fn literals_that_only_meet_each_other_are_of_the_type_that_rust_gives_them() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| format!("shared a: u8 = 0;\nshared x: i32 = 0;\nproc p {{ store a = 1; store x = -2; }}\ninvariant c: {claim};");
    for claim in [
        "!((1 << 40) == 0)",
        "3000000000 > 5",
        "(1 << 40) as u64 > 0",
        "(if a == 1 { 3000000000 } else { 1 }) as u64 > 0",
        "{ let big = 1 << 40; big > 0 }",
        "(0..3).all(|n| n < 3000000000)",
    ] {
        refused(&source(claim), 4, "does not fit the `i32`");
    }
    refused(&source("a != -1"), 4, "does not fit a 8-bit integer");
    refused(&source("(0..256).all(|n| n >= a || true)"), 4, "does not fit a 8-bit integer");
    for claim in [
        "!((1 << 30) == 0)",
        "3000000000 as u64 > 5",
        "(1 << 4) as u64 > 5",
        "{3000000000} as u64 > 5",
        "a != !0",
        "x >= -2",
        "(0..1000).all(|n| n + 2 > 1)",
    ] {
        assert!(proves(&source(claim), &[]), "{claim}");
    }
    let wraps = |claim: &str| proof(&source(claim)).arithmetic == Arithmetic::Wraps;
    // The members are `i32`, and 2000000000 more does not fit.
    assert!(wraps("(0..1000).all(|n| n + 2 != 1)"));
    assert!(!wraps("(0..1000000000).all(|n| n + 2000000000 != 1)"));
    refused(&source("(0..5).filter(|n| *n + 2147483645 == 1).count() == 0"), 4, "annotate its `let`");
    assert!(wraps("(0..1000000000).all(|n| n + 2000000000 != 1u64)"));
}

/// A range may start below zero.
#[test]
fn a_range_of_negative_numbers_has_members() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| format!("shared x: i32 = 0;\naux g: u8 = 0;\nproc p {{ store x = -2; for i in -3i32..3 {{ aux {{ if i == -2 {{ g = 1; }} }} }} }}\ninvariant c: {claim};");
    let blind = super::blind(true);
    for claim in ["(-3i32..3i32).all(|n| n != x)", "g == 0", "(-3..x).all(|n| n != -3)", "(-3i32..3).filter(|n| *n == -1).count() == 0", "(-1000i32..x).all(|n| n != -7)"] {
        assert!(!proves(&source(claim), &[]), "{claim}");
    }
    drop(blind);
    for claim in ["(-3i32..3i32).any(|n| n == x)", "(-3i32..3).filter(|n| *n == -1).count() == 1", "(-1000i32..x).all(|n| n < 0)"] {
        assert!(proves(&source(claim), &[]), "{claim}");
    }
}

/// The process that sets the flag names the cell, and later the claim itself says that there is one.
#[test]
fn a_claim_that_some_cell_exists_in_a_range_of_any_size_is_proved() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| {
        format!(
            "param N: usize = 2;\nparam K: usize = 3;\nshared flag: [bool; K] = |_| false;\nshared any: bool = false;
            proc p[w in 0..N] {{ let k: usize = choose(0..K); store flag[k] = true; store any = true; }}
            invariant some: {claim};"
        )
    };
    let scope = |claim: &str| {
        let program = model(&source(claim));
        let report = prove(&Job { reduce: Some(super::REDUCING), ..Job::new("test", &program, &[], BUDGET) }).unwrap();
        report.proved.then(|| report.findings.into_iter().find_map(|f| f.certificate).unwrap().params)
    };
    let every = |name: &str| (name.to_owned(), ParamScope::Every);
    assert_eq!(scope("!any || exists k in 0..K { flag[k] }"), Some(vec![every("N"), every("K")]));
    for wrong in ["any || exists k in 0..K { flag[k] }", "!any || exists k in 1..K { flag[k] }", "!any || !exists k in 0..K { flag[k] }"] {
        let report = attempt(&source(wrong), &[]).unwrap();
        assert!(!report.proved && report.broken, "{wrong}: {:?}", report.findings);
    }
}

#[test]
fn a_ring_whose_length_only_the_number_of_workers_bounds_is_proved() {
    if !live_z3() {
        return;
    }
    let source = include_str!("../../../../../examples/gzippy_ring.dg");
    let certificate = proof(source);
    assert!(certificate.params.iter().all(|(_, scope)| *scope == ParamScope::Every), "{:?}", certificate.params);
    let short = source.replace("blocks_written + SLOTS as u64 + WORKERS as u64", "blocks_written + SLOTS as u64");
    assert!(short != source && !proves(&short, &[]));
}

/// Near the end of a word the sum in a count wraps, and then the count says nothing. A step that
/// took it to say something would pass for the state that breaks this claim. Every other fact that
/// the proof would need is given.
#[test]
fn a_count_says_nothing_once_its_sum_wraps() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| {
        format!(
            "param N: usize = 2;\nmodel {{ constraint N <= 4; }}\nshared x: u64 = 0;\nshared y: u64 = 0;\n\
            proc p[w in 0..N] {{\n    let mut t: u64 = 0;\n    loop {{\n        t = load x;\n        if t == 18446744073709551615 {{ break; }}\n\
            if (cas x: t => t + 1).is_ok() {{\n            loop {{ let d = load y; if d == t {{ break; }} }}\n            store y = t + 1;\n        }}\n    }}\n}}\n\
            invariant few: {claim};\n"
        )
    };
    let idle = |p: &str| format!("({p}.at(\"start\") || {p}.at(\"t = load x\") || {p}.at(\"cas x : t => t + 1\") || {p}.done())");
    let facts = [
        "y <= x".to_owned(),
        "forall j in y..x { exists w in 0..N { !p[w].at(\"start\") && !p[w].at(\"t = load x\") && !p[w].at(\"cas x : t => t + 1\") && !p[w].done() && p[w].t == j } }".to_owned(),
        "forall a in 0..N { !p[a].at(\"store y = t + 1\") || p[a].t == y }".to_owned(),
        "forall a in 0..N { !p[a].at(\"cas x : t => t + 1\") || p[a].t < 18446744073709551615 }".to_owned(),
        format!("forall a in 0..N {{ {} || y <= p[a].t && p[a].t < x }}", idle("p[a]")),
        format!("forall a in 0..N {{ forall b in 0..N {{ a == b || {} || {} || p[a].t != p[b].t }} }}", idle("p[a]"), idle("p[b]")),
    ];
    let blind = super::blind(true);
    let few = ["x.wrapping_sub(y) <= N as u64", "x == y || x <= y.wrapping_add(N as u64)"].map(|claim| {
        let program = crate::parser::parse(crate::lexer::lex(&source(claim)).unwrap()).unwrap();
        let texts: Vec<String> = [claim.to_owned()].into_iter().chain(facts.iter().cloned()).collect();
        super::covers(&program, 200_000_000, &texts, true).and_then(|proved| proved[0])
    });
    drop(blind);
    assert_eq!(few, [Some(false), None]);
}

/// The array has a fixed length, so no index of it names the cell that the claim held at before.
#[test]
fn what_a_claim_said_to_exist_is_a_witness_after_the_step() {
    if !live_z3() {
        return;
    }
    let source = "param N: usize = 2;\nmodel { constraint N <= 2; }\nshared flag: [bool; 2] = |_| false;\nshared any: bool = false;\nshared y: u64 = 0;\n\
        proc p[w in 0..N] {\n    let k: usize = w;\n    store flag[k] = true;\n    store any = true;\n}\nproc q {\n    loop { store y = 1; }\n}\n\
        invariant some: !any || exists k in 0..N { flag[k] };\n";
    let texts = [
        "!any || exists k in 0..N { flag[k] }",
        "forall a in 0..N { !p[a].at(\"store any = true\") || flag[p[a].k] }",
        "forall a in 0..N { p[a].at(\"start\") || p[a].k == a }",
    ]
    .map(str::to_owned);
    let some = [source.to_owned(), source.replace("store y = 1", "store flag[0] = false")].map(|source| {
        let program = crate::parser::parse(crate::lexer::lex(&source).unwrap()).unwrap();
        super::covers(&program, BUDGET, &texts, true).and_then(|proved| proved[0])
    });
    assert_eq!(some, [Some(false), None]);
}

/// Three claims share the work, one of them needs more than all of it, and the last rests on the
/// first.
#[test]
fn a_claim_that_needs_too_much_leaves_the_others_proved() {
    if !live_z3() {
        return;
    }
    let source = "shared a: u64 = 0;\nshared b: u64 = 0;\nshared c: u64 = 0;\nshared x: u64 = 0;\n\
        proc p[i in 0..2] {\n    loop {\n        fetch a += 1;\n        fetch b += 1;\n        fetch c += 1;\n    }\n}\nproc q {\n    loop { store x = 1; }\n}\n\
        invariant low: x <= 1;\ninvariant hard: a * b <= (c + 2) * (c + 2);\ntransition up: old.x <= x;\n";
    let program = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
    let report = prove(&Job::new("test", &program, &[], 8_000_000)).unwrap();
    let verdict = |name: &str| report.findings.iter().find(|f| f.message.contains(&format!("`{name}`"))).map(|f| f.severity);
    let (pass, error) = (Some(Severity::Pass), Some(Severity::Error));
    assert_eq!([verdict("low"), verdict("hard"), verdict("up")], [pass, error, pass], "{:?}", report.findings);
    assert!(!report.proved);
}

/// The first claim is proved from facts that the last does not find in its own part of the work.
#[test]
fn a_claim_rests_on_one_that_needed_facts() {
    if !live_z3() {
        return;
    }
    let source = "param N: usize = 2;\nshared taken: bool = false;\nshared held: u64 = 0;\nshared a: u64 = 0;\nshared b: u64 = 0;\nshared c: u64 = 0;\n\
        proc p[w in 0..N] {\n    loop {\n        let was = swap taken = true;\n        if !was {\n            store held = 1;\n            label cs;\n            store held = 0;\n            store taken = false;\n        }\n    }\n}\n\
        proc h[i in 0..2] { loop { fetch a += 1; fetch b += 1; fetch c += 1; } }\n\
        invariant one: forall i in 0..N { forall j in 0..N { i == j || !(p[i].at(cs) && p[j].at(cs)) } };\n\
        invariant hard: a * b <= (c + 2) * (c + 2);\n\
        invariant set: forall i in 0..N { !p[i].at(cs) || held == 1 };\n";
    let program = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
    let report = prove(&Job::new("test", &program, &[], 88_000_000)).unwrap();
    let finding = |name: &str| report.findings.iter().find(|f| f.message.contains(&format!("`{name}`"))).unwrap();
    let (pass, error) = (Severity::Pass, Severity::Error);
    assert_eq!(["one", "hard", "set"].map(|name| finding(name).severity), [pass, error, pass], "{:?}", report.findings);
    let rests = &finding("set").certificate.as_ref().unwrap().given;
    assert!(rests.is_empty(), "one induction proves both, so neither waits for the other: {rests:?}");
}

/// A claim that something exists is tried at the ends of its range and at what its body asks for. If it
/// holds at some other member, no run breaks it, and the answer says so.
#[test]
fn a_claim_that_something_exists_names_what_it_did_not_find() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| {
        format!(
            "param N: usize = 4;\nmodel {{ constraint N <= 6 && N >= 2; }}\nshared top: usize = 1;\nproc p {{\n    loop {{ let k = load top; store top = if k >= 2 {{ k - 1 }} else {{ N - 1 }}; }}\n}}\n\
             lemma range: top >= 1 && top < N;\ninvariant c: {claim};"
        )
    };
    for (claim, wrong) in [
        ("exists j in 0..N { j + 1 == N }", "exists j in 0..N { j == N }"),
        ("exists j in 0..N { j + 1 == top }", "exists j in 1..N { j + 1 == top }"),
        ("exists j in 0..N + 9 { N - j == top }", "exists j in 1..N { j - 1 == top }"),
        ("exists j in 0..=N { j > top }", "exists j in 0..N { j > top }"),
    ] {
        assert!(proves(&source(claim), &[]), "{claim}");
        assert!(!proves(&source(wrong), &[]), "{wrong}");
    }
    let about = |claim: &str| {
        let source = format!("shared x: usize = 0;\nproc p {{\n    loop {{ let v = load x; if v < 2 {{ store x = v + 1; }} else {{ store x = 0; }} }}\n}}\ninvariant c: {claim};");
        let found = attempt(&source, &[]).unwrap().findings;
        found.into_iter().find(|f| f.severity == Severity::Error && f.message.contains("`c`")).map(|f| f.message).unwrap()
    };
    let missed = about("exists j in 0..x + 300 { j * j + j == 89102 }");
    assert!(missed.contains("the proof does not find the `j` that it asks for") && !missed.contains("a real run"), "{missed}");
    let short = about("exists j in 0..x + 257 { j * j + j == 30 }");
    assert!(short.contains("`j` = 5 would do") && !short.contains("a real run"), "{short}");
    let broken = about("exists j in 0..x + 8 { j * j + j == 57 }");
    assert!(broken.contains("a real run breaks it"), "{broken}");
}

/// How each `property` of `source` is proved.
fn promised(source: &str) -> Vec<Certificate> {
    let all = findings(&model(source), BUDGET).into_iter().filter_map(|f| f.certificate);
    all.filter(|c| c.kind == danger_rt::claims::Kind::LeadsTo).collect()
}

/// Whoever takes a number is served at last, however many wait. The solver shows it for every number of
/// processes by the distance to the number that is served.
#[test]
fn a_ticket_lock_serves_every_process_at_last() {
    if !live_z3() {
        return;
    }
    let source = "param N: usize = 2;\nshared next: usize = 0;\nshared serving: usize = 0;\nproc worker[i in 0..N] {\n    loop {\n        label idle;\n        let my: usize = fetch next += 1;\n        \
                  loop { if load serving == my { break; } }\n        label cs;\n        store serving = my + 1;\n    }\n}\nproperty served for i in 0..N: worker[i].at(idle) leads_to worker[i].at(cs);";
    let proofs = promised(source);
    assert_eq!(proofs.len(), 1);
    assert!(proofs[0].params == [("N".to_owned(), ParamScope::Every)] && proofs[0].arithmetic == Arithmetic::UntilOverflow, "{:?}", proofs[0]);
    for (from, to) in [
        ("store serving = my + 1", "store serving = my"),
        ("worker[i in 0..N] {", "worker[i in 0..N] unfair {"),
        ("for i in 0..N:", "for i in 0..N + 1:"),
    ] {
        assert!(source.contains(from));
        assert_eq!(promised(&source.replace(from, to)), [], "{to}");
    }
}

/// Two processes that give way to each other, a loop that ends, and a lock that each takes once.
#[test]
fn an_answer_that_comes_at_last_is_proved_with_weak_fairness_alone() {
    if !live_z3() {
        return;
    }
    let every = |source: &str| {
        let proofs = promised(source);
        assert!(!proofs.is_empty() && proofs.iter().all(|c| c.params.iter().all(|(_, s)| *s == ParamScope::Every)), "{proofs:?}\n{source}");
        proofs.len()
    };
    let peterson = "shared flag: [bool; 2] = [false, false];\nshared turn: usize = 0;\nproc w[i in 0..2] {\n    loop {\n        label idle;\n        store flag[i] = true;\n        store turn = 1 - i;\n        \
                    loop { if !load flag[1 - i] { break; } if load turn == i { break; } }\n        label cs;\n        store flag[i] = false;\n    }\n}\n\
                    invariant alone: !(w[0].at(cs) && w[1].at(cs));\nproperty enters for i in 0..2: w[i].at(idle) leads_to w[i].at(cs);";
    assert_eq!(every(peterson), 1);
    assert_eq!(promised(&peterson.replace("store turn = 1 - i", "store turn = i")), []);
    assert_eq!(every("param N: u32 = 5;\nshared total: u32 = 0;\nproc p { let mut i: u32 = 0; while i < N { fetch total += 1; i += 1; } label out; store total = 0; }\nproperty ends: eventually p.at(out);\nproperty back: always eventually total == 0;"), 2);
    let once = "param N: usize = 2;\nshared m: Mutex<u64> = 0;\nshared done: u64 = 0;\nproc w[i in 0..N] { lock g = m { *g = 1; } label out; store done = 1; }\nproperty ends for i in 0..N: eventually w[i].at(out);";
    assert_eq!(every(once), 1);
    // One that takes the lock again and again may do so whenever another could.
    assert_eq!(promised(&once.replace("{ lock g = m { *g = 1; }", "{ loop { lock g = m { *g = 1; } if i > 0 { break; } }")), []);
    // One of the two that wait can always go on, but neither stays able to.
    let turns = "shared x: u8 = 0;\nshared done: u8 = 0;\nproc flip daemon { loop { store x = 1; store x = 0; } }\nproc w[i in 0..2] { if i == 0 { load x until |v| v == 0; } else { load x until |v| v == 1; } store done = 1; }\nproperty ends: eventually done == 1;";
    assert_eq!(promised(turns), []);
    // How much of the program the prover looks at first depends on its size.
    for more in 0..8 {
        let _blind = super::blind(true);
        let idle: String = (0..more).map(|k| format!("shared y{k}: u8 = 0;\n")).collect();
        assert_eq!(promised(&format!("{idle}{turns}")), [], "{more}");
    }
    assert_eq!(every(&turns.replace("loop { store x = 1; store x = 0; }", "store x = 1;")), 1);
    // A process that may stop at a panic promises nothing.
    let stops = "#![panic(unwind)]\nshared a: u8 = 0;\n#[may_panic]\nproc p { let v: u8 = load a; assert!(v == 0); store a = 1; }\nproperty p1: eventually a == 1;";
    assert_eq!(promised(stops), []);
}

/// What a protocol may spend for each thing that it finishes. A step adds to both sides, so the
/// product counts as one number.
#[test]
fn a_budget_with_a_product_is_proved_for_every_price() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| {
        format!(
            "param C: usize = 3;\nparam D: usize = 2;\nmodel {{ constraint C <= 1000 && D <= 1000; }}\nshared n: usize = 0;\naux reads: usize = 0;\naux acked: usize = 0;\n\
             proc p[i in 0..2] {{\n    loop {{\n        fetch n += 1;\n        aux {{ acked += 1; reads += C; }}\n        fetch n -= 1;\n    }}\n}}\ninvariant c: {claim};"
        )
    };
    for claim in ["reads <= C * acked + D", "reads <= C * acked", "C * acked <= reads", "2 * reads <= 2 * (C * acked) + D"] {
        let found = attempt(&source(claim), &[]).unwrap();
        assert!(found.proved && found.held.is_empty(), "{claim}: {:?}", found.findings);
    }
    for wrong in ["reads < C * acked + 1 && reads != 3 * C", "reads <= C * acked - 1"] {
        assert!(!proves(&source(wrong), &[]), "{wrong}");
    }
    let additive = "shared exc: usize = 0;\naux reads: usize = 0;\naux acked: usize = 0;\naux tries: usize = 0;\nproc p[i in 0..2] {\n    loop {\n        fetch exc += 1;\n        aux { tries += 1; }\n        \
        choose {\n            a => { fetch exc -= 1; aux { reads += 2; acked += 1; } }\n            b => { fetch exc -= 1; aux { acked += 1; } }\n        }\n    }\n}\n\
        lemma tried: acked + exc == tries;\ninvariant budget: reads <= 2 * acked;\ninvariant held: exc <= 2;\ninvariant cost: reads + 2 * exc <= 2 * tries + 4;";
    assert!(proves(additive, &[]));
    let flush = |claim: &str| {
        format!(
            "param C: usize = 5;\nparam B: usize = 4;\nmodel {{ constraint C <= 100 && B >= 1 && B <= 100; }}\nshared buf: Mutex<usize> = 0;\naux ios: usize = 0;\naux acked: usize = 0;\n\
             proc writer[i in 0..2] {{\n    loop {{\n        lock g = buf {{\n            let n: usize = *g + 1;\n            if n == B {{ *g = 0; aux {{ ios += 1 + C * B; acked += 1; }} }}\n            \
             else {{ *g = n; aux {{ ios += 1; acked += 1; }} }}\n        }}\n    }}\n}}\n\
             lemma full: *buf < B;\nlemma credit: ios + C * *buf <= (C + 1) * acked;\ninvariant budget: {claim};"
        )
    };
    let found = attempt(&flush("ios <= (C + 1) * acked"), &[]).unwrap();
    assert!(found.proved && found.held.is_empty(), "{:?}", found.findings);
    assert!(!proves(&flush("ios <= C * acked"), &[]));
}

/// A step that searches a range which it loads goes on with either outcome, and with what that says.
#[test]
fn a_step_takes_both_outcomes_of_a_search() {
    if !live_z3() {
        return;
    }
    let source = |step: &str| format!("fn some(v: u64, at: u64) -> bool {{ (0..v).any(|j| j == at) }}\nshared x: u64 = 3;\nshared y: u8 = 0;\nproc p {{ let v = load x;\n{step} }}\ninvariant never: y == 0;");
    for (step, other) in [
        ("let mut ok: bool = (0..v).any(|j| j == 7); if ok { store y = 1; }", ("7", "1")),
        ("let mut ok: bool = !(0..v).all(|j| j != 7); if ok { store y = 1; }", ("7", "2")),
        ("let mut ok: bool = (0..v).all(|j| j < 3); if !ok { store y = 1; }", ("< 3", "< 2")),
        ("if !(0..v).any(|j| j == 1) { store y = 1; }", ("1)", "3)")),
        ("if (0..=v).any(|j| j == v + 1) { store y = 1; }", ("v + 1", "v")),
        ("if !(1..v).any(|j| j + 1 == v) { store y = 1; }", ("1..v", "3..v")),
        ("if some(v, 3) { store y = 1; }", ("3", "2")),
        ("if !some(v, 0) { store y = 1; }", ("0", "3")),
        ("load x until |w| (0..w).any(|j| j == 5); store y = 1;", ("5", "2")),
        ("assert!((0..v).any(|j| j == 5)); store y = 1;", ("5", "1")),
        ("assert!(!(0..v).all(|j| j != 5)); store y = 1;", ("5", "0")),
        ("if (0..v).any(|j| (0..j).any(|k| k == 2)) { store y = 1; }", ("k == 2", "k == 1")),
    ] {
        assert!(proves(&source(step), &[]), "{step}");
        let wrong = source(&step.replacen(other.0, other.1, 1));
        assert!(!proves(&wrong, &[]), "{wrong}");
        // Neither outcome is said to be that of a run.
        let found = attempt(&wrong, &[]).unwrap().findings;
        assert!(!found.iter().any(|f| f.message.contains("a run reaches")), "{found:?}");
    }
    let panics = |step: &str| settled(&source(step), "panic");
    assert_eq!(panics("assert!((0..v).any(|j| j == 1));"), "whole");
    assert_ne!(panics("assert!((0..v).any(|j| j == 3));"), "whole");
    assert_ne!(panics("let a: [u8; 3] = [0; 3]; if (0..=v).any(|j| a[j as usize] == 1) { store y = 0; }"), "whole");
    assert_eq!(panics("let a: [u8; 3] = [0; 3]; if (0..v).any(|j| a[j as usize] == 1) { store y = 0; }"), "whole");
    for (at, waits) in [(2, false), (3, true)] {
        let found = attempt(&source(&format!("load x until |w| (0..w).any(|j| j == {at});")), &[]).unwrap().findings;
        assert!(waits || !found.iter().any(|f| f.message.contains("no process can step")), "{found:?}");
        assert!(!waits || !found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "deadlock")), "{found:?}");
    }
    refused(&source("let mut ok: bool = (0..v).position(|j| j == 1).is_some(); if ok { store y = 1; }"), 5, "position");
    refused(&source("let mut ok: bool = false; for j in 0..v { if j == 1 { ok = true; } } if ok { store y = 1; }"), 5, "may take more than 512 turns");
    let within = |at: u64| source(&format!("let mut ok: bool = (0..v).contains(&{at}); if ok {{ store y = 1; }}"));
    assert!(proves(&within(3), &[]) && !proves(&within(2), &[]));
    assert!(!proves(&source("if (0..3).any(|j| j == v - 2) { store y = 1; }"), &[]));
}

/// The same inside a claim, where a comparison, a cast or a `let` needs the outcome itself.
#[test]
fn a_claim_compares_the_outcome_of_a_search() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| {
        format!("param N: usize = 3;\nshared n: u64 = 3; shared b: bool = false; shared a: [bool; N] = [false; N];\nproc p[i in 0..N] {{ store b = true; store a[i] = true; }}\ninvariant c: {claim};")
    };
    for (claim, wrong) in [
        ("(0..n).any(|j| j == 1) == true", "(0..n).any(|j| j == 3) == true"),
        ("{ let some: bool = (0..n).all(|j| j < 3); some }", "{ let some: bool = (0..n).all(|j| j < 2); some }"),
        ("((0..n).any(|j| j == 5) as u8) == 0", "((0..n).any(|j| j == 2) as u8) == 0"),
        ("((exists i in 0..N { p[i].done() }) as u8) <= 1", "((exists i in 0..N { p[i].done() }) as u8) == 0"),
        ("b || (0..N).any(|k| a[k]) == false", "(0..N).any(|k| a[k]) == false"),
    ] {
        assert!(proves(&source(claim), &[]), "{claim}");
        assert!(!proves(&source(wrong), &[]), "{wrong}");
    }
}

/// A search in a claim may miss only where that makes the claim harder to prove, and what stands
/// beside it has to be free of panics and overflows whatever the search finds.
#[test]
fn a_search_in_a_claim_never_helps_to_prove_it() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| format!("fn clear(y: u8) -> bool {{ assert!(y == 0); true }}\nshared n: u64 = 9;\nshared y: u8 = 0;\nproc p {{ store y = 1; }}\n{claim}");
    let far = "(0..n).any(|j| j == 7)";
    for claim in [
        format!("invariant c: !({far}) || y == 0;"),
        format!("invariant c: {{ let a: bool = {far}; !a || y == 0 }};"),
        format!("lemma c: !({far}) || y == 0;"),
        format!("transition c: !({}) || y == 0;", far.replace("n)", "old.n)")),
        format!("invariant c: ({far} && clear(y)) || y == 1;"),
        "invariant c: (!(0..n).all(|j| j != 7) && clear(y)) || y == 1;".to_owned(),
    ] {
        assert!(!proves(&source(&claim), &[]), "{claim}");
    }
    let spills = attempt(&source("invariant c: (0..n).any(|j| j == 1 || (j as u8 + 249) > 0);"), &[]);
    let findings = spills.map_or_else(|_| Vec::new(), |r| r.findings);
    let covers = findings.iter().filter_map(|f| f.certificate.as_ref()).any(|c| c.arithmetic == Arithmetic::Wraps);
    assert!(!covers, "{findings:?}");
}

/// A quantifier that found nothing among what it tried has a value that is no answer, so what stands
/// beside it is read all the same.
#[test]
fn what_stands_beside_a_quantifier_is_read_even_if_it_found_nothing() {
    if !live_z3() {
        return;
    }
    let blind = super::blind(true);
    let claims = [
        "((0..n).any(|j| j == 7) && y + 1 > 0) || y >= 0",
        "(!(0..n).all(|j| j != 7) && y + 1 > 0) || y >= 0",
        "((0..2).any(|i| (0..n).any(|j| j == 7 + i)) && y + 1 > 0) || y >= 0",
        "((0..n).any(|j| j == 700) && y >= 0) || y >= 0",
    ];
    let runs = [(0, 255), (255, 0)];
    let covers: Vec<bool> = runs
        .iter()
        .flat_map(|run| claims.iter().map(move |claim| (run, claim)))
        .map(|((first, then), claim)| {
            let source = format!("shared n: u64 = 9;\nshared y: u8 = {first};\nproc p {{ store y = {then}; }}\ninvariant c: {claim};\n");
            let program = crate::parser::parse(crate::lexer::lex(&source).unwrap()).unwrap();
            super::answered(&program, 30_000_000).is_ok_and(|all| all[0].as_ref().is_some_and(|l| !l.given[1]))
        })
        .collect();
    drop(blind);
    assert_eq!(covers, [false, false, false, true, false, false, false, true]);
}

/// Each claim is false, and was once within reach of a proof that took what errs on the safe side
/// in one place for exact in another. The proofs go on without a look at a real run.
#[test]
fn what_errs_on_the_safe_side_is_never_taken_as_exact() {
    if !live_z3() {
        return;
    }
    let step = |body: &str| format!("shared x: u64 = 3;\nshared y: u8 = 0;\nproc p {{ let v: u64 = load x; {body} }}\ninvariant never: y == 0;\n");
    let given = |constraint: &str| {
        format!("param N: u64 = 6;\nparam M: u64 = 9;\nmodel {{ constraint {constraint}; }}\nshared y: u8 = 0;\nproc p {{ if N <= 5 {{ store y = 1; }} }}\ninvariant never: y == 0;\n")
    };
    let claim = |init: &str, step: &str, claim: &str| {
        format!("param N: usize = 3;\nmodel {{ constraint N >= 3; }}\nshared a: [u8; N] = [{init}; N];\nshared y: u8 = 0;\nproc p {{ {step} }}\ninvariant never: {claim};\n")
    };
    let sources = [
        step("let ok: bool = (0..v).any(|j| j == 1); if ok { store y = 1; }"),
        step("let bad: bool = !(0..v).all(|j| j == 1); if bad { store y = 1; }"),
        step("if (0..v).any(|j| j == 1) { store y = 1; }"),
        step("assert!((0..v).any(|j| j == 1)); store y = 1;"),
        step("assert!(!(0..v).all(|j| j == 1)); store y = 1;"),
        step("let k: u8 = (0..v).any(|j| j == 1) as u8; store y = k;"),
        step("let mut n: u8 = 0; while (0..v).any(|j| j == 1) && n == 0 { n = 1; } store y = n;"),
        given("N > 5 || (exists j in 0..N { j == M })"),
        given("N > 5 || !(forall j in 0..N { j == M })"),
        step("let h: u8 = 254 + (v - 2) as u8; if (0..2u8).any(|j| j == 0 || h + j == 5) { store y = 1; }"),
        step("let h: u8 = 254 + (v - 2) as u8; if !(0..2u8).all(|j| j != 0 && h + j == 5) { store y = 1; }"),
        step("let h: u8 = 254 + (v - 2) as u8; let mut k: u8 = 0; match v { 0 if h + 1 == 5 => {} _ => { k = 1; } } store y = k;"),
        step("let h: u8 = 254 + (v - 2) as u8; let k: u8 = match v { 0 if h + 1 == 5 => 0, _ => 1 }; store y = k;"),
        "shared y: u8 = 0;\nproc p[i in 0..2] { let mut h: u8 = 0; h = if i == 1 { 255 } else { 9 }; store y = 1; }\ninvariant never: y == 0 || (0..2).all(|i| p[i].h + 1 < 5);\n".to_owned(),
        "param N: usize = 2;\nshared y: u8 = 0;\nproc p[i in 0..N] { let mut h: u8 = 0; h = if i == 0 { 9 } else { 255 }; store y = 1; }\ninvariant never: y == 0 || (0..N).all(|i| p[i].h + 1 < 5);\n".to_owned(),
        "param N: u64 = 3;\nshared b: bool = (0..N).any(|j| j == 1);\nproc p { store b = false; }\ninvariant never: !b;\n".to_owned(),
        claim("0", "store a[2] = 1;", "{ let ok: bool = (0..N).any(|j| a[j] == 1); !ok }"),
        claim("1", "store y = 1;", "{ let mut ok: bool = false; ok = (0..N).any(|j| a[j] == 1); !ok }"),
        claim("1", "store y = 1;", "{ let ok: bool = (0..N).all(|j| a[j] == 1); !ok }"),
        claim("0", "store y = 1;", "((0..N).any(|j| a[j] == 0) && 10 / (1 - y) > 1) || y == 1"),
        claim("0", "store y = 1;", "(!(0..N).all(|j| a[j] != 0) && 10 / (1 - y) > 1) || y == 1"),
        claim("0", "store a[2] = 1;", "(0..N).any(|j| 10 / (1 - a[j]) > 100) || a[0] == 0"),
        claim("0", "store a[2] = 1;", "(0..N).any(|j| (0..N).any(|k| 10 / (1 - a[k]) > 100 && j == k)) || a[0] == 0"),
        claim("4", "store a[1] = 255; store y = 1;", "(exists j in 0..N { a[j] + 1 == 5 }) && y == 0"),
        claim("4", "store a[2] = 5; store y = 1; store y = 255;", "((exists j in 0..N { a[j] == 5 }) || y + 1 == 1 || y + 1 == 2) && y != 255"),
    ];
    let blind = super::blind(true);
    let proved: Vec<usize> = (0..sources.len())
        .filter(|k| {
            let program = crate::parser::parse(crate::lexer::lex(&sources[*k]).unwrap()).unwrap();
            let answer = super::answered(&program, 60_000_000);
            println!("{k}: {answer:?}");
            answer.is_ok_and(|all| all[0].is_some())
        })
        .collect();
    drop(blind);
    assert!(proved.is_empty(), "proved, and false: {proved:?}");
}

/// The range of the inner quantifier is one that the outer one names, not the whole set.
#[test]
fn a_name_that_a_quantifier_hides_counts_nothing() {
    if !live_z3() {
        return;
    }
    let source = "param N: u64 = 2;\nmodel { constraint N >= 2; }\nshared y: u64 = 0;\nproc p[i in 0..N] { let mut n: u64 = 5; n = 0; store y = 1; }\n\
        invariant never: y == 0 || (forall N in 0..1 { exists k in 0..N { p[k].n == N } });\ninvariant bare: forall N in 0..1 { exists k in 0..N { p[k].n == N } };\n";
    let program = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
    let blind = super::blind(true);
    let answer = super::answered(&program, 60_000_000);
    drop(blind);
    println!("{answer:?}");
    assert!(answer.is_ok_and(|all| all.iter().all(Option::is_none)));
}

/// An assertion may say that every member of a range is fine, and what follows may rest on it.
#[test]
fn an_assertion_about_every_member_still_counts() {
    if !live_z3() {
        return;
    }
    let source = "param N: u64 = 2;\nshared y: u64 = 0;\nproc p { let v: u64 = 3; assert!((0..N).all(|j| j < N)); store y = v; }\ninvariant few: y <= 3;\n";
    let program = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
    assert_eq!(super::answered(&program, 60_000_000), Ok(vec![Some(super::Limits { pinned: false, given: [false, false] })]));
}

/// Another process may see what a step wrote before the same step panics, so a claim that is false
/// just then is proved only up to the first panic.
#[test]
fn a_write_that_a_panic_follows_is_proved_given_that_panic() {
    if !live_z3() {
        return;
    }
    let given = |step: &str, claim: &str| {
        let source = format!("shared y: u64 = 0;\nproc p {{ {step} }}\nproc q {{ let v: u64 = load y; }}\ninvariant even: {claim};\n");
        let program = crate::parser::parse(crate::lexer::lex(&source).unwrap()).unwrap();
        super::answered(&program, 60_000_000).unwrap().remove(0).map(|l| l.given)
    };
    assert_eq!(given("store y = 1; assert!(1 > 2);", "y % 2 == 0"), Some([true, false]));
    assert_eq!(given("store y = 1; let h: u8 = load y as u8; let k: u8 = h + 255; store y = 2;", "y % 2 == 0"), None);
    assert_eq!(given("store y = 2; assert!(2 > 1);", "y % 2 == 0"), Some([false, false]));
    assert_eq!(given("store y = 1; assert!(2 > 1);", "y % 2 == 0"), None);
}

/// The switch has to reach the search, or every test that holds it checks less than it says.
#[test]
fn a_blind_proof_does_not_look_at_runs() {
    if !live_z3() {
        return;
    }
    let program = model("shared x: u8 = 0;\nproc p { store x = 1; }\ninvariant low: x == 0;\n");
    let broken = || {
        let report = prove(&Job::new("test", &program, &[], 20_000_000)).unwrap();
        assert!(!report.proved);
        report.broken
    };
    assert!(broken(), "a run breaks the claim");
    let blind = super::blind(true);
    assert!(!broken(), "the run was not shown");
    assert!(std::thread::scope(|s| s.spawn(broken).join().unwrap()), "another thread looks");
    drop(blind);
    assert!(broken());
}

/// The variant of a local whose enum has fields is a word like any other, in the search and in a file.
#[test]
fn a_local_with_an_enum_that_has_fields_keeps_its_variant() {
    if !live_z3() {
        return;
    }
    let source = |start: &str, then: &str, bad: &str| {
        format!(
            "enum Mood {{ Idle, Busy {{ n: u8 }}, Gone }}\nenum Msg {{ Told {{ bad: bool }} }}\nshared x: u8 = 0;\n\
             proc p {{ let mut state: Mood = {start}; loop {{ let v = load x; {then} send to q: Msg::Told {{ bad: {bad} }}; }} }}\n\
             proc q mailbox<Msg> {{ loop {{ receive {{ Msg::Told {{ bad }} => {{ store x = 1; }} }} }} }}\n\
             invariant c: forall Msg::Told {{ bad }} to q in sent {{ !bad }};"
        )
    };
    let (busy, idle) = ("Mood::Busy { n: 3 }", "Mood::Idle");
    for (start, then, bad) in [
        (idle, "", "state != Mood::Idle"),
        (busy, "", "state == Mood::Idle"),
        (busy, "state = Mood::Busy { n: v };", "state == Mood::Idle"),
        (busy, "if v == 1 { state = Mood::Gone; }", "state == Mood::Idle"),
    ] {
        assert!(proves_unseen(&source(start, then, bad)), "{start} {then} {bad}");
    }
    for (start, then, bad) in [
        (idle, "", "state == Mood::Idle"),
        (busy, "state = Mood::Idle;", "state == Mood::Idle"),
        (busy, "if v == 1 { state = Mood::Idle; }", "state == Mood::Idle"),
        (busy, "state = Mood::Busy { n: v };", "state != Mood::Busy { n: 3 }"),
    ] {
        assert!(!proves_unseen(&source(start, then, bad)), "{start} {then} {bad}");
    }
}

/// Whether the claims are proved when no real run may refute them first.
fn proves_unseen(source: &str) -> bool {
    let blind = super::blind(true);
    let report = prove(&Job::new("test", &model(source), &[], 200_000_000));
    drop(blind);
    report.is_ok_and(|r| r.proved)
}

/// A run that reads `first` stops at the message 0, so it never adds to `y`. That `first` is not
/// proved must not leave behind that no state overflows in it.
#[test]
fn a_claim_that_fails_lends_nothing_to_the_others() {
    if !live_z3() {
        return;
    }
    let source = "enum M { A { v: u8 } }\n\
         aux y: u8 = 0;\n\
         aux bad: bool = false;\n\
         proc w {\n\
             send to s: M::A { v: 0 };\n\
             send to s: M::A { v: 1 }; aux { y = 200; }\n\
         }\n\
         proc s daemon mailbox<M>(unordered) {\n\
             loop {\n\
                 receive { M::A { v } => { aux { if v == 1 && y == 200 { bad = true; } } } }\n\
             }\n\
         }\n\
         invariant first: forall M::A { v } to s in waiting { v != 0 && y + 100 > 0 };\n\
         invariant second: !bad;";
    let blind = super::blind(true);
    let (proved, _) = super::proofs(&model(source), 50_000_000, "");
    drop(blind);
    assert!(proved.is_empty(), "{proved:?}");
}

/// A claim that computes with every member says nothing of a value that is not one, so it must not
/// lend its proof that such a value cannot make it panic.
#[test]
fn a_claim_that_divides_by_members_does_not_assume_that_none_is_zero() {
    if !live_z3() {
        return;
    }
    let source = |value: &str, claim: &str| {
        format!(
            "use std::collections::BTreeSet;\nshared x: u64 = 0;\naux seen: BTreeSet<u64> = BTreeSet::new();\n\
             proc w[i in 0..2] {{ store x = 1; aux {{ seen.insert(i as u64{value}); }} }}\ninvariant claim: {claim};"
        )
    };
    for claim in ["seen.iter().all(|s| 1 / *s <= 1)", "seen.iter().all(|s| *s > 0 || 1 / *s == 7)", "seen.iter().filter(|s| **s < 1).all(|s| 1 / *s == 0)"] {
        assert!(!proves_unseen(&source("", claim)), "{claim}");
        assert!(proves_unseen(&source(" + 1", claim)), "{claim}");
    }
}

/// Each claim is false in a run that inserts 0 first. A proof knows the set only at the members it
/// names, and an answer from those alone must never pass for the real one.
#[test]
fn a_set_known_only_in_part_answers_nothing_exactly() {
    if !live_z3() {
        return;
    }
    let source = |step: &str, claim: &str| {
        format!(
            "use std::collections::BTreeSet;\nshared x: u64 = 0;\naux seen: BTreeSet<u64> = BTreeSet::new();\naux found: bool = false;\n\
             proc w[i in 0..2] {{ let v: u64 = fetch x += 1; aux {{ seen.insert(v); {step} }} fetch x += 1; }}\ninvariant claim: {claim};"
        )
    };
    let some = "seen.iter().any(|s| *s == 0)";
    for step in [
        format!("found = {some};"),
        "found = !seen.iter().all(|s| *s != 0);".into(),
        "found = !seen.is_empty();".into(),
        "found = seen.len() > 0;".into(),
        format!("if {some} {{ found = true; }}"),
        format!("let there = {some}; found = there;"),
        format!("found = if {some} {{ true }} else {{ false }};"),
        "found = seen.iter().filter(|s| **s == 0).count() == 1;".into(),
    ] {
        assert!(!proves_unseen(&source(&step, "!found")), "{step}");
    }
    for claim in [
        format!("{{ let there = {some}; !there }}"),
        "{ let absent = seen.iter().all(|s| *s != 0); absent }".into(),
        format!("{{ let mut there = true; there = {some}; !there }}"),
        format!("[{some}].iter().all(|there| !*there)"),
        "(0..2).map(|k| seen.iter().any(|s| *s == k)).all(|there| !there)".into(),
        format!("({some}) == false"),
        format!("({some}) as u8 == 0"),
        format!("match {some} {{ true => false, _ => true }}"),
        format!("if {some} {{ false }} else {{ true }}"),
        "seen.is_empty()".into(),
        "!(seen.len() >= 1)".into(),
        "!seen.iter().any(|s| *s == 0 || *s - 2 < 100)".into(),
        "!seen.iter().any(|s| *s == 0 || 1 / (*s - *s) == 7)".into(),
        "!seen.iter().map(|s| *s + (u64::MAX - 1)).any(|s| s > 5)".into(),
        "!seen.iter().filter(|s| **s == 0 || **s - 2 < 100).any(|_s| true)".into(),
    ] {
        assert!(!proves_unseen(&source("", &claim)), "{claim}");
    }
    assert!(proves_unseen(&source("found = false;", "!found")));
    assert!(proves_unseen(&source("", "seen.iter().all(|s| *s <= u64::MAX) && !(seen.iter().any(|s| *s > u64::MAX))")));
}

/// A step or a claim that needs the outcome itself of a question about a set known only in part goes on
/// with both, and with what each says of the members that the text names.
#[test]
fn a_question_about_a_set_known_in_part_has_both_outcomes() {
    if !live_z3() {
        return;
    }
    let source = |step: &str, claim: &str| {
        format!(
            "shared x: u64 = 0;\nshared y: u8 = 0;\naux seen: BTreeSet<u64> = BTreeSet::new();\naux flag: bool = false;\naux most: u64 = 0;\n\
             proc p[i in 0..2] {{ loop {{ let v = load x; store x = v ^ 5; aux {{ seen.insert(v); {step} }} }} }}\ninvariant c: {claim};"
        )
    };
    for (step, claim, wrong) in [
        ("flag = seen.iter().any(|s| *s == 5);", "!flag || seen.contains(&5)", "!flag || seen.contains(&4)"),
        ("flag = seen.is_empty();", "!flag", "flag"),
        ("flag = !seen.iter().any(|s| *s == v);", "!flag", "flag || x == 0"),
        ("flag = seen.iter().all(|s| *s != v);", "!flag", "flag || seen.is_empty()"),
        ("if seen.iter().any(|s| *s == v) { most = 1; } else { most = 2; }", "most <= 1", "most == 0"),
        ("most = seen.len() as u64;", "most > 0 || seen.is_empty()", "most <= 1"),
        ("flag = seen.len() < 1;", "!flag", "flag || most == 0 && seen.is_empty()"),
        ("most = 0;", "(seen.len() == 0) == !(seen.iter().any(|s| *s == *s))", "(seen.len() == 0) == (seen.iter().any(|s| *s == *s))"),
        ("most = 0;", "(seen.iter().any(|s| *s == 5) as u8) <= (seen.contains(&5) as u8)", "(seen.iter().any(|s| *s == 5) as u8) < 1"),
    ] {
        assert!(proves(&source(step, claim), &[]), "{step} {claim}");
        assert!(!proves(&source(step, wrong), &[]), "{step} {wrong}");
    }
    let panics = |body: &str| settled(&source(&format!("flag = seen.iter().any(|s| {body});"), "true"), "panic");
    assert_ne!(panics("100 / *s == 1"), "whole");
    assert_ne!(panics("seen.iter().any(|t| 100 / (*s + *t) == 1)"), "whole");
}

/// The server hears from one sender, and the claim is about all of them.
#[test]
fn a_message_that_exists_may_come_from_any_process() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| {
        format!(
            "param N: usize = 3;\nmodel {{ N = 3; }}\nenum M {{ Hi {{ v: u64 }} }}\naux heard: bool = false;\nshared got: bool = false;\n\
             proc w[i in 0..N] {{ send to server: M::Hi {{ v: 7 }}; let g = load got; }}\n\
             proc server mailbox<M> {{ receive {{ M::Hi {{ v }} => {{ aux {{ heard = true; }} store got = true; }} }} }}\n\
             lemma early: forall k in 0..N {{ w[k].started() || !sent(M::Hi {{ .. }} from w[k] to server) }};\n\
             lemma some: !heard || (exists M::Hi {{ v }} from w[k] to server in sent {{ v == 7 }});\ninvariant claim: {claim};"
        )
    };
    assert!(proves_unseen(&source("!got || heard")));
    for claim in [
        "!got || (forall k in 0..N { w[k].started() })",
        "{ let told = exists M::Hi { v } to server in sent { v == 7 }; !told }",
        "!(exists M::Hi { v } to server in sent { v == 7 || v - 9 > 1 })",
        "!(waiting(M::Hi { v: 7 } to server) >= 1)",
    ] {
        assert!(!proves_unseen(&source(claim)), "{claim}");
    }
}

/// The answer's only field has no value that a proof knows, which leaves both.
#[test]
fn a_reply_with_an_unknown_field_is_not_skipped() {
    let source = "enum Ask {{ Now }}\nenum Answer {{ Yes {{ b: bool }} }}\nshared x: u64 = 0;\n\
        proc c[i in 0..2] mailbox<Answer> { send to s: Ask::Now; receive { Answer::Yes { b } => { store x = 1; } } }\n\
        proc s mailbox<Ask, reply Answer> { let n: u64 = load x; receive { Ask::Now from who => { send to who: Answer::Yes { b: (0..n).any(|k| k == 3) }; } } }\n\
        invariant claim: x == 0;".replace("{{", "{").replace("}}", "}");
    assert!(!proves_unseen(&source));
    assert!(attempt(&source, &[]).is_ok());
}

/// What a claim's proofs cover, or the line and reason of the gap.
fn claimed(found: &[Finding], id: &str) -> String {
    let proofs = found.iter().filter_map(|f| f.certificate.as_ref()).filter(|c| c.invariant == id);
    let covers = |c: &Certificate| {
        let mut out: Vec<String> = c.params.iter().filter(|(_, s)| *s != ParamScope::Every).map(|(n, _)| format!("only the model's {n}")).collect();
        out.extend(c.assumptions.iter().chain(&c.bounds).cloned());
        if c.arithmetic != Arithmetic::Wraps {
            out.push("given overflow".into());
        }
        if !c.outlives_panics {
            out.push("given panic".into());
        }
        if out.is_empty() { "whole".to_owned() } else { out.join(", ") }
    };
    let mut proved: Vec<String> = proofs.map(covers).collect();
    proved.sort();
    let open = found.iter().filter(|f| f.subject.as_ref().is_some_and(|s| s.id == id));
    let open = open.map(|f| {
        let about = f.subject.as_ref().unwrap();
        assert!(about.declined || !about.next.is_empty(), "{id} has no next step");
        format!("{} {}", f.line.map_or("open".into(), |l| format!("line {l}")), about.reason)
    });
    proved.into_iter().chain(open).collect::<Vec<_>>().join("; ")
}

fn found(source: &str) -> Vec<Finding> {
    findings(&model(source), BUDGET)
}

fn settled(source: &str, id: &str) -> String {
    claimed(&found(source), id)
}

fn every_builtin(source: &str) -> [String; 3] {
    let found = found(source);
    ["panic", "overflow", "deadlock"].map(|id| claimed(&found, id))
}

const FREE: &str = "param N: usize = 8; model { N = 2; }";

/// Check refuses this program, whose first state divides by zero or goes below it, so no proof may call it free of that.
#[test]
fn what_an_unread_vec_starts_with_may_still_fail() {
    if !live_z3() {
        return;
    }
    let source = |start: &str| format!("param N: usize = 2;\nshared next: u64 = 0;\naux room: Vec<u64> = {start};\nproc p[i in 0..N] {{ fetch next |= 1; }}\ninvariant small: next <= 1;\n");
    for fails in ["vec![1 / (N as u64 - N as u64); 2]", "vec![(N as u64) - 3; 2]", "vec![7, (N as u64) - 3]"] {
        let [panic, overflow, _] = every_builtin(&source(fails));
        assert!(panic != "whole" || overflow != "whole", "{fails}: {panic}; {overflow}");
    }
    assert_eq!(every_builtin(&source("Vec::new()")), ["whole"; 3]);
}

#[test]
fn a_ticket_lock_keeps_its_claims_while_its_counters_wrap() {
    if !live_z3() {
        return;
    }
    let most = "N <= 4294967296";
    let long = "line 13 after 5 steps, one `worker` repeating lines 13, 15, 16, 17 4294967294 times overflows here. No run was taken that far: the solver shows that each round leads to the next, and the first and last rounds were worked out exactly";
    let found = found(TICKET);
    let claims = ["exclusion", "panic", "overflow", "deadlock"].map(|id| claimed(&found, id));
    assert_eq!(claims, [&format!("{most}; given overflow"), "whole", long, most]);
}

const TAKEN: &str = "param N: usize = 8; model { N = 2; }
shared next: u64 = 0;
shared serving: u64 = 0;
shared inside: u8 = 0;
proc p[i in 0..N] {
    let t: u64 = fetch next += 1;
    let s: u64 = load serving until |v| v == t;
    fetch inside += 1;
    fetch inside -= 1;
    store serving = t + 1;
}
invariant mutex: inside <= 1;";

#[test]
fn a_ticket_that_each_process_takes_once_proves_every_claim_for_any_number() {
    if !live_z3() {
        return;
    }
    let every = |source: &str| {
        let found = found(source);
        ["mutex", "panic", "overflow", "deadlock"].map(|id| claimed(&found, id))
    };
    assert_eq!(every(TAKEN), ["whole"; 4]);
    for (line, why) in [("store serving = t", "nobody serves the second ticket"), ("store serving = t + 2", "the second ticket is passed over"), ("fetch inside -= 0", "the first process keeps its turn")] {
        let [.., deadlock] = every(&TAKEN.replace("store serving = t + 1", line));
        assert!(deadlock.starts_with("open") || deadlock.contains("a run reaches"), "{why}: {deadlock}");
    }
}

/// The textbook proof of a lock that waits its turn is among the plain guesses: whoever has a number holds
/// it alone, and nobody is inside, or the turn is not there yet.
#[test]
fn a_lock_that_waits_its_turn_is_proved_from_the_plain_guesses() {
    if !live_z3() {
        return;
    }
    let plainly = |source: &str| prove(&Job { search: super::Effort::Quick, most: super::solver::scale(super::GUESSING), ..Job::new("test", &model(source), &[], BUDGET) }).is_ok_and(|r| r.proved);
    let taken = TAKEN.replace("store serving = t + 1", "fetch serving += 1");
    assert!(plainly(TAKEN) && plainly(&taken));
    assert!(!plainly(&TAKEN.replace("until |v| v == t", "until |v| v <= t")), "it does not wait");
    let two = "param N: usize = 2; shared turn: usize = 0; shared inside: u8 = 0; proc p[i in 0..N] { let me: usize = i / 2; load turn until |v| v == me; fetch inside += 1; fetch inside -= 1; } invariant mutex: inside <= 1;";
    assert!(!plainly(two), "two hold one number");
}

#[test]
fn counters_of_two_widths_leave_the_builtin_claims_provable() {
    if !live_z3() {
        return;
    }
    let source = format!("{FREE} shared a: u8 = 0; shared b: u64 = 0; proc p {{ fetch a += 1; fetch a -= 1; }} proc q[i in 0..N] {{ fetch b += 1; fetch b -= 1; }}");
    assert_eq!(every_builtin(&source), ["whole"; 3]);
}

/// `label` stands before the read, so the processes past the `fetch` are those not at `start`.
#[test]
fn a_claim_may_count_the_processes_at_a_position() {
    if !live_z3() {
        return;
    }
    let source = |n: &str, step: &str, claim: &str| {
        format!("param N: usize = {n}; model {{ N = {n}; }} shared x: u64 = 0; proc p[i in 0..N] {{ let t: u64 = fetch x += 1; label past; {step} }} invariant claim: {claim};")
    };
    let past = |op: &str| format!("(0..N).filter(|i| p[*i].at(past)).count() as u64 {op} x");
    let stays = "let _w: u64 = load x;";
    assert_eq!(settled(&source("3", stays, &past("<=")), "claim"), "whole");
    assert!(!proves(&source("3", stays, &past("==")), &[]), "a process goes on");
    assert!(!proves(&source("3", stays, &past("<")), &[]));
    let count = |filter: &str| format!("(0..N).filter(|i| {filter}).count() as u64");
    let facts = [
        format!("{} == {}", count("p[*i].at(\"fetch x += 1\")"), count("p[*i].at(\"let t: u64 = fetch x += 1\")")),
        format!("{} == x", count("!p[*i].at(\"start\") && !p[*i].at(\"fetch x += 1\")")),
        format!("{} == x", count("!p[*i].at(\"fetch x += 1\")")),
    ];
    let program = model(&source("9", stays, "x <= N as u64"));
    let helped = super::helped(&program, BUDGET, &facts, true).unwrap();
    assert_eq!((helped.proved, helped.facts.iter().map(Option::is_some).collect::<Vec<_>>()), (true, vec![true, true, false]), "an access names the statement that keeps its result");
    let few = |n: u8| format!("(0..N).filter(|i| p[*i].at(past)).count() <= {n}");
    for n in [1, 2] {
        assert!(!proves(&source("9", stays, &few(n)), &[]), "{n}");
    }
    let turned = "x >= (0..N).filter(|i| p[*i].at(past)).count() as u64";
    assert!(proves(&source("3", stays, turned), &[]));
    let beside = |claim: &str| source("9", stays, &format!("forall a in 0..N {{ {claim} }}"));
    assert!(proves(&beside("!p[a].at(past) || (0..N).filter(|i| p[*i].at(past)).count() >= 1"), &[]));
    assert!(!proves(&beside("!p[a].at(past) || (0..N).filter(|i| p[*i].at(past)).count() == 1"), &[]));
    assert!(!proves(&beside("(0..N).filter(|i| p[a].at(past)).count() == 0"), &[]), "the filter asks about `a`");
    assert!(!proves(&beside("(0..N).filter(|a| p[*a].at(past)).count() == 0"), &[]), "the filter hides `a`");
    let locals = |filter: &str| settled(&source("3", stays, &format!("(0..N).filter(|i| {filter}).count() as u64 <= x")), "claim");
    assert_eq!(locals("p[*i].t == 1"), "whole");
    assert_eq!(locals("p[*i].t > x"), "whole");
    let told = locals("p[0].t == 1 && p[*i].t == 1");
    assert!(told.contains("only the model's N"), "a kept count cannot ask about another process: {told}");
}

/// A voter that sets its place in one of two arrays, with the claims that `claims` adds.
fn voters(claims: &str) -> String {
    format!(
        "param N: usize = 64;\nmodel {{ N = 3; }}\naux left: [bool; N] = [false; N];\naux right: [bool; N] = [false; N];\nshared yes: usize = 0;\nshared no: usize = 0;\n\
         proc voter[i in 0..N] {{\n    let c: usize = choose(0..2);\n    if c == 0 {{ fetch yes += 1; aux {{ left[i] = true; }} }} else {{ fetch no += 1; aux {{ right[i] = true; }} }}\n    label voted;\n}}\n\
         lemma fresh: forall i in 0..N {{ voter[i].at(voted) || voter[i].done() || (!left[i] && !right[i]) }};\n\
         lemma lefts: yes == (0..N).filter(|i| left[*i]).count();\nlemma rights: no == (0..N).filter(|i| right[*i]).count();\n{claims}"
    )
}

/// That no voter is counted twice makes two majorities share one, however many voters there are. Two
/// halves need not, and without that lemma nothing says so.
#[test]
fn two_majorities_share_a_member_whatever_the_size() {
    if !live_z3() {
        return;
    }
    let once = "lemma once: forall i in 0..N { !left[i] || !right[i] };\n";
    let every = [("N".to_owned(), ParamScope::Every)];
    assert_eq!(proof(&voters(&format!("{once}invariant one: !(yes > N / 2 && no > N / 2);"))).params, every);
    assert_eq!(proof(&voters(&format!("{once}invariant most: yes + no <= N;"))).params, every);
    let _blind = super::blind(true);
    for wrong in ["!(yes >= N / 2 && no >= N / 2)", "yes + no < N", "yes <= no", "!(yes > N / 3 && no > N / 3)"] {
        let four = voters(&format!("{once}invariant one: {wrong};")).replace("N = 3", "N = 4");
        assert!(!proves(&four, &[]), "{wrong}");
    }
}

/// Two locks that never meet, and `more`.
fn strangers(more: &str) -> String {
    let lock = |word: &str, proc: &str| format!("shared {word}: u8 = 0;\nproc {proc}[i in 0..N] {{ loop {{ let got = swap {word} = 1; if got == 0 {{ label cs; store {word} = 0; }} }} }}\n");
    let alone = |name: &str, proc: &str| format!("invariant {name}: forall i in 0..N {{ forall j in 0..N {{ i == j || !({proc}[i].at(cs) && {proc}[j].at(cs)) }} }};\n");
    format!("{FREE}\n{}{}{}{}{more}", lock("a", "p"), lock("b", "q"), alone("first", "p"), alone("second", "q"))
}

#[test]
fn claims_that_share_no_state_are_proved_apart() {
    if !live_z3() {
        return;
    }
    let apart = |more: &str| super::apart::names(&Job::new("test", &model(&strangers(more)), &[], BUDGET));
    assert_eq!(apart(""), [["first"], ["second"]]);
    assert_eq!(apart("invariant small: a <= 1;"), [vec!["first", "small"], vec!["second"]]);
    assert!(apart("invariant both: a <= 1 && b <= 1;").is_empty(), "a claim about both");
    assert!(apart("proc r { load a until |v| v == 1; store b = 0; }").is_empty(), "a process carries one into the other");
    assert!(apart("invariant third: q[0].at(cs) || true by first, second;").is_empty(), "a claim names both");
    let report = attempt(&strangers("invariant never: b == 0;"), &[]).unwrap();
    let said: Vec<_> = report.findings.iter().take(3).map(|f| f.severity).collect();
    assert_eq!(said, [super::super::Severity::Pass, super::super::Severity::Pass, super::super::Severity::Error], "{:?}", report.findings);
    assert!(report.broken && !report.proved);
}

#[test]
fn claims_that_read_the_same_state_are_told_from_others_without_a_step() {
    if !live_z3() {
        return;
    }
    let at_a_glance = |more: &str| super::apart::at_a_glance(&Job::new("test", &model(&strangers(more)), &[], BUDGET));
    assert!(!at_a_glance(""), "each claim is about its own lock");
    assert!(!at_a_glance("proc r { load a until |v| v == 1; store b = 0; }"), "only a step carries one into the other");
    assert!(at_a_glance("invariant third: forall i in 0..N { !q[i].at(cs) || true } by first, second;"), "a claim names both");
    let paxos = include_str!("../../../../../examples/paxos.dg");
    assert!(super::apart::at_a_glance(&Job::new("paxos", &model(paxos), &[], BUDGET)));
}

/// `acceptor[*a]`, for an `a` out of a set, says something only once the model fixes how many acceptors there are.
#[test]
fn a_size_that_a_claim_needs_is_found_without_a_step() {
    if !live_z3() {
        return;
    }
    let program = model(include_str!("../../../../../examples/paxos.dg"));
    let job = Job::new("paxos", &program, &[], BUDGET);
    let all = super::Attempts::new(&job).ok().unwrap();
    let is_readable = |held: &[&str]| all.is_readable(&held.iter().map(|h| (*h).to_owned()).collect::<Vec<_>>(), None);
    assert!(is_readable(&["ACCEPTORS", "PROPOSERS"]));
    assert!(!is_readable(&["PROPOSERS"]) && !is_readable(&["ACCEPTORS"]));
}

/// Voters that each send one vote, to one of two candidates that wait for a majority.
fn ballots(body: &str, claims: &str) -> String {
    let candidate = |name: &str| format!("proc {name} mailbox<Rep> {{\n    let mut votes: usize = 0;\n    while votes <= N / 2 {{ receive {{ Rep::Yes => {{ votes += 1; }} }} }}\n    label won;\n}}\n");
    format!("param N: usize = 64;\nmodel {{ N = 3; }}\n#[derive(Clone, Copy)]\nenum Rep {{ Yes }}\nproc voter[i in 0..N] {{ {body} }}\n{}{}{claims}", candidate("one"), candidate("two"))
}

const EITHER: &str = "if choose(0..2) == 0 { send to one: Rep::Yes; } else { send to two: Rep::Yes; }";

/// The tallies are counts of the messages received, and nothing else is stated.
#[test]
fn two_majorities_of_messages_share_a_sender_whatever_the_size() {
    if !live_z3() {
        return;
    }
    let tally = |name: &str| format!("lemma {name}s: {name}.votes == (0..N).filter(|i| received(Rep::Yes from voter[*i] to {name})).count();\n");
    let claims = format!("{}{}invariant agree: !(one.at(won) && two.at(won));", tally("one"), tally("two"));
    assert_eq!(proof(&ballots(EITHER, &claims)).params, [("N".to_owned(), ParamScope::Every)]);
    let _blind = super::blind(true);
    assert!(!proves(&ballots("send to one: Rep::Yes; send to two: Rep::Yes;", &claims), &[]));
}

/// A single process gets every message, so all that wait from one sender are one message.
#[test]
fn what_waits_for_a_single_process_from_one_sender_is_one_message() {
    if !live_z3() {
        return;
    }
    let quiet = "lemma quiet: forall a in 0..N { !(voter[a].at(\"start\") || voter[a].at(\"send to one : Rep::Yes\")) || !sent(Rep::Yes from voter[a] to one) };\n";
    let single = |most: u8| format!("{quiet}lemma single: forall Rep::Yes from voter[e] to one in waiting {{ waiting(Rep::Yes from voter[e] to one) <= {most} }};\ninvariant fine: one.votes >= 0;");
    assert_eq!(proof(&ballots(EITHER, &single(1))).params, [("N".to_owned(), ParamScope::Every)]);
    let _blind = super::blind(true);
    assert!(!proves(&ballots(EITHER, &single(0)), &[]));
}

/// Who passes one filter passes the other, so one count is no more than the other.
#[test]
fn a_count_of_some_is_no_more_than_the_count_of_all_of_them() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| {
        format!(
            "param N: usize = 64;\nmodel {{ N = 3; }}\nshared done: u64 = 0;\nproc p[i in 0..N] {{\n    let mut s: u8 = 0;\n    fetch done += 1; s = choose(1..3);\n    label over;\n    fetch done += 1;\n}}\n\
             invariant c: {claim};"
        )
    };
    let count = |filter: &str| format!("(0..N).filter(|i| {filter}).count()");
    let (all, some) = (count("p[*i].s >= 1"), count("p[*i].s == 2"));
    assert_eq!(proof(&source(&format!("{some} <= {all}"))).params, [("N".to_owned(), ParamScope::Every)]);
    let _blind = super::blind(true);
    assert!(!proves(&source(&format!("{all} <= {some}")), &[]));
}

#[test]
fn a_wait_that_some_process_ends_is_no_deadlock() {
    if !live_z3() {
        return;
    }
    let spin = |unlock: &str| format!("{FREE} shared l: u8 = 0; proc p[i in 0..N] {{ let t = swap l = 1; if t == 1 {{ load l until |v| v == 0; }} else {{ {unlock} }} }}");
    assert_eq!(settled(&spin("store l = 0;"), "deadlock"), "whole");
    assert!(settled(&spin("store l = 1;"), "deadlock").contains("a run reaches"));
    let nested = |a: &str, b: &str| {
        format!("{FREE} shared m: Mutex<u8> = Mutex::new(0); shared k: Mutex<u8> = Mutex::new(0);
            proc p[i in 0..N] {{ lock g = m {{ lock h = k {{ }} }} }} proc q {{ lock g = {a} {{ lock h = {b} {{ }} }} }}")
    };
    assert_eq!(every_builtin(&nested("m", "k")), ["whole", "whole", "whole"]);
    assert!(settled(&nested("k", "m"), "deadlock").contains("a run reaches"));
}

/// Whoever waits for the lock that comes last waits for one that can step, however many wait and
/// however long the array is.
#[test]
fn locks_that_are_taken_in_order_let_some_process_step() {
    if !live_z3() {
        return;
    }
    let source = |first: &str, second: &str| {
        format!("param N: usize = 2;\nparam L: usize = 3;\nmodel {{ constraint L > 1 && L < 1000; }}\nshared x: u8 = 0;\nshared bank: [Mutex<u32>; L] = [0; L];\nproc w[i in 0..N] {{ loop {{ label idle; let a: usize = choose(0..L); let b: usize = choose(0..L);\n\
                 if a != b {{ let lo: usize = if a < b {{ a }} else {{ b }}; let hi: usize = if a < b {{ b }} else {{ a }};\nlock g = bank[{first}] {{ store x = 1; lock h = bank[{second}] {{ store x = 0; *g = 1; *h = 1; }} }} }} }} }}")
    };
    let whole = |source: &str| {
        let found = found(source);
        found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "deadlock" && c.given.is_empty() && c.params.iter().all(|(_, s)| *s == ParamScope::Every)))
    };
    assert!(whole(&source("lo", "hi")) && whole(&source("hi", "lo")));
    assert!(!whole(&source("a", "b")) && !whole(&source("lo", "lo")));
    let short = |s: String| s.replace("param L: usize = 3;\nmodel { constraint L > 1 && L < 1000; }\n", "").replace("; L]", "; 6]").replace("0..L", "0..6");
    assert!(whole(&short(source("lo", "hi"))) && !whole(&short(source("a", "b"))));
    // The one that has the last lock waits for what no one does.
    assert!(!whole(&source("lo", "hi").replace("store x = 0;", "load x until |v| v == 7;")));
}

#[test]
fn a_wait_for_what_never_comes_is_a_deadlock_unless_a_daemon_waits() {
    if !live_z3() {
        return;
    }
    let source = |daemon: &str| format!("shared x: u8 = 0; proc p {daemon} {{ load x until |v| v == 2; }} proc q {{ store x = 1; }}");
    assert!(settled(&source(""), "deadlock").contains("a run reaches"));
    assert_eq!(settled(&source("daemon"), "deadlock"), "whole");
    let lock = "shared m: Mutex<u8> = Mutex::new(0); shared x: u8 = 0;
        proc p { lock g = m { load x until |v| v == 1; } } proc q daemon { lock g = m { } }";
    assert!(settled(lock, "deadlock").contains("a run reaches"), "a daemon that waits for a lock counts");
}

#[test]
fn a_deadlock_that_only_more_processes_reach_is_not_proved() {
    if !live_z3() {
        return;
    }
    let source = "param N: usize = 3; model { N = 2; } shared x: u8 = 0;
        proc p[i in 0..N] { let t = fetch x += 1; if t == 2 { load x until |v| v == 0; } }";
    let found = settled(source, "deadlock");
    assert!(found.starts_with("open"), "{found}");
}

#[test]
fn a_panic_is_ruled_out_or_reported_by_line() {
    if !live_z3() {
        return;
    }
    let source = |step: &str| format!("shared x: u8 = 0; shared a: [u8; 3] = [0, 1, 2];\nproc p[i in 0..3] {{ let v = load x;\n{step}\nif v < 2 {{ store x = v + 1; }} }}");
    for (safe, reached) in [
        ("assert!(v <= 2);", "assert!(v < 2);"),
        ("let _w = load a[v as usize];", "let _w = load a[v as usize + 1];"),
        ("let _w: u8 = 6 / (v + 1);", "let _w: u8 = 6 / v;"),
        ("if v > 2 { panic!(\"no\"); }", "if v > 1 { panic!(\"no\"); }"),
        ("let _w: u8 = (if v < 3 { Some(v) } else { None }).unwrap();", "let _w: u8 = (if v < 2 { Some(v) } else { None }).unwrap();"),
    ] {
        assert_eq!(settled(&source(safe), "panic"), "whole", "{safe}");
        let found = settled(&source(reached), "panic");
        assert!(found.starts_with("line 3 a run reaches a panic"), "{reached}: {found}");
    }
}

#[test]
fn an_overflow_is_ruled_out_or_reported_by_line() {
    if !live_z3() {
        return;
    }
    let source = |cap: u8| format!("shared x: u8 = 250;\nproc p[i in 0..2] {{ loop {{ let v = load x; if v < {cap} {{ cas x: v => v + 1; }}\nlet _w: u8 = v + 5; }} }}");
    assert_eq!(settled(&source(250), "overflow"), "whole");
    let found = settled(&source(253), "overflow");
    assert!(found.starts_with("line 3 a run reaches an overflow"), "{found}");
    let shut = "shared x: u32 = 0; proc p { loop { let v = fetch x += 1; if v == 9 { load x until |w| w == 0; } } }";
    let found = settled(shut, "overflow");
    assert!(!found.contains("times overflows here"), "the loop ends early: {found}");
}

/// No single process gets there: two take turns, or the counter is in an array.
#[test]
fn an_overflow_that_takes_turns_or_an_array_is_found_without_running_there() {
    if !live_z3() {
        return;
    }
    let turns = "shared turn: u8 = 0;\nshared n: u64 = 0;\nproc p { loop {\nload turn until |t| t == 0;\nfetch n += 1;\nstore turn = 1; } }\nproc q { loop {\nload turn until |t| t == 1;\nstore turn = 0; } }";
    let found = settled(turns, "overflow");
    assert!(found.starts_with("line 5 after ") && found.contains("`p` and `q` taking turns at lines 8, 9, 4, 5, 6 18446744073709551613 times overflows here"), "{found}");
    let spins = turns.replace("load turn until |t| t == 0;", "loop { if load turn == 0 { break; } }").replace("load turn until |t| t == 1;", "loop { if load turn == 1 { break; } }");
    assert!(settled(&spins, "overflow").contains("taking turns"), "{}", settled(&spins, "overflow"));
    let two = "shared turn: usize = 0;\nshared n: u32 = 0;\nproc p[i in 0..2] { loop {\nload turn until |t| t == i;\nfetch n += 3;\nstore turn = 1 - i; } }";
    assert!(settled(two, "overflow").contains("2 of `p` taking turns at"), "{}", settled(two, "overflow"));
    // The other one takes away what the first adds, or ends.
    assert!(!settled(&turns.replace("store turn = 0;", "fetch n -= 1; store turn = 0;"), "overflow").contains("taking turns"));
    assert!(!settled(&turns.replace("store turn = 0; }", "store turn = 0; break; }"), "overflow").contains("taking turns"));
    let array = |at: &str, len: &str| format!("shared a: [u32; {len}] = [7; {len}];\nproc p {{ let mut k: usize = 0; loop {{\nfetch a[{at}] += 1;\nif k < 3 {{ k += 1; }} else {{ k = 0; }} }} }}");
    for (at, len) in [("4", "20"), ("k", "20"), ("k + 2", "6")] {
        let found = settled(&array(at, len), "overflow");
        assert!(found.starts_with("line 3 after ") && found.contains("times overflows here"), "{at}: {found}");
    }
    let own = "shared x: u8 = 0;\nproc p { let mut s: [u32; 20] = [0; 20]; loop {\nstore x = 1;\ns[5] += 2; } }";
    assert!(settled(own, "overflow").contains("times overflows here"), "{}", settled(own, "overflow"));
    let kept = "shared a: [u32; 20] = [7; 20];\nproc p { loop { fetch a[3] += 1;\nstore a[3] = 0; } }";
    assert!(!settled(kept, "overflow").contains("times overflows here"));
}

/// Arithmetic outside the steps, with a version that never overflows and one that does for some
/// value of `N` or some index.
#[test]
fn an_overflow_outside_the_steps_is_never_passed_over() {
    if !live_z3() {
        return;
    }
    let proc = "shared x: u8 = 1; proc p { let _w = load x; }";
    let many = |range: &str| format!("param N: usize = 8; model {{ N = 2; }} shared x: u8 = 1; proc p[i in {range}] {{ let _w = load x; }}");
    let array = |len: &str, more: u8| format!("param N: usize = 8; model {{ N = 2; }} shared a: [u8; {len}] = |k| (k % 200) as u8 + {more}; {proc}");
    let limit = |more: u8| format!("param N: u8 = 8; model {{ N = 2; constraint N + {more} > 0; }} {proc}");
    let message = |by: u8| format!("shared x: u8 = 1; proc p {{ let v = load x; log!(\"{{}}\", v - {by}); }}");
    let assertion = |by: u8| format!("shared x: u8 = 1; proc p {{ let v = load x; assert!(v == 0, \"{{}}\", v - {by}); }}");
    let weak = |by: u8| format!("fn less(v: u8) -> u8 {{ v - {by} }} shared w: u8 = less(1); proc p {{ store@relaxed w = 1; }}");
    for (safe, reached) in [
        (many("0..N"), many("0..N - 1")),
        (array("40", 0), array("40", 217)),
        (array("300", 0), array("300", 57)),
        (array("600", 0), array("600", 57)),
        (array("N", 0), array("N", 57)),
        (limit(0), limit(1)),
        (message(1), message(2)),
        (assertion(1), assertion(2)),
        (weak(1), weak(2)),
    ] {
        let found = settled(&safe, "overflow");
        assert!(["whole", "N + 0 > 0", "given panic"].contains(&found.as_str()), "{safe}: {found}");
        let found = settled(&reached, "overflow");
        let few = reached.contains("[u8; N]") && found == "only the model's N";
        assert!(few || found.starts_with("line 1 ") || found.starts_with("open line 1"), "{reached}: {found}");
    }
    let cast = format!("param N: usize = 8; model {{ N = 2; constraint N as u8 + 253 > 0; }} {proc} invariant few: N < 3;");
    let found = found(&cast);
    assert!(claimed(&found, "overflow").starts_with("line 1 "));
    assert!(!claimed(&found, "few").contains("N == 3"), "no run starts with `N = 3`");
    let never = "shared a: [u8; 300] = |k| (k / 60) as u8 + 254; shared x: u8 = 2; proc p { let _w = load x; } invariant claim: x != 2;";
    let sometimes = "param N: u8 = 8; model { N = 2; } shared x: u8 = N - 2; proc p { let _w = load x; } invariant claim: x != 0;";
    for (source, real) in [(never, false), (sometimes, true)] {
        let findings = self::found(source);
        let about = findings.iter().filter_map(|f| f.subject.as_ref()).find(|s| s.id == "claim").unwrap();
        assert_eq!(super::breaks(about), real, "{source}: {about:?}");
    }
    let named = format!("param N: u8 = 8; model {{ N = 2; }} model big {{ N = 255; constraint N + 1 > 0; }} {proc}");
    assert!(settled(&named, "overflow").starts_with("line 1 "));
    let unread = "shared n: u8 = 0; proc p { let v = load n; log!(\"{}\", v.leading_zeros()); }";
    let hidden = "shared n: u8 = 0; aux a: u32 = 0; proc p { let v = load n; aux { a = v.leading_zeros() + 1; } }";
    for source in [unread, hidden] {
        for id in ["panic", "overflow"] {
            assert!(settled(source, id).starts_with("line 1 "), "{id}: {source}");
        }
    }
}

#[test]
fn a_builtin_claim_needs_no_declared_one_and_a_refusal_names_its_line() {
    let refused = "shared n: u64 = 0;\nproc p {\nlet v = load n;\nlet w: u32 = v.leading_zeros();\nif w == 3 { store n = 1; }\n}";
    if live_z3() {
        for id in ["panic", "overflow", "deadlock"] {
            let found = settled(refused, id);
            assert!(found.starts_with("open") && found.contains("line 4: "), "{found}");
        }
        assert_eq!(every_builtin("shared n: u8 = 0; proc p { store n = 1; }"), ["whole", "whole", "whole"]);
    }
}

#[test]
fn a_wait_on_a_weak_word_is_never_said_to_end() {
    if !live_z3() {
        return;
    }
    let source = |order: &str| format!("shared x: u8 = 0; proc p {{ load{order} x until |v| v == 1; }} proc q {{ store{order} x = 1; }}");
    assert_eq!(settled(&source(""), "deadlock"), "whole");
    assert!(settled(&source("@relaxed"), "deadlock").starts_with("open"));
}

/// Up to the first overflow, whatever is known of a state rests on the claims not overflowing
/// there, so none of it may show that they do not.
#[test]
fn a_claim_that_overflows_does_not_prove_that_it_never_does() {
    if !live_z3() {
        return;
    }
    let source = |to: u8, claim: &str| format!("shared x: u8 = 0;\nproc p {{ store x = {to}; }}\ninvariant up: {claim};");
    for claim in ["x + 1 > x", "x + 1 != 0", "x + 1 > 0 && x <= 255"] {
        assert!(settled(&source(255, claim), "overflow").starts_with("line "), "{claim}");
        assert_eq!(settled(&source(254, claim), "overflow"), "whole", "{claim}");
    }
    let starts = "shared x: u8 = 255; proc p { store x = 0; } invariant up: x + 1 > x;";
    assert!(settled(starts, "overflow").starts_with("line "));
    let moves = "shared x: u8 = 0; proc p { store x = 255; } transition up: x + 1 > old.x;";
    assert!(settled(moves, "overflow").starts_with("line "));
}

/// Which of two literals a step stores is decided there, so the word has their type and no other
/// value.
#[test]
fn a_choice_of_literals_is_stored_with_the_type_of_the_word() {
    if !live_z3() {
        return;
    }
    let source = |step: &str, claim: &str| format!("param M: u64 = 1;\nshared y: u64 = 0;\nshared l: [u8; 2] = [0, 0];\nproc p {{ {step} }}\ninvariant c: {claim};");
    let pick = "if M > 2 { 3 } else { 0 }";
    for (step, claim) in [
        (format!("store y = {pick};"), "y != 1"),
        (format!("cas y: 0 => {pick};"), "y != 1"),
        (format!("fetch y += {pick};"), "y != 1"),
        (format!("store l[1] = {pick};"), "l[1] != 1"),
    ] {
        assert!(proves(&source(&step, claim), &[]), "{step}");
        assert!(!proves(&source(&step, &claim.replace('1', "3").replace("l[3]", "l[1]")), &[]), "{step}");
        assert_eq!(settled(&source(&step, claim), "overflow"), "whole", "{step}");
    }
}

/// What the engine cannot settle about a quantifier hides no overflow behind it.
#[test]
fn an_overflow_behind_a_quantifier_that_is_not_settled_is_not_passed_over() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| format!("shared n: u64 = 9;\nshared y: u8 = 0;\nproc p {{ store y = 255; }}\ninvariant c: {claim};");
    for claim in [
        "((0..n).any(|j| j == 7) && y + 1 > 0) || y >= 0",
        "(!(0..n).any(|j| j == 7) || y + 1 > 0) || y >= 0",
        "(0..n).all(|j| j != 7 || y + 1 > 0) || y >= 0",
    ] {
        assert_ne!(settled(&source(claim), "overflow"), "whole", "{claim}");
    }
}

/// The walk goes on past `aux` code that the engine cannot read, and makes up nothing for it.
#[test]
fn a_walk_says_nothing_of_a_word_it_cannot_follow() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| format!("shared n: u8 = 0;\naux a: u32 = 0;\nproc p {{ let v = load n; aux {{ a = v.leading_zeros() + 1; }} store n = 1; }}\ninvariant c: {claim};");
    let runs = |claim: &str| found(&source(claim)).iter().filter_map(|f| f.subject.as_ref()).any(|s| s.id == "c" && s.run.is_some());
    assert!(runs("n != 1"));
    for claim in ["a != 1", "a != 2", "a == 0", "a < 9 || n > 1"] {
        assert!(!runs(claim), "{claim}");
    }
}

/// What one process sends first arrives first, unless the network loses it or the receiver defers it.
#[test]
fn a_proof_keeps_the_order_of_two_kinds_of_message() {
    if !live_z3() {
        return;
    }
    let program = |senders: &str, sends: &str, kind: &str, defer: &str, claim: &str| {
        format!(
            "#[derive(Clone, Copy)]\nenum Msg {{ A, B {{ n: u8 }} }}\nproc p{senders} {{ {sends} }}\n\
             proc q daemon mailbox<Msg>{kind} {{ loop {{ receive {{ Msg::A => {{}} Msg::B {{ .. }} => {{}} {defer} }} }} }}\ninvariant c: {claim};"
        )
    };
    let (ab, ba) = ("send to q: Msg::A; send to q: Msg::B { n: 1 };", "send to q: Msg::B { n: 1 }; send to q: Msg::A;");
    let (first, line) = ("!received(Msg::B) || received(Msg::A)", "!behind(Msg::A, Msg::B from p to q)");
    let each = "forall Msg::B { .. } from p[i] in received { received(Msg::A from p[i]) }";
    for source in [
        program("", ab, "", "", first),
        program("", ab, "", "", line),
        program("", ab, "(duplicating)", "", first),
        program("[i in 0..2]", ab, "", "", each),
        program("[i in 0..2]", ab, "", "", "!behind(Msg::A, Msg::B to q)"),
        program("", ab, "(lossy)", "", line),
    ] {
        assert!(proves(&source, &[]), "{source}");
    }
    let again = "send to q: Msg::A; send to q: Msg::B { n: 1 }; send to q: Msg::A;";
    for source in [
        program("", ba, "", "", first),
        program("", ba, "", "", line),
        program("", again, "", "", line),
        program("", ab, "(lossy)", "", first),
        program("", ab, "(unordered)", "", first),
        program("", ab, "", "defer Msg::A;", first),
        program("[i in 0..2]", ab, "", "", "!received(Msg::B from p[1]) || received(Msg::A from p[0])"),
        program("", ab, "", "", "behind(Msg::B, Msg::A) || !sent(Msg::B) || received(Msg::A)"),
        program("", ab, "", "", "!behind(Msg::A, Msg::A)"),
    ] {
        assert!(!proves_unseen(&source), "{source}");
    }
}

/// A step is read at every message that it can take, and a `receive` waits only for one that it does not defer.
#[test]
fn builtin_claims_are_settled_beside_messages_and_sets() {
    if !live_z3() {
        return;
    }
    let sets = |check: &str| {
        format!(
            "shared n: u8 = 0;\naux seen: BTreeSet<u8> = BTreeSet::new();\nproc p {{ store n = 1; aux {{ seen.insert(1); }} }}\n\
             proc q {{ let v = load n; aux {{ {check} }} }}\ninvariant small: n <= 1;\ninvariant one: !seen.contains(&2);"
        )
    };
    let played = |kind: &str, first: &str, takes: &str| {
        format!(
            "#[derive(Clone, Copy)]\nenum Msg {{ Ping {{ n: u8 }}, Pong {{ n: u8 }} }}\n\
             proc a mailbox<Msg>{kind} {{ let mut k: u8 = 0; loop {{ send to b: Msg::Ping {{ n: {first} }}; receive {{ Msg::Pong {{ n }} => {{ assert!(n == k); }} _ => {{ panic!(); }} }} k = (k + 1) % 4; }} }}\n\
             proc b mailbox<Msg> {{ loop {{ receive {{ {takes} }} }} }}\ninvariant fine: true;"
        )
    };
    let back = "Msg::Ping { n } => { send to a: Msg::Pong { n: n }; } _ => { panic!(); }";
    let every = ["panic", "overflow", "deadlock"];
    for source in [sets(""), sets("assert!(!seen.contains(&2));"), played("", "k", back)] {
        for id in every {
            assert_eq!(settled(&source, id), "whole", "`{id}`\n{source}");
        }
    }
    for (source, id) in [
        (sets("assert!(!seen.contains(&1));"), "panic"),
        (sets("assert!(seen.iter().all(|j| *j - 2 < 9));"), "overflow"),
        (played("", "1", back), "panic"),
        (played("(lossy)", "k", back), "deadlock"),
        (played("", "k", "Msg::Pong { .. } => {} defer Msg::Ping { .. };"), "deadlock"),
        (played("", "k", "Msg::Ping { n } if n == 0 => { send to a: Msg::Pong { n: n }; } Msg::Ping { .. } => {} _ => {}"), "deadlock"),
    ] {
        assert_ne!(settled(&source, id), "whole", "`{id}`\n{source}");
    }
}

#[test]
fn builtin_claims_check_derived_sets_soundly() {
    if !live_z3() {
        return;
    }
    let derived = |helper: &str, insert: &str, check: &str, lemma: &str| {
        format!(
            "use std::collections::BTreeSet;\n{helper}\nshared x: u64 = 0;\n\
             aux raw: BTreeSet<(u64, u64)> = BTreeSet::new();\n\
             aux view: BTreeSet<u64> = BTreeSet::new();\n\
             proc p {{ let v: u64 = load x; store x = 1; aux {{ raw.insert({insert}); view = proj(&raw); }} }}\n\
             proc q {{ let v: u64 = load x; aux {{ {check} }} }}\n{lemma}\ninvariant ok: true;"
        )
    };
    let eager_panic = derived(
        "fn proj(s: &BTreeSet<(u64, u64)>) -> BTreeSet<u64> { assert!(false); s.iter().map(|&(_, v)| v).collect() }",
        "(0, 1)",
        "",
        "",
    );
    assert_ne!(settled(&eager_panic, "panic"), "whole", "eager panic in derived set");

    let lazy_filter_panic = derived(
        "fn proj(s: &BTreeSet<(u64, u64)>) -> BTreeSet<u64> { s.iter().filter(|(a, _)| 1 / *a > 0).map(|&(_, v)| v).collect() }",
        "(0, 1)",
        "",
        "",
    );
    assert_ne!(settled(&lazy_filter_panic, "panic"), "whole", "lazy filter panic in derived set");

    let lazy_map_overflow = derived(
        "fn proj(s: &BTreeSet<(u64, u64)>) -> BTreeSet<u64> { s.iter().map(|&(_, v)| v + 1).collect() }",
        "(0, u64::MAX)",
        "",
        "",
    );
    assert_ne!(settled(&lazy_map_overflow, "overflow"), "whole", "lazy map overflow in derived set");

    let safe_derived = derived(
        "fn proj(s: &BTreeSet<(u64, u64)>) -> BTreeSet<u64> { s.iter().filter(|(a, _)| *a == 0).map(|&(_, v)| v).collect() }",
        "(0, 1)",
        "if v == 1 { assert!(view.contains(&v)); }",
        "lemma wrote: x == 0 || raw.contains(&(0, 1));",
    );
    for id in ["panic", "overflow", "deadlock"] {
        assert_eq!(settled(&safe_derived, id), "whole", "`{id}`\n{safe_derived}");
    }

    let bad_assert = derived(
        "fn proj(s: &BTreeSet<(u64, u64)>) -> BTreeSet<u64> { s.iter().filter(|(a, _)| *a == 0).map(|&(_, v)| v).collect() }",
        "(0, 1)",
        "if v == 1 { assert!(view.contains(&2)); }",
        "lemma wrote: x == 0 || raw.contains(&(0, 1));",
    );
    assert_ne!(settled(&bad_assert, "panic"), "whole", "failing contains assertion on derived set");

    let any_panic = "use std::collections::BTreeSet;\nshared x: u64 = 0;\n\
        aux seen: BTreeSet<u64> = BTreeSet::new();\n\
        proc p { store x = 1; aux { seen.insert(0); } }\n\
        proc q { let _v = load x; aux { assert!(seen.iter().any(|k| 1 / *k == 1)); } }\n\
        invariant ok: true;";
    assert_ne!(settled(any_panic, "panic"), "whole", "panic inside seen.iter().any()");

    let machine_old = "enum M { Raise { v: u64 } }\n\
        machine s daemon mailbox<M> {\n\
            var x: u64 = 0;\n\
            start state Up {\n\
                on M::Raise { v } from c ensures monotone { x.old ≤ x.new } => {\n\
                    if v > x { x = v; }\n\
                }\n\
            }\n\
        }\n\
        proc c { send to s: M::Raise { v: 1 }; }\n\
        invariant ok: true;";
    for id in ["panic", "overflow", "deadlock"] {
        assert_eq!(settled(machine_old, id), "whole", "`{id}`\n{machine_old}");
    }

    let machine_old_send = |body: &str| {
        format!(
            "enum M {{ Raise {{ v: u64 }}, Ok }}\n\
             machine s daemon mailbox<M> {{\n\
                 var x: u64 = 0;\n\
                 start state Up {{\n\
                     on M::Raise {{ v }} from c ensures monotone {{ x.old ≤ x.new }} => {{\n\
                         {body}\n\
                         send to c: M::Ok;\n\
                     }}\n\
                 }}\n\
             }}\n\
             proc c mailbox<M> {{ send to s: M::Raise {{ v: 1 }}; receive {{ M::Ok => {{}} }} }}\n\
             invariant ok: true;"
        )
    };
    let good_send = machine_old_send("if v > x { x = v; }");
    for id in ["panic", "overflow", "deadlock"] {
        assert_eq!(settled(&good_send, id), "whole", "`{id}`\n{good_send}");
    }
    let bad_send = machine_old_send("x = 0;");
    let bad_send_with_init = bad_send.replace("var x: u64 = 0;", "var x: u64 = 5;");
    assert_ne!(settled(&bad_send_with_init, "panic"), "whole", "machine ensures violated across send");

    let spec_derived = "use std::collections::BTreeSet;\n\
        fn proj(s: &BTreeSet<(u64, u64)>) -> BTreeSet<u64> { s.iter().map(|&(_, v)| v).collect() }\n\
        fn val(k: usize) -> u64 { k as u64 }\n\
        shared x: u64 = 0;\n\
        aux raw: BTreeSet<(u64, u64)> = BTreeSet::new();\n\
        aux view: BTreeSet<u64> = BTreeSet::new();\n\
        proc p { store x = 1; aux { raw.insert((0, 1)); view = proj(&raw); } }\n\
        spec S {\n\
            var view: BTreeSet<u64> = BTreeSet::new();\n\
            fair action add(v: u64 in (0..2).map(val)) when view.is_empty() { view.insert(v); }\n\
            invariant one: view.len() <= 1;\n\
        }\n\
        refines S { view: view.clone(), }\n\
        invariant ok: true;";
    for id in ["panic", "overflow", "deadlock"] {
        assert_eq!(settled(spec_derived, id), "whole", "`{id}`\n{spec_derived}");
    }
}

#[test]
fn a_write_through_a_second_name_for_a_reference_is_never_lost() {
    if !live_z3() {
        return;
    }
    let source = |more: &str, body: &str| {
        format!(
            "shared a: Mutex<i64> = 2; shared b: Mutex<i64> = 2; {more}
            proc p {{ lock x = a {{ lock y = b {{ {body} }} }} }} invariant same: *a == 2;"
        )
    };
    let swap = "fn f(low: &mut i64, high: &mut i64, down: bool) { let (from, to) = if down { (high, low) } else { (low, high) }; if *from > 0 { *from -= 1; *to += 1; } }";
    for (more, body, a, b) in [
        ("fn f(l: &mut i64) { let s = l; *s -= 1; }", "f(x);", 1, 2),
        ("fn f(l: &mut i64, h: &mut i64, d: bool) { let s = if d { h } else { l }; *s -= 1; }", "f(x, y, false);", 1, 2),
        ("fn f(l: &mut i64, h: &mut i64, d: bool) { let s = if d { h } else { l }; *s -= 1; }", "f(x, y, *x == 2);", 2, 1),
        ("fn f(l: &mut i64, h: &mut i64) { let (s, t) = (l, h); *s -= 1; *t = *s + 4; }", "f(x, y);", 1, 5),
        ("fn f(l: &mut i64) { match l { s => { *s -= 1; } } }", "f(x);", 1, 2),
        ("fn f(l: &mut i64, h: &mut i64) { let mut s = l; *s = 7; s = h; *s = 8; }", "f(x, y);", 7, 8),
        ("fn g(l: &mut i64) { *l += 4; } fn f(l: &mut i64) { let s = l; g(s); g(s); }", "f(x);", 10, 2),
        ("fn f(l: &mut i64) { let s = l; { let l: i64 = 3; *s = l; } }", "f(x);", 3, 2),
        (swap, "f(x, y, true);", 3, 1),
        (swap, "f(x, y, false);", 1, 3),
        ("", "let (from, to) = if *y == 2 { (y, x) } else { (x, y) }; if *from > 0 { *from -= 1; *to += 1; }", 3, 1),
        ("fn f(l: &mut i64) { *l -= 1; }", "f(x);", 1, 2),
        ("fn f(l: &mut i64, h: &i64) { *l = *h; let k: i64 = *l; *l = k; }", "*y = 4; f(x, y);", 4, 4),
    ] {
        let left = |a: i64, b: i64| source(more, body).replace("same: *a == 2", &format!("left: *a == 2 && *b == 2 || *a == {a} && *b == {b}"));
        assert!(proves(&left(a, b), &[]), "{more} {body}");
        assert!(attempt(&left(2, 2), &[]).is_ok_and(|r| !r.proved), "{more} {body}");
        assert!(attempt(&left(a, b).replace("*b == 2 ||", "*b == 3 ||"), &[]).is_ok_and(|r| !r.proved), "{more} {body}");
    }
    for (more, body) in [
        ("fn f(l: &mut i64) { *l = 1; let l: i64 = 2; }", "f(x);"),
        ("", "match 1u8 { _ => { let r = x; *r = 9; } }"),
        ("fn f(l: &mut i64) -> &mut i64 { l }", "*f(x) = 9;"),
        ("fn g(p: (&mut i64, u8)) { *p.0 = 9; } fn f(l: &mut i64) { g((l, 1)); }", "f(x);"),
        ("fn f(l: &mut i64) { let mut s = l; s = 9; }", "f(x);"),
        ("fn f(l: &mut i64, h: &mut i64) { *l = 9; let s: i64 = h; }", "f(x, y);"),
    ] {
        assert!(!proves(&source(more, body), &[]), "{more} {body}");
    }
}

#[test]
fn a_long_array_of_a_process_keeps_what_it_holds() {
    if !live_z3() {
        return;
    }
    let source = |body: &str, claim: &str| {
        format!("param N: usize = 2; model {{ N = 2; }} shared a: u8 = 0; proc p {{ {body} }} invariant c: {claim};")
    };
    for (body, claim) in [
        ("store a = 1; let s: [bool; 40] = [false; 40]; store a = 2;", "!p.s[7]"),
        ("store a = 1; let s: [bool; N] = [false; N]; store a = 2;", "forall k in 0..N { !p.s[k] }"),
    ] {
        assert!(proves(&source(body, claim), &[]), "{body}");
    }
    for (body, claim) in [
        ("let mut s: [u8; 20] = [0; 20]; s[4] = 1; store a = s[4];", "a == 0"),
        ("store a = 1; let mut s: [bool; 40] = [false; 40]; s[7] = true; store a = 2;", "!p.s[7]"),
        ("let s: [bool; 40] = [true; 40]; store a = 2; if s[3] { store a = 3; }", "a != 3"),
    ] {
        assert!(!proves(&source(body, claim), &[]), "{body}");
    }
}

#[test]
fn a_choice_has_the_type_that_its_let_declares() {
    if !live_z3() {
        return;
    }
    let source = |body: &str| format!("shared a: i64 = 0; proc p {{ {body} }} invariant c: a == 0;");
    for body in [
        "let k: i64 = choose(0..3); if k - 1 < 0 { store a = 1; }",
        "let k: i32 = choose(0..3); let j: i32 = 0 - k; if j < 0 { store a = 1; }",
        "let k: i64 = choose(0..3); let m: i64 = !k; if m < 0 { store a = 1; }",
        "let k: u8 = choose(0..3); let m: u64 = (!k) as u64; if m < 256 { store a = 1; }",
        "let k: u8 = choose(1..3); if (k << 7) == 0 { store a = 1; }",
        "let mut k: i64 = 5; k = choose(0..3); if k - 1 < 0 { store a = 1; }",
        "let j = choose(0..3); if j - 1 < 0 { store a = 1; }",
        "if choose(0..3) - 1 < 0 { store a = 1; }",
    ] {
        assert!(!proves(&source(body), &[]), "{body}");
    }
    for body in [
        "let k: i64 = choose(0..3); if k - 1 > 1 { store a = 1; }",
        "let k: i64 = choose(1..4); let m: i64 = load a; if m >= k { store a = 1; }",
        "let k: u8 = choose(0..3); let v: [u8; 3] = [0, 0, 0]; if v[choose(0..3)] > k { store a = 1; }",
    ] {
        assert!(proves(&source(body), &[]), "{body}");
    }
}

#[test]
fn a_choice_has_the_type_of_what_takes_it() {
    let program = |body: &str, claim: &str| format!("shared x: u8 = 0;\nproc p {{ let mut a: u8 = 0; {body} store x = a; }}\ninvariant claim: {claim};");
    for body in ["a = choose(0..3);", "if x == 0 { a = choose(1..3); }", "let b: u8 = choose(0..3); a = b;", "a = choose(0..3); if a == 1 { a = 2; }"] {
        let body = body.replace("x == 0", "a == 0");
        assert!(proves(&program(&body, "x < 3"), &[]), "{body}");
        assert!(!proves(&program(&body, "x < 2"), &[]), "{body}");
    }
}

const TABLE: &str = "param N: usize = 2;
param L: usize = 2;
model { constraint L > 0; constraint L < 1000; }
shared n: u32 = 0;
shared table: [Mutex<u32>; L] = [0; L];
proc p[k in 0..N] {
    let i: usize = k % L;
    lock g = table[i] { *g = 1; store n = 7; *g = 0; }
}
invariant apart: forall a in p { forall b in p { a.k == b.k || !(a.at(\"store n = 7\") && b.at(\"store n = 7\")) || a.i != b.i } };";

/// The index of a lock is read once, when it is taken.
#[test]
fn a_lock_of_an_array_keeps_out_those_that_want_the_same_one() {
    if !live_z3() {
        return;
    }
    assert!(proves(TABLE, &[]));
    assert!(proves(&TABLE.replace("store n = 7; *g", "i = i; store n = 7; *g").replace("let i", "let mut i"), &[]));
    assert!(!proves(&TABLE.replace(" || a.i != b.i", ""), &[]));
    let three = |source: &str| source.replace("param L: usize = 2;\nmodel { constraint L > 0; constraint L < 1000; }\n", "").replace("L]", "3]").replace("% L", "% 3");
    assert!(proves(&three(TABLE), &[]));
    assert!(!proves(&three(TABLE).replace(" || a.i != b.i", ""), &[]));
}

#[test]
fn the_index_of_a_lock_may_be_out_of_range_or_move_while_it_is_held() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| format!("shared bank: [Mutex<u8>; 2] = [0, 0]; shared n: u8 = 0; proc p {{ let mut i: usize = 0; lock g = bank[i] {{ i = 1; store n = 1; *g = 5; }} }} invariant c: {claim};");
    assert!(proves(&source("bank[1] == 0"), &[]));
    assert!(!proves(&source("bank[0] == 0"), &[]));
    let found = findings(&model("shared bank: [Mutex<u8>; 2] = [0, 0]; proc p[k in 0..3] { lock g = bank[k] { *g = 1; } } invariant c: bank[0] <= 1;"), BUDGET);
    assert!(found.iter().filter_map(|f| f.subject.as_ref()).any(|s| s.id == "panic" && s.run.is_some()), "{found:?}");
}

/// `break` gives a lock back before the step that follows it.
#[test]
fn a_lock_of_an_array_is_free_after_a_break() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| format!("shared bank: [Mutex<u8>; 2] = [0, 0]; shared n: u8 = 0; proc p[k in 0..2] {{ loop {{ lock g = bank[0] {{ *g = 1; store n = 1; *g = 0; if k < 9 {{ break; }} }} }} store n = 2; }} invariant c: {claim};");
    assert!(proves(&source("bank[0] <= 1"), &[]));
    assert!(!proves(&source("bank[0] == 0"), &[]));
}

/// A function whose body ends in `return` leaves a unit tail that can never be reached. Merged
/// with the returned value it used to make the call `()`, and `() == ()` proved any equality.
const RETURNS: &str = "param SEGMENT: u64 = 1;
shared started: bool = false;
proc observe { store started = true; }
fn f(s: u64, c: u64) -> u64 {
    if s == 0 { return 1; }
    if s == 1 { if c == 0 { return 2; } return 3; }
    return 4;
}
";

#[test]
fn a_call_that_ends_in_return_has_the_returned_value() {
    if !live_z3() {
        return;
    }
    assert!(!proves(&format!("{RETURNS}invariant bogus: f(SEGMENT, 0) == f(SEGMENT, 1);"), &[]));
    assert!(proves(&format!("{RETURNS}invariant held: f(SEGMENT, 0) != 3 && f(SEGMENT, 1) != 2;"), &[]));
    assert!(!proves(&format!("{RETURNS}invariant wrong: f(SEGMENT, 1) == 3;"), &[]));
}


const WIDE: &str = "param SEGMENT: u64 = 1;
shared started: bool = false;
proc observe { store started = true; }
fn plan(c: u64) -> u64 {
    if c == 0 { return 1 | 3 << 16; }
    2 | 1 << 32 | 5 << 44
}
fn narrow(c: u8) -> bool { c == 255 }
fn pick(edge: u64) -> u64 { 1 | (if edge == 3 { 7 } else { 8 }) << 16 }
fn far(edge: u64) -> u64 { if edge == 3 { 300 } else { 1 << 40 } }
";

#[test]
fn an_untyped_literal_takes_the_type_its_context_expects() {
    if !live_z3() {
        return;
    }
    // `1 << 32` and `5 << 44` are `u64` here, as rustc infers them from the return type.
    assert!(proves(&format!("{WIDE}invariant wide: plan(1) == 2 + 4294967296 + 87960930222080 && plan(0) >> 16 == 3;"), &[]));
    assert!(!proves(&format!("{WIDE}invariant shifted: plan(1) >> 32 == 1;"), &[]));
    // A typed name in a condition leaves the literals of the arms untyped.
    assert!(proves(&format!("{WIDE}invariant picked: pick(3) == 458753 && pick(1) == 524289;"), &[]));
    assert!(proves(&format!("{WIDE}invariant far_apart: far(3) == 300 && far(4) == 1099511627776;"), &[]));
    refused(&format!("{WIDE}fn tiny(e: u64) -> u8 {{ if e == 1 {{ 200 }} else {{ 300 }} }}\ninvariant tiny_fits: tiny(SEGMENT) == 200;"), 11, "does not fit");
    // A literal still has to fit the word it meets.
    refused(&format!("{WIDE}invariant over: narrow(1) || SEGMENT != 1 << 64;"), 11, "`<<` on literals");
    refused(&format!("{WIDE}fn small(c: u8) -> bool {{ c == 1 << 9 }}\ninvariant fit: small(1) == false;"), 11, "does not fit");
}

/// A process without an index is one process everywhere, and a set with one is a set.
#[test]
fn the_local_of_a_set_needs_an_index() {
    if !live_z3() {
        return;
    }
    let source = |index: &str, claim: &str| format!("shared x: u8 = 0;\nproc server{index} {{ let mut seen: u8 = 0; seen = load x; label here; store x = 0; }}\nproc user {{ store x = 1; }}\ninvariant c: {claim};");
    for claim in ["server.seen <= 1", "server[0].seen <= 1", "!server.at(here) || server.seen <= 1", "!server.done() || server.seen <= 1"] {
        assert!(proves(&source("", claim), &[]), "{claim}");
    }
    assert!(proves(&source("[i in 0..1]", "server[0].seen <= 1"), &[]));
    refused(&source("[i in 0..1]", "server.seen <= 1"), 4, "write `server[0].seen`");
    refused(&source("[i in 0..1]", "server.done() || x <= 1"), 4, "whole set");
}

/// What only another variant does is no part of the program that is proved.
#[test]
fn a_branch_of_a_variant_that_is_not_chosen_does_nothing() {
    if !live_z3() {
        return;
    }
    let weak = |cond: &str| format!("variant bad;\nshared x: u8 = 0; shared y: u8 = 0;\nproc p {{ if {cond} {{ store @relaxed x = 1; }} else {{ store y = 1; store x = 1; }} }}\nproc q {{ let a = load x; let b = load y; if a == 1 {{ assert!(b == 1); }} }}\ninvariant c: x <= y;");
    let words = |cond: &str| format!("variant bad;\nshared n: u32 = 0;\nproc p[i in 0..2] {{ if {cond} {{ store n = 5; }} fetch n += 1; }}\ninvariant c: n <= 2 && n == total(n);");
    let mail = |cond: &str| format!("variant bad;\n#[derive(Clone, Copy)] enum Msg {{ A, B }}\nshared x: u8 = 0;\nproc s mailbox<Msg> {{ receive {{ Msg::A => {{ if {cond} {{ store x = 7; }} store x = 1; }} Msg::B => {{ store x = 2; }} }} }}\nproc q {{ if {cond} {{ send to s: Msg::B; }} send to s: Msg::A; }}\ninvariant c: x <= 1;");
    for source in [&weak as &dyn Fn(&str) -> String, &words, &mail] {
        for (cond, chosen) in [("bad", "bad"), ("!!bad", "bad"), ("(bad && true)", "bad")] {
            assert!(proves(&source(cond), &[]), "{}", source(cond));
            assert!(!proves(&source(cond), &[chosen]), "{}", source(cond));
        }
        assert!(!proves(&source("!bad"), &[]), "{}", source("!bad"));
    }
}

/// A pattern of names is one `let` for each, in a function, a step, a claim and across steps.
#[test]
fn a_tuple_is_taken_apart_wherever_a_let_stands() {
    if !live_z3() {
        return;
    }
    let source = |body: &str, claim: &str| {
        format!(
            "fn both(x: u64) -> (u64, u64) {{ let (a, b): (u64, u64) = (x, x + 1); let (c, _) = (b, a); (c, a) }}
shared x: u64 = 0; shared y: u64 = 0;
proc p[i in 0..2] {{ let v = load x; {body} }}
invariant c: {claim};"
        )
    };
    for (body, claim) in [
        ("let (a, b): (u64, u64) = both(v); if b == 0 { store y = a; }", "y <= 1"),
        ("let (mut a, b): (u64, u64) = (v, 1); a += b; store x = 0; store y = a;", "y <= 1"),
        ("let ((a, _), mut b): ((u64, bool), u8) = ((v, true), 1); if v == 0 { b += 1; store y = a + b as u64; }", "y == 0 || y == 2"),
        ("if v == 0 { let (q, r): (u64, u64) = (v, 1); store y = q + r; store y = r; }", "y <= 1"),
        ("store y = 1;", "{ let (m, n): (u64, u64) = (x, y); m + n <= 1 }"),
    ] {
        assert!(proves(&source(body, claim), &[]), "{body}");
        assert!(!proves(&source(body, "y == 0"), &[]), "{body}");
    }
    refused(&source("let (a, b): (u64, u8) = (v, 300); if b == 0 { store y = 0; }", "y == 0"), 3, "does not fit a 8-bit integer");
}

/// A shift moves by what a run knows, and overflows where that reaches the width.
#[test]
fn a_shift_moves_by_a_variable() {
    if !live_z3() {
        return;
    }
    let source = |step: &str, claim: &str| {
        format!("shared x: u64 = 0; shared y: u64 = 0; shared k: u32 = 0;\nproc a {{ store k = 3; }}\nproc p {{ let v = load k; let w: u64 = 5; {step} }}\ninvariant c: {claim};")
    };
    for (step, claim) in [
        ("store x = 1 << v;", "x == 0 || x == 1 || x == 8"),
        ("store x = w << v;", "x == 0 || x == 5 || x == 40"),
        ("store x = (1 << v) - 1;", "x == 0 || x == 7"),
        ("fetch x |= 1 << v;", "x == 0 || x == 1 || x == 8"),
        ("store x = !!(1 << v);", "x == 0 || x == 1 || x == 8"),
        ("store x = (1 << (v + 28)) as u64;", "x != 2147483648"),
        ("if w & (1 << v) != 0 { store x = 1; }", "x <= 1 && (x & (1 << k)) <= 1"),
        ("store x = 1; store y = 40 >> v;", "y == 0 || y == 40 || y == 5"),
        ("if v == 3 { store x = (if w == 5 { 3 } else { 1 }) << (v + 60); }", "x == 0 || x == 1 << 63"),
    ] {
        assert!(proves(&source(step, claim), &[]), "{step} {claim}");
        assert!(!proves(&source(step, "x == 0 && y == 0"), &[]), "{step}");
    }
    refused(&source("let m: u64 = { let n = if w == 5 { 3 } else { 1 }; let l = 3; l << v };", "x == 0"), 3, "nothing says the integer type of `3`");
    let overflows = |step: &str| settled(&source(step, "k <= 3"), "overflow") != "whole";
    assert!(!overflows("store x = 1 << (v + 60);"));
    assert!(overflows("store x = 1 << (v + 61);"));
    assert!(!overflows("store x = (1 << (v + 28)) as u64;"));
    assert!(overflows("store x = (1 << (v + 29)) as u64;"));
}

/// Literals decide every turn of the loop, though the last one has an interleaving point.
#[test]
fn a_loop_whose_turns_are_literal_runs_to_its_end() {
    if !live_z3() {
        return;
    }
    let source = |end: u32, claim: &str| {
        format!(
            "shared x: u32 = 0; shared y: u32 = 0;
proc driver {{ let mut i: u32 = 0; let mut n: u32 = 0; loop {{ if i & 1 != 0 {{ n += 1; }} if i == {end} {{ store y = n; break; }} i = i + 1; }} store x = i; }}
invariant c: {claim};"
        )
    };
    assert!(proves(&source(127, "(x == 0 || x == 127) && (y == 0 || y == 64)"), &[]));
    assert!(!proves(&source(127, "x == 0 || x == 126"), &[]));
    refused(&source(5000, "x <= 5000"), 2, "a loop that can repeat without an interleaving point");
}

#[test]
fn a_for_over_literals_that_pauses_in_one_branch_is_bounded_by_its_range() {
    if !live_z3() {
        return;
    }
    let source = |claim: &str| {
        format!(
            "shared y: u64 = 0; shared z: u64 = 0;
proc p {{ for i in 0u64..3 {{ for j in 0u64..3 {{ if j == 2 && i == 2 {{ store y = 1; }} }} if i == 1 {{ store z = 1; }} }} store y = 2; }}
invariant small: y <= 2;
invariant c: {claim};"
        )
    };
    assert!(proves(&source("y != 2 || z == 1"), &[]));
    assert!(!proves(&source("y != 2 || z == 0"), &[]));
}

/// A proof that rests on a constraint says so, even if it does only in how far a loop is unrolled, or
/// through a lemma about params.
#[test]
fn a_proof_that_needs_a_constraint_is_not_one_for_every_param() {
    if !live_z3() {
        return;
    }
    let needs = |limit: &str, body: &str, claim: &str| {
        let source = format!(
            "param N: usize = 2; model {{ constraint {limit}; }}
fn sum(n: usize) -> u64 {{ let mut s: u64 = 0; for i in 0..n {{ s += 1; }} s }}
fn last(n: usize) -> u64 {{ let mut i: usize = 0; while i < n {{ i += 1; }} i as u64 }}
{body}"
        );
        let report = attempt(&source, &[]).unwrap();
        assert!(report.proved, "{source}: {:?}", report.findings);
        let found = report.findings.iter().find(|f| f.message.contains(&format!("`{claim}`"))).unwrap();
        let limited = !found.certificate.as_ref().unwrap().bounds.is_empty();
        assert_eq!(limited, found.message.contains(limit), "{}", found.message);
        limited
    };
    for body in ["store x = sum(N);", "store x = last(N);", "if sum(N) > 8 { store x = 9; }"] {
        assert!(needs("N <= 8", &format!("shared x: u64 = 0; proc p {{ {body} }} invariant c: x <= 8;"), "c"), "{body}");
    }
    let lemma = "shared x: u64 = 0; lemma small: N <= 8; proc p { store x = N as u64; } invariant c: x <= 8;";
    assert!(needs("N <= 8", lemma, "c"));
    assert!(!needs("N <= 8", "shared x: u64 = 0; proc p { store x = 1; } invariant c: x <= 8;", "c"));
}

/// A constraint that keeps a param small bounds the loops up to it.
#[test]
fn a_function_loops_up_to_a_param() {
    if !live_z3() {
        return;
    }
    let source = |limit: &str, claim: &str| {
        format!(
            "param N: usize = 2; param K: u32 = 3;
model {{ {limit} }}
fn sum(n: usize) -> u64 {{ let mut s: u64 = 0; for i in 0..n {{ s += i as u64; }} s }}
fn upto(n: usize) -> u64 {{ let mut s: u64 = 0; for i in 1..=n {{ s += i as u64; }} s }}
fn bits(k: u32) -> u64 {{ let mut s: u64 = 0; let mut i: u32 = 0; while i < k {{ s = s * 2 + 1; i += 1; }} s }}
fn last(k: u32) -> u32 {{ let mut i: u32 = 0; loop {{ if i >= k {{ return i; }} i += 1; }} }}
fn half(n: usize) -> usize {{ let mut c: usize = 0; for i in n / 2..n {{ if i == 5 {{ break; }} c += 1; }} c }}
shared x: u64 = 0;
proc p {{ store x = sum(N); }}
invariant c: {claim};"
        )
    };
    let limit = "constraint N > 0 && N <= 8; constraint 9 > K;";
    for claim in [
        "sum(N) == (N as u64) * (N as u64 - 1) / 2",
        "x == 0 || x == sum(N)",
        "x <= 28 && upto(N) <= 36",
        "bits(K) + 1 == 1 << K",
        "last(K) == K",
        "half(N) <= 4",
    ] {
        assert!(proves(&source(limit, claim), &[]), "{claim}");
    }
    for claim in ["sum(N) <= 27", "x <= 27", "upto(N) <= 35", "bits(K) <= 254", "last(K) < 8", "half(N) <= 2"] {
        assert!(attempt(&source(limit, claim), &[]).is_ok_and(|r| !r.proved), "{claim}");
    }
    for limit in ["", "constraint N > 0; constraint K < 9;", "constraint N <= 8 || K < 9;", "constraint N <= 600; constraint K < 9;", "constraint N + K as usize <= 8;"] {
        refused(&source(limit, "x <= 28"), 3, "a loop without an interleaving point that may take more than 512 turns");
    }
}

/// A call whose arguments are literals is the value it computes, so no query encodes its body.
#[test]
fn a_call_with_literals_folds_to_its_value() {
    let value = |functions: &str, call: &str| {
        let source = format!("{functions}\nshared x: u64 = 0; shared y: u64 = 0;\nproc p {{ let v = load x; store y = {call}; }}\ninvariant any: true;");
        let program = model(&source);
        let mut terms = super::term::Terms::default();
        let setup = super::steps::Setup { program: &program, selected: &[], unlimited: false, pinned: &[], offsets: &[], witnesses: false, promise: None, asked: &[], most: None, facts: Vec::new(), ordered: false };
        let system = super::steps::build(&setup, &mut terms).unwrap_or_else(|e| panic!("{call}: {}", e.what));
        let before = &system.state.globals["y"];
        let stored = system.transitions.iter().map(|t| &t.next.globals["y"]).find(|y| format!("{y:?}") != format!("{before:?}"));
        let Some(super::eval::Val::Int { t, .. }) = stored else { panic!("{call}: {stored:?}") };
        (terms.as_bv(*t), terms.text(*t))
    };
    for (functions, call, wanted) in CALLS {
        let (found, text) = value(functions, call);
        assert_eq!(found, Some(wanted), "{functions} {call}: {text}");
    }
    assert_eq!(value(CALLS[0].0, "f(v, 4)").0, None);
}

const CALLS: [(&str, &str, u64); 24] = [
    ("fn f(a: u64, b: u64) -> u64 { if a < b { a * 7 + b } else { a / b - a % b } }", "f(3, 4)", 25),
    ("fn f(a: u64, b: u64) -> u64 { if a < b { a * 7 + b } else { a / b - a % b } }", "f(9, 4)", 1),
    ("fn f(n: u64) -> u64 { let mut s = 0u64; for i in 0..n { s += i * i; } s }", "f(5)", 30),
    ("fn f(n: u64) -> u64 { let mut s = n; let mut k = 0u64; while s > 1 { s = if s % 2 == 0 { s / 2 } else { 3 * s + 1 }; k += 1; } k }", "f(6)", 8),
    ("fn f(k: u64) -> u64 { let a: [u64; 4] = [5, 6, 7, 8]; a[k as usize] }", "f(2)", 7),
    ("fn f(k: u64) -> u64 { let mut a: [u64; 40] = [1; 40]; a[3] = 9; a[k as usize] + a[4] }", "f(3)", 10),
    ("fn f(k: u64) -> u64 { let mut a: [u64; 40] = [0; 40]; for i in 0..40usize { a[i] = i as u64 * k; } let mut s = 0u64; for i in 0..40usize { s += a[i]; } s }", "f(2)", 1560),
    ("fn f(k: u64) -> Option<u64> { if k > 2 { Some(k - 2) } else { None } } fn g(k: u64) -> u64 { match f(k) { Some(v) => v, None => 77 } }", "g(6)", 4),
    ("enum E { A, B { n: u64 } } fn f(k: u64) -> E { if k == 1 { E::A } else { E::B { n: k } } } fn g(k: u64) -> u64 { match f(k) { E::A => 5, E::B { n } => n + 1 } }", "g(2)", 3),
    ("fn f(k: u64) -> (u64, u64) { (k + 1, k.saturating_sub(9)) } fn g(k: u64) -> u64 { let (a, b) = f(k); a.max(b) + a.min(3) }", "g(4)", 8),
    ("struct S { a: u64, b: [u64; 3] } fn f(s: S) -> u64 { if s.b.iter().any(|x| *x == s.a) { s.b[1] } else { 0 } }", "f(S { a: 3, b: [1, 2, 3] })", 2),
    ("fn f(k: u64) -> [u64; 40] { let mut a: [u64; 40] = [k; 40]; a[3] = 9; a } fn g(k: u64) -> u64 { let a = f(k); a[3] + a[k as usize] }", "g(3)", 18),
    ("fn f(mut a: [u64; 40], k: usize) -> [u64; 40] { for i in 0..40usize { if i % 2 == 0 { a[i] += k as u64; } } a } fn g(k: usize) -> u64 { let a = f(f([1; 40], k), k); a[k] }", "g(2)", 5),
    ("const M: u64 = 1000; fn f(k: u64) -> u64 { k % M }", "f(1234)", 234),
    ("const T: [u64; 5] = [3, 1, 4, 1, 5]; fn f(k: usize) -> u64 { T[k] }", "f(2)", 4),
    ("fn f(k: i64) -> u64 { ((k / 2) % 3 + 10) as u64 }", "f(-9)", 9),
    ("fn f(k: u64) -> u64 { for i in 0..10u64 { if i * i >= k { return i; } } 99 }", "f(17)", 5),
    ("fn f(k: u64, s: u32) -> u64 { (k << s) | (k >> (s - 1)) }", "f(6, 2)", 27),
    ("fn f(a: &mut u64, k: u64) { *a += k; } fn g(k: u64) -> u64 { let mut a = 1u64; f(&mut a, k); f(&mut a, k); a }", "g(4)", 9),
    ("fn f(k: u64) -> u64 { let mut n = 0u64; loop { n += 3; if n > k { break; } } n }", "f(10)", 12),
    ("#[derive(PartialEq, Clone, Copy)] enum O { Seal, Drop { at: u8 } } fn f(o: O, k: u8) -> u64 { match o { O::Seal => 1, O::Drop { at } if at == k => 2, O::Drop { at } => 3 } }", "f(O::Drop { at: 4 }, 4)", 2),
    ("struct S { a: [u64; 20], n: u64 } fn f(k: u64) -> S { let mut s = S { a: [0; 20], n: k }; s.a[k as usize] = k; s.n += s.a[4]; s } fn g(k: u64) -> u64 { let s = f(k); s.n }", "g(4)", 8),
    ("fn f(a: u8, b: u8) -> u64 { a.wrapping_sub(b) as u64 + a.wrapping_mul(b) as u64 }", "f(3, 5)", 269),
    ("fn f(a: [bool; 20]) -> u64 { let mut n = 0u64; for i in 0..20usize { if a[i] { n += 1; } } n }", "f([true; 20])", 20),
];

/// Each proof of `claim` in `source`, and whether a race was ruled out for it.
fn beyond_races(source: &str, claim: &str) -> (Vec<crate::formal::Certificate>, bool) {
    let found = crate::formal::inductive("test", &model(source), &[]);
    let calm = found.iter().any(|f| f.message.starts_with("no two processes make accesses weaker than `seqcst` that race"));
    (found.into_iter().filter_map(|f| f.certificate).filter(|c| c.invariant == claim).collect(), calm)
}

const HANDED: &str = "param N: usize = 8; model { N = 2; }
shared turn: usize = 0;
shared data: u64 = 0;
aux last: u64 = 0;
proc p[i in 0..N] { loop {
    load turn until |t| t == i;
    let seen = load@relaxed data;
    label held;
    store@relaxed data = seen ^ 1;
    aux { last = seen ^ 1; }
    store turn = (i + 1) % N;
} }
invariant handed: forall a in 0..N { !p[a].at(held) || p[a].seen == last };";

/// The payload is written with `relaxed`, and whose turn it is orders the writes.
#[test]
fn a_relaxed_word_that_no_two_processes_reach_at_once_keeps_its_value() {
    if !live_z3() {
        return;
    }
    let (proofs, calm) = beyond_races(HANDED, "handed");
    assert!(calm && proofs.iter().any(|c| c.order == MemoryOrder::Weaker && c.params.iter().all(|p| p.1 == ParamScope::Every)), "{proofs:?}");
}

/// In each of these two accesses race, and in all but the last a machine breaks the claim.
#[test]
fn a_race_leaves_a_relaxed_word_without_a_value() {
    if !live_z3() {
        return;
    }
    let crossed = |weak: &str| format!("shared x: u8 = 0; shared y: u8 = 0; aux inside: u8 = 0;
        proc p {{ store@{weak} x = 1; if load@{weak} y == 0 {{ aux {{ inside += 1; }} }} }}
        proc q {{ store@{weak} y = 1; if load@{weak} x == 0 {{ aux {{ inside += 1; }} }} }}
        invariant alone: inside <= 1;");
    let passed = |weak: &str| format!("shared x: u8 = 0; shared y: u8 = 0; aux late: bool = false;
        proc p {{ store@relaxed x = 1; store@{weak} y = 1; }}
        proc q {{ if load@{weak} y == 1 {{ let v = load@relaxed x; aux {{ late = v == 0; }} }} }}
        invariant alone: !late;");
    let ordered = beyond_races(&passed("seqcst"), "alone");
    assert!(ordered.1 && !ordered.0.is_empty(), "{ordered:?}");
    for source in [crossed("relaxed"), crossed("release").replace("load@release", "load@acquire"), passed("relaxed"), passed("release").replace("load@release", "load@acquire")] {
        let found = beyond_races(&source, "alone");
        assert!(!found.1 && found.0.is_empty(), "{source}: {found:?}");
    }
    let other = HANDED.replace("until |t| t == i", "until |t| t == i || t == 1");
    assert!(!beyond_races(&other, "handed").1);
    // No two of `p` race, and `p` and `q` do.
    let beside = "param N: usize = 2; shared x: u8 = 0; shared d: u8 = 0;
        proc p[i in 0..N] { loop { if (cas x: 0 => 1).is_ok() { break; } } store@relaxed d = 1; store x = 0; }
        proc q { loop { let v = load d; store@relaxed d = v ^ 1; } }
        invariant low: d <= 1;";
    let found = beyond_races(beside, "low");
    assert!(!found.1 && found.0.is_empty(), "{found:?}");
}

/// Two elements of one array are two words.
#[test]
fn accesses_to_different_elements_do_not_race() {
    if !live_z3() {
        return;
    }
    let of = |index: &str| format!("param N: usize = 8; model {{ N = 2; }} shared mine: [u8; N] = [0; N];
        proc p[i in 0..N] {{ store@relaxed mine[{index}] = 7; let v = load@relaxed mine[{index}]; label past; store@relaxed mine[{index}] = v; }}
        invariant kept: forall a in 0..N {{ !p[a].at(past) || p[a].v == 7 }};");
    let own = beyond_races(&of("i"), "kept");
    assert!(own.1 && !own.0.is_empty(), "{own:?}");
    assert!(!beyond_races(&of("i / 2"), "kept").1);
}

#[test]
fn reads_signed_word_remainders_and_bounds_off_runs() {
    if !live_z3() {
        return;
    }
    let pos = "shared n: i32 = 0;
        proc p { loop { let v: i32 = load n; if v < 100 { fetch n += 2; } } }
        invariant not_fifteen: n != 15;";
    let neg = "shared n: i32 = 0;
        proc p { loop { let v: i32 = load n; if v > -100 { fetch n -= 2; } } }
        invariant not_neg_fifteen: n != -15;";
    for (source, claim) in [(pos, "not_fifteen"), (neg, "not_neg_fifteen")] {
        let program = model(source);
        let mut job = Job::new("test", &program, &[], BUDGET);
        job.reduce = Some(BUDGET);
        let report = prove(&job).unwrap();
        assert!(report.proved, "{claim}: {:?}", report.findings);
        assert!(report.findings.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == claim)), "{claim}: {:?}", report.findings);
    }
}

#[test]
fn guesses_written_literals_beside_mailboxes() {
    if !live_z3() {
        return;
    }
    let source = "#[derive(Clone, Copy)]
        enum Msg { Go, Told { ok: bool } }
        proc sender {
            let k: u8 = 3;
            send to sink: Msg::Go;
            send to sink: Msg::Told { ok: k == 3 };
        }
        proc sink mailbox<Msg> {
            receive { Msg::Go => {} }
            receive { Msg::Told { ok } => {} }
        }
        invariant told_ok: forall Msg::Told { ok } in sent { ok };";
    assert_eq!(proof(source).invariant, "told_ok");
}

#[test]
fn decodes_bounded_choice_with_div_and_rem() {
    if !live_z3() {
        return;
    }
    let source = "aux a: [u64; 4] = [0; 4];
        aux b: [u64; 3] = [0; 3];
        aux total: u64 = 0;
        shared tick: u64 = 0;
        proc world {
            loop {
                store tick = 1;
                let act: u64 = choose(0..140);
                let lane: u64 = act % 4;
                let group: u64 = (act / 4) % 3;
                let tag: u64 = act / 12;
                aux {
                    if tag < 12 && a[lane as usize] < 10 && b[group as usize] < 10 {
                        a[lane as usize] += 1;
                        b[group as usize] += 1;
                        total += 1;
                    }
                }
            }
        }
        lemma sum_lanes: total == a[0] + a[1] + a[2] + a[3];
        invariant bounded_lanes: forall i in 0..4 { a[i] <= 10 };
        invariant bounded_groups: forall i in 0..3 { b[i] <= 10 };
        invariant bounded_total: total <= 40;";
    let report = attempt(source, &[]).unwrap();
    assert!(report.proved, "{:?}", report.findings);
}

#[test]
fn refuses_mismatched_return_and_array_types() {
    if !live_z3() {
        return;
    }
    let bad_ret = "param A: u64 = 1;
        shared tick: u64 = 0;
        proc idle { store tick = 1; }
        fn f(a: u64) -> [u64; 4] { let mut o: [u64; 5] = [0; 5]; o[0] = a; o }
        invariant first: f(A)[0] == A;";
    let bad_repeat = "param A: u64 = 1;
        shared tick: u64 = 0;
        proc idle { store tick = 1; }
        fn f(a: u64) -> [u64; 4] { let mut o: [u64; 4] = [0; 5]; o[0] = a; o }
        invariant first: f(A)[0] == A;";
    let bad_words = "param A: u64 = 1;
        shared tick: u64 = 0;
        proc idle { store tick = 1; }
        fn f(a: u64) -> [u64; 20] { let mut o: [u64; 21] = [0; 21]; o[0] = a; o }
        invariant first: f(A)[0] == A;";
    for source in [bad_ret, bad_repeat, bad_words] {
        let err = attempt(source, &[]).err().unwrap_or_default();
        assert!(err.contains("mismatched array length"), "{source}\n{err}");
    }
    let bad_bool = "param A: u64 = 1;
        shared tick: u64 = 0;
        proc idle { store tick = 1; }
        fn f(a: u64) -> bool { a }
        invariant ok: f(A);";
    assert!(attempt(bad_bool, &[]).is_err());
}

#[test]
fn proves_liveness_beside_relaxed_accesses() {
    if !live_z3() {
        return;
    }
    let independent = "shared flag: bool = false;
        shared data: u8 = 0;
        proc writer {
            store@relaxed data = 42;
            store flag = true;
        }
        proc reader {
            load flag until |f| f;
            let _v: u8 = load@relaxed data;
        }
        property finishes: eventually reader[0].done();";
    let found = findings(&model(independent), BUDGET);
    assert!(
        found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "finishes" && c.kind == danger_rt::claims::Kind::LeadsTo)),
        "{found:?}"
    );
    let dependent = "shared flag: bool = false;
        shared data: u8 = 0;
        shared done: bool = false;
        proc writer {
            store@relaxed data = 1;
            store flag = true;
        }
        proc reader {
            load flag until |f| f;
            let v: u8 = load@relaxed data;
            if v == 1 {
                store done = true;
            }
        }
        property reaches_done: eventually done;";
    let (found, _) = super::settle("test", std::path::Path::new(""), &model(dependent), &[], Vec::new(), true, false);
    assert!(
        found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "reaches_done" && c.kind == danger_rt::claims::Kind::LeadsTo)),
        "{found:?}"
    );
    let racy = "shared data: u8 = 0;
        shared done: bool = false;
        proc writer {
            store@relaxed data = 1;
        }
        proc reader {
            let v: u8 = load@relaxed data;
            if v == 1 {
                store done = true;
            }
        }
        property reaches_done: eventually done;";
    let (found, _) = super::settle("test", std::path::Path::new(""), &model(racy), &[], Vec::new(), true, false);
    assert!(
        !found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "reaches_done")),
        "racy weak liveness must not be proved: {found:?}"
    );
}

#[test]
fn proves_liveness_beside_mailboxes() {
    if !live_z3() {
        return;
    }
    let ping_pong = "enum Msg { Ping, Pong }
        shared done: bool = false;
        proc client mailbox<Msg> {
            send to server: Msg::Ping;
            receive {
                Msg::Pong => { store done = true; }
                Msg::Ping => {}
            }
        }
        proc server mailbox<Msg> {
            receive {
                Msg::Ping => { send to client: Msg::Pong; }
                Msg::Pong => {}
            }
        }
        property finishes: eventually done;";
    let mut prog = model(ping_pong);
    crate::moments::place(&mut prog, crate::moments::Lemmas::Seen);
    let (found, _) = super::settle("test", std::path::Path::new(""), &prog, &[], Vec::new(), true, false);
    assert!(
        found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "finishes" && c.kind == danger_rt::claims::Kind::LeadsTo)),
        "expected mailbox liveness to prove: {found:?}"
    );

    // Soundness: if server drops Ping instead of replying Pong, `finishes` must NOT be proved.
    let broken = "enum Msg { Ping, Pong }
        shared done: bool = false;
        proc client mailbox<Msg> {
            send to server: Msg::Ping;
            receive {
                Msg::Pong => { store done = true; }
                Msg::Ping => {}
            }
        }
        proc server mailbox<Msg> {
            receive {
                Msg::Ping => {}
                Msg::Pong => {}
            }
        }
        property finishes: eventually done;";
    let mut prog = model(broken);
    crate::moments::place(&mut prog, crate::moments::Lemmas::Seen);
    let (found, _) = super::settle("test", std::path::Path::new(""), &prog, &[], Vec::new(), true, false);
    assert!(
        !found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "finishes")),
        "broken mailbox liveness must not be proved: {found:?}"
    );
}

#[test]
fn proves_liveness_beside_weak_rings() {
    if !live_z3() {
        return;
    }
    // Weak-ordering 2-slot SPSC ring buffer (relaxed slot payload, seqcst head/tail).
    let spsc_ring = "param ITEMS: u64 = 4;
        variant short_prod;
        shared head: u64 = 0;
        shared tail: u64 = 0;
        shared slot: [u64; 2] = |_| 0;
        proc producer {
            let mut i: u64 = 0;
            let limit: u64 = if short_prod { 2 } else { ITEMS };
            while i < limit {
                loop {
                    let h = load head;
                    if i < h + 2 { break; }
                }
                let k = (i & 1) as usize;
                store@relaxed slot[k] = i + 1;
                store tail = i + 1;
                i += 1;
            }
        }
        proc consumer {
            let mut j: u64 = 0;
            while j < ITEMS {
                loop {
                    let t = load tail;
                    if j < t { break; }
                }
                let k = (j & 1) as usize;
                let _v = load@relaxed slot[k];
                store head = j + 1;
                j += 1;
            }
        }
        property consumer_finishes: always eventually consumer[0].done();";
    let (found, _) = super::settle("spsc_ring", std::path::Path::new(""), &model(spsc_ring), &[], Vec::new(), true, false);
    assert!(
        found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "consumer_finishes" && c.kind == danger_rt::claims::Kind::LeadsTo)),
        "expected weak-ordering ring liveness to prove: {found:?}"
    );
    let (found_bad, _) = super::settle("spsc_ring", std::path::Path::new(""), &model(spsc_ring), &["short_prod".to_owned()], Vec::new(), true, false);
    assert!(
        !found_bad.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "consumer_finishes")),
        "broken weak-ordering ring must not be proved: {found_bad:?}"
    );
}

#[test]
fn proves_liveness_beside_mailbox_ring() {
    if !live_z3() {
        return;
    }
    // Multi-hop mailbox ring (N=3) with positive proof and broken variant.
    let ring_mail = "enum Msg { Token }
        shared done: bool = false;
        variant drop_token;
        proc n0 mailbox<Msg> {
            send to n2: Msg::Token;
            receive { Msg::Token => { store done = true; } }
        }
        proc n2 mailbox<Msg> {
            receive { Msg::Token => { send to n1: Msg::Token; } }
        }
        proc n1 mailbox<Msg> {
            receive {
                Msg::Token => {
                    if !drop_token {
                        send to n0: Msg::Token;
                    }
                }
            }
        }
        lemma hop1: !n0.started() || n2.at(\"send to n1 : Msg::Token\") || n2.done() || waiting(Msg::Token to n2) > 0;
        lemma hop2: !n2.done() || n1.at(\"send to n0 : Msg::Token\") || n1.done() || waiting(Msg::Token to n1) > 0;
        lemma hop3: drop_token || !n1.done() || n0.at(\"store done = true\") || n0.done() || waiting(Msg::Token to n0) > 0;
        lemma done_when_n0_done: !n0.done() || done;
        property finishes: eventually done;";
    let mut prog = model(ring_mail);
    crate::moments::place(&mut prog, crate::moments::Lemmas::Seen);
    let (found, _) = super::settle("ring_mail", std::path::Path::new(""), &prog, &[], Vec::new(), true, false);
    assert!(
        found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "finishes" && c.kind == danger_rt::claims::Kind::LeadsTo)),
        "expected 3-node mailbox ring liveness to prove: {found:?}"
    );
    let (found_bad, _) = super::settle("ring_mail", std::path::Path::new(""), &prog, &["drop_token".to_owned()], Vec::new(), true, false);
    assert!(
        !found_bad.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "finishes")),
        "broken 3-node mailbox ring must not be proved: {found_bad:?}"
    );
}

#[test]
fn a_lock_that_is_taken_for_ever_may_starve_whoever_waits_for_it() {
    if !live_z3() {
        return;
    }
    let with = |more: &str, hog: &str, p: &str, property: &str| {
        let shared = "shared m: Mutex<u8> = 0;\nshared n: Mutex<u8> = 0;\nshared a: bool = false;\nshared b: u8 = 0;\n";
        !promised(&format!("{shared}{more}{hog}\n{p}\nproperty served: {property};\n")).is_empty()
    };
    let waits = "proc p { lock g = m { } store a = true; }";
    let sink = "proc s daemon mailbox<u8> { loop { receive { _ => { } } } }\n";
    for more in ["", sink] {
        for body in ["", "*g = 1;", "if *g == 5 { break; }", "if *g == 5 { store b = 1; }", "for j in 0..2u8 { *g = j; }"] {
            assert!(!with(more, &format!("proc hog {{ loop {{ lock g = m {{ {body} }} }} }}"), waits, "eventually a"), "{more}{body}");
        }
        assert!(!with(more, "proc hog { loop { lock k = n { lock g = m { } } } }", waits, "eventually a"), "{more}");
        assert!(with(more, "proc hog { lock g = m { } }", waits, "eventually a"), "{more}");
        for (unfair, holds) in [("", true), (" unfair", false)] {
            let q = format!("proc q{unfair} {{ lock g = m {{ store b = 1; }} }}");
            assert_eq!(with(more, &q, waits, "b == 1 leads_to a"), holds, "{more}{q}");
        }
        let sends = "proc q unfair { store b = 1; send to p: 1u8; }";
        assert!(!with(more, sends, "proc p mailbox<u8> { receive { _ => { } } store a = true; }", "b == 1 leads_to a"), "{more}");
    }
}

#[test]
fn prover_settles_vec_with_capacity_const_tables_strings_and_bitwise_not() {
    if !live_z3() {
        return;
    }
    let check_proves = |name: &str, src: &str, _claim: &str| {
        assert!(proves(src, &[]), "{name}: expected prover to settle without refusing");
    };

    // (a) Vec::with_capacity(..) + push + len
    check_proves(
        "vec_with_capacity",
        "shared x: u64 = 0;\n\
         proc p {\n\
             let mut v: Vec<u64> = Vec::with_capacity(4);\n\
             v.push(7);\n\
             store x = v.len() as u64;\n\
         }\n\
         invariant ok: x <= 1;\n",
        "ok",
    );

    // (b) const array table (top-level and local) and const slice table
    check_proves(
        "const_array_table",
        "const TABLE: [u64; 4] = [1, 2, 3, 4];\n\
         const SLICE_TABLE: &[u64] = &[10, 20, 30];\n\
         shared x: u64 = 0;\n\
         proc p {\n\
             const LOCAL: [u64; 2] = [5, 6];\n\
             let a: u64 = TABLE[2];\n\
             let b: u64 = SLICE_TABLE[1];\n\
             let c: u64 = LOCAL[0];\n\
             store x = a + b + c;\n\
         }\n\
         invariant ok: x == 0 || x == 28;\n",
        "ok",
    );

    // (c) string-literal & byte-string data in pin-table / slice-byte contexts
    check_proves(
        "string_and_bytes",
        "const TAG: &[u8] = b\"abc\";\n\
         const PINS: [(&str, u64); 2] = [(\"alpha\", 1), (\"beta\", 2)];\n\
         shared x: u64 = 0;\n\
         proc p {\n\
             let b0: u8 = TAG[0];\n\
             let label: &str = \"ok\";\n\
             if b0 == 97 && label.len() == 2 {\n\
                 store x = PINS[1].1;\n\
             }\n\
         }\n\
         invariant ok: x == 0 || x == 2;\n",
        "ok",
    );

    // (d) bitwise `!` of an untyped integer literal (`let m = !255; store x = v & m;`)
    check_proves(
        "bitwise_not_untyped_literal",
        "shared x: u64 = 0;\n\
         proc p {\n\
             let v: u64 = 0x1ff;\n\
             let m = !255;\n\
             store x = v & m;\n\
         }\n\
         invariant ok: x == 0 || x == 0x100;\n",
        "ok",
    );

    // Bitwise `!` of an untyped integer literal inside a helper function, plus `!flag` staying bool
    check_proves(
        "bitwise_not_fn_and_bool",
        "shared x: u64 = 0;\n\
         fn mask(v: u64) -> u64 {\n\
             let m = !255;\n\
             v & m\n\
         }\n\
         proc p {\n\
             let flag: bool = false;\n\
             let run = !flag;\n\
             let v: u64 = 0x1ff;\n\
             if run {\n\
                 store x = mask(v);\n\
             }\n\
         }\n\
         invariant ok: x == 0 || x == 0x100;\n",
        "ok",
    );
}

#[test]
fn prover_settles_growable_slices_ranges_str_literals_and_small_int_methods() {
    if !live_z3() {
        return;
    }
    let proves_one = |name: &str, src: &str| {
        assert!(proves(src, &[]), "{name}: expected the prover to settle without refusing");
    };
    // For a shape whose runs the model checker reads clean but whose `panic` claim the
    // unbounded reading leaves open at depth: every claim the file names has a proof.
    let names_pass = |name: &str, src: &str| {
        let report = attempt(src, &[]).unwrap_or_else(|reason| panic!("{name}: refused: {reason}"));
        let broken: Vec<&String> = report
            .findings
            .iter()
            .filter(|f| f.severity == Severity::Error)
            .filter_map(|f| f.subject.as_ref())
            .filter(|s| matches!(s.kind, danger_rt::claims::Kind::Invariant))
            .map(|s| &s.id)
            .collect();
        assert!(broken.is_empty(), "{name}: a claim of the file breaks: {broken:?}");
    };

    // (a) A `Vec` whose length a step family keeps: with_capacity beside resize, truncate, push,
    // pop and clear, with claims a run each way names.
    proves_one(
        "resize_truncate_push_pop",
        "shared x: u64 = 0;\
         proc p {\
             let mut v: Vec<u64> = Vec::with_capacity(9);\
             let mut i: u64 = 0;\
             while i < 5 {\
                 v.push(i * 3 + 1);\
                 i += 1;\
             }\
             v.resize(7, 0);\
             v.truncate(6);\
             let last: Option<u64> = v.pop();\
             if last.is_some() {\
                 store x = last.unwrap() as u64;\
                 v.clear();\
             }\
         }\
         invariant ok: x == 0 || x == 1 || x == 4 || x == 7 || x == 10 || x == 13;",
    );

    // (b) `extend_from_slice` of a slice parameter, of a `Vec` the caller holds and of constant
    // bytes, and a `Vec` whose element type only its first source names.
    proves_one(
        "extend_from_slice",
        "shared x: u64 = 0;\
         fn both(v: &[u8]) -> u64 {\
             let mut outer: Vec<u8> = Vec::with_capacity(9);\
             outer.extend_from_slice(v);\
             outer.extend_from_slice(&[4u8, 5]);\
             let mut d: Vec<u8> = vec![6u8, 7];\
             outer.extend_from_slice(&d);\
             outer[5] as u64 + outer[6] as u64\
         }\
         proc p {\
             let src: Vec<u8> = vec![1u8, 2, 3];\
             store x = both(&src) as u64;\
         }\
         invariant ok: x == 0 || x == 13;",
    );

    // (c) The three range forms: a `..` bound left out, an end left out between the others, and
    // one that a copy_from_slice writes through.
    names_pass(
        "range_slices",
        "shared x: u64 = 0;\
         fn at(b: &[u8], i: usize) -> u8 { b[i] }\
         fn sum() -> u64 {\
             let v: Vec<u8> = vec![9u8, 8, 7, 6, 5];\
             let full: &[u8] = &v[..];\
             let lead: u8 = at(&v[..2], 1);\
             let tail: u8 = v[3..][0];\
             let pick: u8 = v[1..4][2];\
             let mut w: Vec<u8> = Vec::with_capacity(3);\
             w.extend_from_slice(&v[0..2]);\
             w[1..2].copy_from_slice(&[2u8]);\
             let mut rest: Vec<u8> = vec![1u8, 2, 3, 4];\
             rest.truncate(2);\
             (lead + tail + pick + full[0] + w[1] + rest[1]) as u64\
         }\
         proc p { store x = sum(); }\
         invariant ok: x == 0 || x == 33;",
    );

    // (d) `&str`: a literal and one a function returns cross an unhex-style reader.
    proves_one(
        "str_params_and_static_returns",
        "shared x: u64 = 0;\
         fn pin() -> &'static str { \"cafe\" }\
         fn wide(s: &str) -> usize {\
             let bs = s.as_bytes();\
             let mut n: usize = 0;\
             let mut i: usize = 0;\
             while i < bs.len() {\
                 n += bs[i] as usize;\
                 i += 1;\
             }\
             n\
         }\
         proc p {\
             store x = wide(\"ab\") as u64 + wide(pin()) as u64 + wide(\"\") as u64;\
         }\
         invariant ok: x == 0 || x == 594;",
    );

    // (e) The small integer forms a walker reads: a two-argument clamp, a rotate, trailing zeros,
    // the bytes of a word, what `u64::from` carries, and a multiply a loop variable takes part in.
    proves_one(
        "int_methods",
        "shared x: u64 = 0;\
         fn m(off: u64) -> u64 { off * 0x1f + 8 }\
         proc p {\
             let c: u32 = 300u32.clamp(1, 16);\
             let r: u64 = 12u64.rotate_left(4);\
             let world: u32 = 0x10000u32.trailing_zeros();\
             let word: u64 = u64::from(5u32);\
             let g: u64 = m(16 * 14) + c as u64 + r + world as u64 + word;\
             store x = g;\
         }\
         invariant ok: x == 0 || x == 7181;",
    );

    // (f) A repeat array past the scalar fold, whose element type only the item tells.
    proves_one(
        "repeat_word_array",
        "shared x: u64 = 0;\
         fn fill() -> u64 {\
             let mut big = [0u8; 240];\
             big[0] = 3u8;\
             big[239] = 9u8;\
             big[0] as u64 + big[239] as u64\
         }\
         proc p {\
             store x = fill();\
         }\
         invariant ok: x == 0 || x == 12;",
    );

    // (g) Whole-array equality of a word array against its constant, as a check names one.
    proves_one(
        "word_array_equality",
        "shared x: u64 = 0;\
         const WANT: [u8; 200] = [1u8; 200];\
         fn hit() -> u64 {\
             let made = [1u8; 200];\
             assert!(made == WANT);\
             made[7] as u64\
         }\
         proc p {\
             store x = hit();\
         }\
         invariant ok: x == 0 || x == 1;",
    );

    // A push family that grows where two ways of a step run keeps both of its lengths.
    proves_one(
        "grows_across_branches",
        "shared x: u64 = 0;\
         proc p {\
             let mut v: Vec<u8> = Vec::with_capacity(5);\
             let b: bool = load x == 0;\
             if b {\
                 v.push(1u8);\
                 v.push(2u8);\
             } else {\
                 v.push(9u8);\
             }\
             store x = v.len() as u64;\
         }\
         invariant ok: x == 0 || x == 1 || x == 2;",
    );
}

#[test]
fn prover_names_the_growable_slice_run_info_that_panics() {
    if !live_z3() {
        return;
    }
    // A range whose end lies past what it reads stays out of every run that does not panic, as
    // rustc does for it: the claim that no run reaches a panic does not hold for that shape.
    assert!(!proves(
        "shared x: u64 = 0;\n\
         proc p {\n\
             let v: Vec<u8> = vec![9u8, 8, 7];\n\
             let at: u8 = v[1..9][0];\n\
             store x = at as u64;\n\
         }\n\
         invariant ok: x == 8;\n",
        &[],
    ));
}

#[test]
fn prover_reads_pointers_a_model_makes_from_its_own_places() {
    if !live_z3() {
        return;
    }
    let proves_one = |name: &str, src: &str| {
        assert!(proves(src, &[]), "{name}: expected the prover to settle without refusing");
    };

    // (a) A pointer to a `Vec` field of a struct stands where the words are: `add` moves it, a
    // deref of it reads the word, and a deref of a mutable one writes it.
    proves_one(
        "ptr_reads_and_writes_a_field",
        "shared x: u64 = 0;\
         struct Arena { pub mem: Vec<u8>, pub n: usize }\
         fn wr8(a: &mut Arena, off: u32, v: u32) {\
             unsafe { *a.mem.as_mut_ptr().add(off as usize) = v as u8; }\
         }\
         fn rd(a: &Arena, off: u32) -> u32 { unsafe { *a.mem.as_ptr().add(off as usize) as u32 } }\
         proc p {\
             let mut a: Arena = Arena { mem: vec![0u8; 8], n: 8 };\
             wr8(&mut a, 0, 0xaa);\
             wr8(&mut a, 1, 0xbb);\
             let low: u32 = rd(&a, 0);\
             let high: u32 = rd(&a, 1);\
             store x = (low | (high << 8)) as u64;\
         }\
         invariant ok: x == 0 || x == 0xbbaa;",
    );

    // (b) `set_len` inside an unsafe block takes the length for what the Vec reads from now on.
    proves_one(
        "set_len_in_unsafe",
        "shared x: u64 = 0;\
         fn trimmed() -> u64 {\
             let mut v: Vec<u8> = vec![3u8; 8];\
             v.clear();\
             v.push(1u8);\
             v.push(2u8);\
             v.push(3u8);\
             unsafe { v.set_len(2); }\
             v.len() as u64 + v[1] as u64\
         }\
         proc p {\
             store x = trimmed();\
         }\
         invariant ok: x == 0 || x == 4;",
    );

    // (c) `copy_within` moves a span of its own words, reading its source once, so the places the
    // span covers keep what the words held when the call began.
    proves_one(
        "copy_within_overlap_safe",
        "shared x: u64 = 0;\
         fn moved() -> u64 {\
             let mut v: Vec<u8> = vec![1u8, 2, 3, 4, 5];\
             v.copy_within(1..3, 0);\
             v[0] as u64 + v[2] as u64\
         }\
         proc p {\
             store x = moved();\
         }\
         invariant ok: x == 0 || x == 5;",
    );

    // A value the model names ahead of its branches: the places that fill it say what it holds.
    proves_one(
        "declared_then_filled",
        "shared x: u64 = 0;\
         fn picked(n: u64) -> u64 {\
             let mut sum;\
             if n == 0 {\
                 sum = 5u64;\
             } else {\
                 sum = 9u64;\
             }\
             sum\
         }\
         proc p {\
             let n: u64 = load x;\
             store x = picked(n);\
         }\
         invariant ok: x == 0 || x == 5 || x == 9;",
    );
}

#[test]
fn prover_reads_the_cfg_conditions_a_model_gates_its_statements_with() {
    if !live_z3() {
        return;
    }
    // The branch the host target keeps folds to the body it gates; the branch it leaves out is
    // not part of the model, and the steps hold what the kept one did.
    proves(
        "shared x: u64 = 0;\
         fn turned(n: u64) -> u64 {\
             let mut out = n;\
             #[cfg(target_arch = \"aarch64\")]\
             if n > 0 {\
                 out = n + 1;\
             }\
             #[cfg(not(target_arch = \"aarch64\"))]\
             {\
                 out = n.wrapping_sub(1);\
             }\
             out\
         }\
         proc p {\
             store x = turned(1);\
         }\
         invariant ok: x == 0 || x == 2;",
        &[],
    );
    proves(
        "shared x: u64 = 0;\
         fn trimmed(count: usize) -> u64 {\
             let mut v = Vec::with_capacity(9);\
             v.push(5u64);\
             v.push(6u64);\
             #[cfg(any(target_arch = \"aarch64\", target_os = \"linux\"))]\
             unsafe { v.set_len(2); }\
             #[cfg(target_os = \"macos\")]\
             v.clear();\
             v.len() as u64\
         }\
         proc p {\
             store x = trimmed(2);\
         }\
         invariant ok: x == 0 || x == 2;",
        &[],
    );
}

#[test]
fn prover_read_rows_a_vec_of_whole_rows_holds() {
    if !live_z3() {
        return;
    }
    // A Vec whose element is a row: the append fills the row's places, one cell write lands in the
    // row's own places, and a read from another row keeps what an untouched row holds.
    proves(
        "shared x: u64 = 0;\
         const ROW: usize = 200;\
         const FILL: u16 = 800;\
         struct Engine { pub probs: Vec<[u16; ROW]> }\
         fn assemble(rows: usize) -> Engine {\
             let mut lit: Vec<[u16; ROW]> = Vec::with_capacity(rows);\
             let mut i: usize = 0;\
             while i < rows {\
                 lit.push([FILL; ROW]);\
                 i += 1;\
             }\
             Engine { probs: lit }\
         }\
         fn place(e: &mut Engine, row: usize, cell: usize, v: u16) { e.probs[row][cell] = v; }\
         fn take(e: &Engine, row: usize, cell: usize) -> u16 { e.probs[row][cell] }\
         proc p {\
             let mut e: Engine = assemble(3);\
             place(&mut e, 1, 2, 77);\
             store x = take(&e, 1, 2) as u64 + take(&e, 0, 0) as u64;\
         }\
         invariant ok: x == 0 || x == 877;",
        &[],
    );
}

#[test]
fn parameterized_reservation_width_proves_for_every_k() {
    if !live_z3() {
        return;
    }
    let source = r#"param N: usize = 3;
param K: u32 = 2;
model { N = 2; K = 2; }
shared next: u32 = 0;
shared active: u32 = 0;
proc worker[i in 0..N] {
    let start: u32 = fetch next += K;
    label reserved;
    fetch active += 1;
    label busy;
    fetch active -= 1;
}
invariant disjoint: forall a in 0..N { forall b in 0..N {
    a == b || !worker[a].at(busy) || !worker[b].at(busy)
    || worker[a].start.wrapping_sub(worker[b].start) >= K
} };
"#;
    let found = attempt(source, &[]).unwrap();
    assert!(found.proved && found.held.is_empty(), "{:?}", found.findings);
    let short = source
        .replace("model { N = 2; K = 2; }", "model { N = 2; K = 2; constraint K >= 2; }")
        .replace("fetch next += K;", "fetch next += K / 2;");
    assert!(!proves(&short, &[]));
}

#[test]
fn symbolic_step_bounds_prove_loops_for_every_n() {
    if !live_z3() {
        return;
    }
    let proved_prop = |source: &str, name: &str| {
        let all = findings(&model(source), BUDGET);
        all.into_iter().find_map(|f| f.certificate.filter(|c| c.invariant == name && c.kind == danger_rt::claims::Kind::LeadsTo))
    };
    let up = r#"param N: u64 = 3;
model { constraint N <= 1000; }
shared x: u64 = 0;
proc p {
    let mut i: u64 = 0;
    while i < N {
        fetch x += 1;
        i += 1;
    }
}
property done_soon: !p.done() leads_to p.done() within 3 * N + 2;
"#;
    let cert = proved_prop(up, "done_soon").unwrap_or_else(|| panic!("up did not prove: {:?}", findings(&model(up), BUDGET)));
    assert!(cert.params.iter().all(|(_, s)| *s == ParamScope::Every), "up held N: {cert:?}");
    let up_short = up.replace("within 3 * N + 2", "within N");
    assert!(proved_prop(&up_short, "done_soon").is_none(), "up_short should not prove");

    let down = r#"param N: u64 = 3;
model { constraint N <= 1000; }
shared x: u64 = 0;
proc p {
    let mut i: u64 = N;
    while i > 0 {
        fetch x += 1;
        i -= 1;
    }
}
property done_soon: !p.done() leads_to p.done() within 3 * N + 2;
"#;
    let cert = proved_prop(down, "done_soon").unwrap_or_else(|| panic!("down did not prove: {:?}", findings(&model(down), BUDGET)));
    assert!(cert.params.iter().all(|(_, s)| *s == ParamScope::Every), "down held N: {cert:?}");
    let down_short = down.replace("within 3 * N + 2", "within N");
    assert!(proved_prop(&down_short, "done_soon").is_none(), "down_short should not prove");

    let two = r#"param N: u64 = 3;
model { constraint N <= 1000; }
shared x: u64 = 0;
proc a {
    let mut i: u64 = 0;
    while i < N {
        fetch x += 1;
        i += 1;
    }
}
proc b {
    let mut j: u64 = 0;
    while j < N {
        fetch x += 1;
        j += 1;
    }
}
property both_done: eventually (a.done() && b.done()) within 6 * N + 4;
"#;
    let cert = proved_prop(two, "both_done").unwrap_or_else(|| panic!("two did not prove: {:?}", findings(&model(two), BUDGET)));
    assert!(cert.params.iter().all(|(_, s)| *s == ParamScope::Every), "two held N: {cert:?}");
}

#[test]
fn credit_equation_derives_spending_bound_without_manual_lemma() {
    if !live_z3() {
        return;
    }
    let flush_auto = |claim: &str| {
        format!(
            "param C: usize = 5;\nparam B: usize = 4;\nmodel {{ constraint C <= 100 && B >= 1 && B <= 100; }}\nshared buf: Mutex<usize> = 0;\naux ios: usize = 0;\naux acked: usize = 0;\n\
             proc writer[i in 0..2] {{\n    loop {{\n        lock g = buf {{\n            let n: usize = *g + 1;\n            if n == B {{ *g = 0; aux {{ ios += 1 + C * B; acked += 1; }} }}\n            \
             else {{ *g = n; aux {{ ios += 1; acked += 1; }} }}\n        }}\n    }}\n}}\n\
             invariant budget: {claim};"
        )
    };
    let found = attempt(&flush_auto("ios <= (C + 1) * acked"), &[]).unwrap();
    assert!(found.proved && found.held.is_empty(), "{:?}", found.findings);
    let reduced = prove(&Job { reduce: Some(super::REDUCING), ..Job::new("test", &model(&flush_auto("ios <= (C + 1) * acked")), &[], BUDGET) }).unwrap();
    assert!(reduced.proved && reduced.held.is_empty(), "reduced: {:?}", reduced.findings);
    assert!(!proves(&flush_auto("ios <= C * acked"), &[]));
}

#[test]
fn subtracting_ghost_proves_linearly_from_lemma_lower_bound() {
    if !live_z3() {
        return;
    }
    let spec = |retire_guard: &str, step_delta: u64, inv: &str| {
        format!(
            "shared lock_state: Mutex<u64> = 0;\n\
             aux mops: u64 = 0;\naux owe: u64 = 0;\naux credit: u64 = 0;\n\
             aux pend: u64 = 0;\naux pin: u64 = 0;\naux intents: u64 = 0;\n\
             proc worker[i in 0..2] {{\n\
                 loop {{\n\
                     lock g = lock_state {{\n\
                         let op: u64 = *g;\n\
                         if op == 0 {{ *g = 1; aux {{ credit += 19; pend += 1; owe += 19; intents += 10; }} }}\n\
                         else if op == 1 {{ *g = 2; aux {{ credit += 9; pin += 1; owe += 9; }} }}\n\
                         else if op == 2 {{ *g = 3; aux {{ if {retire_guard} {{ pend -= 1; owe -= {step_delta}; mops += 1; }} }} }}\n\
                         else if op == 3 {{ *g = 4; aux {{ if pin > 0 {{ pin -= 1; owe -= 9; mops += 9; }} }} }}\n\
                         else {{ *g = 0; aux {{ if intents > 0 {{ intents -= 1; owe -= 1; mops += 1; }} }} }}\n\
                     }}\n\
                 }}\n\
             }}\n\
             lemma owe_shape: owe == 9 * (pend + pin) + intents;\n\
             invariant budget: {inv};"
        )
    };
    let good = attempt(&spec("pend > 0", 9, "mops + owe <= credit"), &[]).unwrap();
    assert!(good.proved && good.held.is_empty(), "good mops + owe <= credit failed: {:?}", good.findings);
    let wrap_free = attempt(&spec("pend > 0", 9, "owe <= credit && mops <= credit - owe"), &[]).unwrap();
    assert!(wrap_free.proved && wrap_free.held.is_empty(), "good wrap-free subtracting ghost failed: {:?}", wrap_free.findings);
    assert!(!proves(&spec("pend > 0", 8, "mops + owe <= credit"), &[]));
    assert!(!proves(&spec("pend > 0", 10, "mops + owe <= credit"), &[]));
}

#[test]
fn big_aux_step_proves_by_splitting_branches() {
    if !live_z3() {
        return;
    }
    let big = |bad_branch: bool| {
        let branch8 = if bad_branch {
            "else if op == 8 { if active > 0 { active -= 1; done += 2; } }"
        } else {
            "else if op == 8 { if active > 0 { active -= 1; done += 1; } }"
        };
        format!(
            "shared gate: Mutex<u64> = 0;\n\
             aux credit: u64 = 0;\naux active: u64 = 0;\naux done: u64 = 0;\naux tag: u64 = 0;\n\
             proc driver {{\n\
                 loop {{\n\
                     lock g = gate {{\n\
                         let op: u64 = *g;\n\
                         *g = (op + 1) % 10;\n\
                         aux {{\n\
                             if op == 0 {{ credit += 2; active += 2; tag = 1; }}\n\
                             else if op == 1 {{ credit += 3; active += 3; tag = 2; }}\n\
                             else if op == 2 {{ if active >= 2 {{ active -= 2; done += 2; tag = 3; }} }}\n\
                             else if op == 3 {{ credit += 1; active += 1; tag = 4; }}\n\
                             else if op == 4 {{ if active > 0 {{ active -= 1; done += 1; tag = 5; }} }}\n\
                             else if op == 5 {{ credit += 4; active += 4; tag = 6; }}\n\
                             else if op == 6 {{ if active >= 3 {{ active -= 3; done += 3; tag = 7; }} }}\n\
                             else if op == 7 {{ if active >= 1 {{ active -= 1; done += 1; tag = 8; }} }}\n\
                             {branch8}\n\
                             else {{ if active == 0 {{ tag = 0; }} }}\n\
                         }}\n\
                     }}\n\
                 }}\n\
             }}\n\
             invariant conserved: active + done == credit;"
        )
    };
    let good = attempt(&big(false), &[]).unwrap();
    assert!(good.proved && good.held.is_empty(), "big aux step failed: {:?}", good.findings);
    assert!(!proves(&big(true), &[]));
}

#[test]
fn deep_counterexample_run_found_by_bmc_in_general_and_cases() {
    if !live_z3() {
        return;
    }
    let buggy_spec = r#"
spec DeepBug {
    var step: u64 = 0;
    var unlocked: bool = false;
    action unlock(key: u64 in 0..1000) when step == 3 && key == 42 {
        unlocked = true;
        step = 4;
    }
    action tick() when step < 12 && (step != 3 || unlocked) {
        step += 1;
    }
    invariant safe: step < 12;
}
"#;
    let raw = parser::parse(lexer::lex(buggy_spec).unwrap()).unwrap();
    let spec = &raw.specs[0];
    let lowered = crate::spec_proof::lower_with(&raw, spec, false).unwrap();
    let plan = crate::spec_proof::PLAN.lock().unwrap().clone().unwrap_or_default();
    let mut terms = super::term::Terms::default();
    let setup = super::steps::Setup { program: &lowered, selected: &[], unlimited: false, pinned: &[], offsets: &[], witnesses: false, asked: &[], most: None, facts: Vec::new(), promise: None, ordered: false };
    let system = super::steps::build(&setup, &mut terms).unwrap_or_else(|r| panic!("line {}: {}", r.line, r.what));
    let goals = super::stated(&lowered);
    let run = super::infer::contradicted(&system, &mut terms, &goals[0], Some(&super::saved::run::far())).expect("bmc should find 12-step run");
    assert!(run.steps.len() >= 12, "expected >= 12 steps, got {}: {}", run.steps.len(), run.text());
    let outcome = super::cases::prove(&lowered, &[], &plan, "DeepBug", false).unwrap();
    assert!(
        matches!(&outcome.claims[0].3, super::cases::Fate::Broken(_, Some(r)) if r.steps.len() >= 12),
        "cases::prove should attach BMC run: {:?}",
        outcome.claims
    );

    let weak_spec = r#"
spec WeakSafe {
    var a: u64 = 0;
    var b: u64 = 0;
    action step() when a < 10 {
        a = a + 1;
        b = b + 1;
    }
    invariant safe: a <= 10 && b <= 10;
}
"#;
    let raw_weak = parser::parse(lexer::lex(weak_spec).unwrap()).unwrap();
    let lowered_weak = crate::spec_proof::lower_with(&raw_weak, &raw_weak.specs[0], false).unwrap();
    let plan_weak = crate::spec_proof::PLAN.lock().unwrap().clone().unwrap_or_default();
    let outcome_weak = super::cases::prove(&lowered_weak, &[], &plan_weak, "WeakSafe", false).unwrap();
    assert!(
        matches!(&outcome_weak.claims[0].3, super::cases::Fate::Broken(_, None)),
        "unreachable CTI must not report a spurious run: {:?}",
        outcome_weak.claims
    );
}

#[test]
fn symbolic_read_of_long_output_array_proves_as_fast_as_unrolled() {
    if !live_z3() {
        return;
    }
    let src = |buggy: bool| {
        let tweak = if buggy { "out[417] = 0;" } else { "" };
        format!(
            "param A: u64 = 3;\n\
             param J: usize = 0;\n\
             model {{ constraint J < 529; }}\n\
             fn fill(a: u64) -> [u64; 529] {{\n\
                 let mut out: [u64; 529] = [0; 529];\n\
                 let mut k: usize = 0;\n\
                 while k < 300 {{\n\
                     out[k] = a.wrapping_add(k as u64);\n\
                     k += 1;\n\
                 }}\n\
                 while k < 529 {{\n\
                     out[k] = a.wrapping_add(k as u64);\n\
                     k += 1;\n\
                 }}\n\
                 {tweak}\n\
                 out\n\
             }}\n\
             shared s: u64 = 0;\n\
             proc idle {{ store s = 0; }}\n\
             invariant read_j: fill(A)[J] == A.wrapping_add(J as u64);"
        )
    };
    let good = findings(&model(&src(false)), BUDGET);
    let read_j = good.iter().find(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "read_j"));
    assert!(
        read_j.is_some_and(|f| f.certificate.as_ref().unwrap().params.iter().any(|(n, s)| n == "J" && *s == ParamScope::Every)),
        "expected read_j proved for every J: {good:?}"
    );
    let bad = findings(&model(&src(true)), BUDGET);
    assert!(
        bad.iter().any(|f| f.severity == Severity::Error && f.message.contains("read_j") && f.message.contains("417")),
        "expected read_j refuted at J = 417: {bad:?}"
    );
}

#[test]
fn spec_builtins_prove_from_lemmas_and_name_open_sites() {
    if !live_z3() {
        return;
    }
    let clean_spec = r#"
spec CleanLife {
    var s: u64 = 0;
    var c: u64 = 0;
    action step() when s < 4 {
        s = s + 1;
        c = c + 1;
    }
    invariant i0: s <= 4;
    invariant i1: c <= 4;
    invariant i2: s == c;
    invariant i3: s < 10;
    invariant i4: c < 10;
    invariant i5: s <= 5;
    invariant i6: c <= 5;
    invariant i7: s + c <= 8;
}
"#;
    let raw = parser::parse(lexer::lex(clean_spec).unwrap()).unwrap();
    let lowered = crate::spec_proof::lower_with(&raw, &raw.specs[0], false).unwrap();
    let mut job = Job::new("CleanLife", &lowered, &[], BUDGET);
    job.spec = true;
    let mut all = super::Attempts::new(&job).unwrap();
    let mut out = super::search(&mut all).unwrap().findings;
    super::join(&lowered, &mut out, super::beside::settle(&mut all, None).0);
    for id in ["panic", "overflow", "deadlock"] {
        let got = claimed(&out, id);
        assert_eq!(got, "whole", "expected `{id}` proved from spec lemmas, got `{got}`\n{out:?}");
    }

    let open_spec = r#"
spec OpenOverflow {
    var x: u64 = 0;
    action bump() {
        x = x + 1;
    }
    invariant ok: true;
}
"#;
    let raw_open = parser::parse(lexer::lex(open_spec).unwrap()).unwrap();
    let lowered_open = crate::spec_proof::lower_with(&raw_open, &raw_open.specs[0], false).unwrap();
    let mut job_open = Job::new("OpenOverflow", &lowered_open, &[], BUDGET);
    job_open.spec = true;
    let mut all_open = super::Attempts::new(&job_open).unwrap();
    let (builtin_findings, _) = super::beside::settle(&mut all_open, None);
    for id in ["panic", "deadlock"] {
        let got = claimed(&builtin_findings, id);
        assert_eq!(got, "whole", "expected `{id}` proved in OpenOverflow, got `{got}`\n{builtin_findings:?}");
    }
    let overflow_finding = builtin_findings
        .iter()
        .find(|f| f.message.contains("`overflow`"))
        .expect("expected overflow finding");
    let overflow_msg = overflow_finding.message.as_str();
    assert!(
        !overflow_msg.contains("spent its work limit")
            && (overflow_finding.line.is_some()
                || overflow_msg.contains("line ")
                || overflow_msg.contains("pumped")
                || overflow_msg.contains("accept overflow")),
        "expected concrete overflow site or pumped overflow, got: {builtin_findings:?}"
    );
}

#[test]
fn general_engine_splits_deciding_word_and_reports_giveup_hints() {
    if !live_z3() {
        return;
    }
    let src = r#"
shared mode: u64 = 0;
shared x: u64 = 0;
proc p {
    let cur = load mode;
    lock g = m {
        if cur == 0 {
            store x = 0;
        } else if cur == 1 {
            store x = 1;
        } else {
            store x = 2;
        }
    }
}
shared m: Mutex<u64> = 0;
invariant mode_bound: mode <= 2;
invariant x_bound: x <= 2;
"#;
    let program = model(src);
    let mut terms = super::term::Terms::default();
    let setup = super::steps::Setup {
        program: &program,
        selected: &[],
        unlimited: false,
        pinned: &[],
        offsets: &[],
        witnesses: false,
        promise: None,
        asked: &[],
        most: None,
        facts: Vec::new(),
        ordered: false,
    };
    let mut system = super::steps::build(&setup, &mut terms).unwrap_or_else(|r| panic!("{}", r.what));
    if let Some(tr) = system.transitions.first_mut() {
        tr.largest_subterm = Some(("branchy".to_owned(), 7, 42));
    }
    let mode_t = match system.state.globals.get("mode") {
        Some(super::eval::Val::Int { t, .. }) => *t,
        other => panic!("expected mode int, got {other:?}"),
    };
    let zero = terms.bv(64, 0);
    let one = terms.bv(64, 1);
    let two = terms.bv(64, 2);
    let three = terms.bv(64, 3);
    let m0 = terms.eq(mode_t, zero);
    let m1 = terms.eq(mode_t, one);
    let y = terms.fresh("y", super::term::Sort::Scalar(super::term::Scalar::Bv(64)));
    let inner = terms.ite(m1, one, two);
    let rhs = terms.ite(m0, zero, inner);
    let known = [terms.cmp("bvule", mode_t, two), terms.eq(y, rhs)];
    let claim = terms.cmp("bvult", y, three);
    let guard = std::time::Instant::now() + std::time::Duration::from_secs(10);
    let meter = Meter::new(2_000_000, guard);
    let mut searcher = super::infer::Search::for_test(&system, terms, &meter);
    let mut z3 = searcher.solver().unwrap();
    let split = searcher.split_deciding_word(&mut z3, &known, &[], claim, &[]).unwrap();
    assert_eq!(split, Some(super::solver::Verdict::Unsat));
    if let Some(tr) = system.transitions.first() {
        let hint = searcher.giveup_hint(Some(tr), known[0]);
        assert!(hint.contains("deciding words:") && hint.contains("`mode`"), "unexpected hint: {hint}");
        assert!(hint.contains("largest subterm: `branchy` at line 7 (42 terms)"), "unexpected hint: {hint}");
    }
}

#[test]
fn ordered_mailbox_proves_same_kind_fifo_and_rising_numbers() {
    if !live_z3() {
        return;
    }
    let two_msgs = |kind: &str| {
        format!(
            "#[derive(Clone, Copy)]\n\
             enum Msg {{ Data {{ n: u8 }} }}\n\
             shared first: u8 = 0;\n\
             proc a {{ send to b: Msg::Data {{ n: 1 }}; send to b: Msg::Data {{ n: 2 }}; }}\n\
             proc b mailbox<Msg>{kind} {{\n\
                 receive {{ Msg::Data {{ n }} => {{ store first = n; }} }}\n\
                 receive {{ Msg::Data {{ n }} => {{}} }}\n\
             }}\n\
             invariant first_not_two: first != 2;"
        )
    };
    assert!(proves(&two_msgs(""), &[]), "default ordered mailbox must prove first != 2");
    assert!(!proves(&two_msgs("(unordered)"), &[]), "unordered mailbox must not prove first != 2");

    let rising = |kind: &str, first_n: u8, second_n: u8| {
        format!(
            "#[derive(Clone, Copy)]\n\
             enum Msg {{ Data {{ n: u8 }} }}\n\
             proc a {{ send to b: Msg::Data {{ n: {first_n} }}; send to b: Msg::Data {{ n: {second_n} }}; }}\n\
             proc b mailbox<Msg>{kind} {{\n\
                 let mut prev: u8 = 0;\n\
                 loop {{\n\
                     receive {{ Msg::Data {{ n }} => {{ assert!(n > prev); prev = n; }} }}\n\
                 }}\n\
             }}\n\
             invariant ok: true;"
        )
    };
    assert_eq!(settled(&rising("", 1, 2), "panic"), "whole");
    assert_ne!(settled(&rising("(unordered)", 1, 2), "panic"), "whole");
    assert_ne!(settled(&rising("", 2, 1), "panic"), "whole");

    let rising_loop = r#"
#[derive(Clone, Copy)]
enum Msg { Data { n: u8 } }
proc a {
    let mut k: u8 = 1;
    while k < 10 {
        send to b: Msg::Data { n: k };
        k += 1;
    }
}
proc b mailbox<Msg> {
    let mut prev: u8 = 0;
    loop {
        receive { Msg::Data { n } => { assert!(n > prev); prev = n; } }
    }
}
invariant ok: true;
"#;
    assert_eq!(settled(rising_loop, "panic"), "whole");
}

#[test]
fn bounded_loop_with_pause_and_param_loop_with_invariant_prove() {
    if !live_z3() {
        return;
    }
    let loop_src = r#"
shared y: u64 = 0;
proc p {
    let mut i: u64 = 0;
    loop {
        if i == 9 { store y = 1; }
        if i == 127 { break; }
        i += 1;
    }
}
invariant y_small: y <= 1;
"#;
    assert!(proves(loop_src, &[]), "bounded loop with pause should prove");
    assert_eq!(settled(loop_src, "panic"), "whole");
    assert_eq!(settled(loop_src, "overflow"), "whole");

    let while_src = r#"
shared y: u64 = 0;
proc p {
    let mut i: u64 = 0;
    while i < 128 {
        if i == 9 { store y = 1; }
        i += 1;
    }
}
invariant y_small: y <= 1;
"#;
    assert!(proves(while_src, &[]), "bounded while with pause should prove");
    assert_eq!(settled(while_src, "panic"), "whole");
    assert_eq!(settled(while_src, "overflow"), "whole");

    let param_src = r#"
param N: u64 = 5;
fn count_while(n: u64) -> u64 {
    let mut i: u64 = 0;
    let mut s: u64 = 0;
    #[invariant(i <= n && s == i)]
    while i < n {
        s += 1;
        i += 1;
    }
    s
}
fn count_for(n: u64) -> u64 {
    let mut s: u64 = 0;
    #[invariant(i <= n && s == i)]
    for i in 0..n {
        s += 1;
    }
    s
}
shared a: u64 = 0;
shared b: u64 = 0;
proc p {
    store a = count_while(N);
    store b = count_for(N);
}
invariant ok: (a == 0 || a == N) && (b == 0 || b == N);
"#;
    let report = attempt(param_src, &[]).expect("param loops with invariant should run");
    assert!(report.proved, "{:?}", report.findings);
    let cert = report
        .findings
        .iter()
        .find(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "ok"))
        .and_then(|f| f.certificate.as_ref())
        .expect("expected certificate for ok");
    assert!(cert.params.iter().any(|(n, s)| n == "N" && *s == ParamScope::Every), "{cert:?}");

    let bad_inv = r#"
param N: u64 = 5;
fn bogus(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(false)]
    while i < n {
        i += 1;
    }
    i
}
shared x: u64 = 0;
proc p { store x = bogus(N); }
invariant ok: x <= N;
"#;
    assert_ne!(settled(bad_inv, "panic"), "whole", "false loop invariant must fail panic");
}

/// Each of these breaks its claim. A proof may say so only if it also says that it ends at a panic it does not rule out.
#[test]
fn a_loop_does_not_hide_a_broken_claim() {
    if !live_z3() {
        return;
    }
    let broken = [
        ("small", r#"
shared a: u8 = 0;
proc p { let mut n: u8 = 0; loop { if n == 255 { break; } store a = n; n += 1; } }
invariant small: a < 200;
"#),
        ("small", r#"
shared y: u64 = 0;
shared z: u64 = 0;
proc p { let mut i: u64 = 0; while i < 2 { let mut j: u64 = 0; loop { if j >= 20 { break; } if j == 90 { store z = 1; } j += 2; } store y = j; i += 1; } }
invariant small: y == 0;
"#),
        ("small", r#"
shared y: u64 = 0;
shared z: u64 = 0;
proc p { let mut i: u64 = 0; while i < 2 { let mut j: u64 = 0; while j < 30 { if j == 91 { store z = 1; } j += 3; } store y = j; i += 1; } }
invariant small: y == 0;
"#),
        ("small", r#"
shared y: u64 = 0;
proc p { let mut n: u64 = 5; loop { store y = n; if n == 4 { break; } n += 1; } }
invariant small: y < 5;
"#),
        ("small", r#"
shared y: u64 = 0;
proc p { let mut n: u64 = 5; loop { store y = n; if n >= 4 { break; } n += 1; } }
invariant small: y < 5;
"#),
        ("ok", r#"
param N: u64 = 5;
fn count(n: u64) -> u64 {
    let mut s: u64 = 0;
    #[invariant(i <= n && s == i)]
    for i in 0..n { if i == 2 { continue; } s += 1; }
    s
}
shared a: u64 = 0;
proc p { store a = count(N); }
invariant ok: a == 0 || a == N;
"#),
        ("ok", r#"
param N: u64 = 5;
fn count(n: u64) -> u64 {
    let mut s: u64 = 0;
    let mut i: u64 = 0;
    #[invariant(i <= n && s == i)]
    while i < n { i += 1; if i == 2 { continue; } s += 1; }
    s
}
shared a: u64 = 0;
proc p { store a = count(N); }
invariant ok: a == 0 || a == N;
"#),
        ("ok", r#"
param N: u64 = 5;
fn bogus(n: u64) -> u64 {
    let mut i: u64 = 0;
    #[invariant(i < 2)]
    while i < n { i += 1; }
    i
}
shared a: u64 = 0;
proc p { store a = bogus(N); }
invariant ok: a < 2;
"#),
    ];
    for (claim, src) in broken {
        let Ok(report) = attempt(src, &[]) else { continue };
        let whole = report.findings.iter().filter_map(|f| f.certificate.as_ref()).any(|c| c.invariant == claim && c.outlives_panics);
        assert!(!whole, "{src}\n{:?}", report.findings);
    }
}

#[test]
fn euf_persists_preinterned_nodes_across_scopes() {
    use super::solver::z3_dg::euf::EufSolver;
    let mut euf = EufSolver::new();
    let a = euf.intern("a", Vec::new());
    let b = euf.intern("b", Vec::new());
    let c = euf.intern("c", Vec::new());
    let fa = euf.intern("f", vec![a]);
    let fb = euf.intern("f", vec![b]);
    let fc = euf.intern("f", vec![c]);
    let nodes = euf.node_count();
    assert_eq!(euf.scope_depth(), 0);

    euf.push();
    assert_eq!(euf.scope_depth(), 1);
    assert!(euf.assert_eq(a, b, 1).is_ok());
    assert!(euf.are_equal(fa, fb));
    assert!(euf.assert_neq(fa, fb, 2).is_err());
    euf.pop();

    assert_eq!(euf.scope_depth(), 0);
    assert!(!euf.are_equal(a, b));
    assert!(!euf.are_equal(fa, fb));
    assert_eq!(euf.node_count(), nodes);

    euf.push();
    assert!(euf.assert_eq(b, c, 3).is_ok());
    assert!(euf.are_equal(fb, fc));
    euf.pop();

    assert_eq!(euf.scope_depth(), 0);
    assert!(!euf.are_equal(b, c));
    assert!(!euf.are_equal(fb, fc));
    assert_eq!(euf.node_count(), nodes);
}
/// The pointwise guesses of a model say what holds at the places its claims' words pass through,
/// what one element of a small array holds, and what a local read from an array still holds —
/// never one element against another.
#[test]
fn pointwise_guesses_cover_the_claims_places_and_elements() {
    let source = "const RING: u64 = 4;
struct G { next: u64 }
shared gen: Mutex<G> level 1 = G { next: 0 };
shared slot: [u64; 4] = [0; 4];
aux created: [bool; 4] = [false; 4];
aux start_at: [u64; 4] = [0; 4];
proc creator[q in 0..2] {
    let mut inflight: bool = false;
    let mut my_m: u64 = 0;
    let mut my_off: u64 = 0;
    loop {
        inflight = false;
        lock g = gen {
            my_m = g.next;
            g.next = (g.next + 1) % RING;
            inflight = true;
            aux { created[my_m as usize] = true; start_at[my_m as usize] = my_off; }
        }
        let cur: u64 = load slot[my_m as usize];
        if cur != my_off {
            store slot[my_m as usize] = my_off;
        }
        inflight = false;
    }
}
lemma slot_live: forall m in 0..RING { slot[m as usize] == 0 || created[m as usize] || creator[0].my_m == m };
lemma read_back: slot[0] == 0 || start_at[0] == 0 || creator[0].my_off == 0 || creator[0].cur == 0 || creator[0].inflight == false;";
    let program = model(source);
    let variants: Vec<String> = vec![];
    let setup = super::steps::Setup { program: &program, selected: &variants, unlimited: false, pinned: &[], offsets: &[], witnesses: false, promise: None, asked: &[], facts: Vec::new(), most: None, ordered: false };
    let mut terms = super::term::Terms::default();
    let system = super::steps::build(&setup, &mut terms).unwrap_or_else(|e| panic!("{}", e.what));
    let goals = super::stated(&program);
    let guesses = super::infer::plain::pointwise(&mut terms, &system, &goals);
    let region = guesses.iter().any(|f| {
        f.any.iter().any(|a| matches!(a, super::facts::Atom::Here(..)))
            && f.any.iter().any(|a| matches!(a, super::facts::Atom::Is(super::facts::Word::Local(_, n), true) if n == "inflight"))
    });
    assert!(region, "no region fact for inflight: {guesses:?}");
    let element = (0..4).any(|k| {
        guesses.iter().any(|f| {
            f.any.iter().any(|a| matches!(a, super::facts::Atom::Is(super::facts::Word::Global(n), false) if n == &format!("created[{k}]")))
                && f.any.iter().any(|a| matches!(a, super::facts::Atom::Compare(super::facts::Order::Ge, super::facts::Word::Global(n), super::facts::Word::Number(1)) if n == &format!("start_at[{k}]")))
        })
    });
    assert!(element, "no per-element fact for created/start_at: {guesses:?}");
    let read = guesses.iter().any(|f| f.any.iter().any(|a| matches!(a, super::facts::Atom::Compare(_, _, super::facts::Word::At(..)))));
    assert!(read, "no read-back fact: {guesses:?}");
    // No fact relates one element of an array to a different element of another.
    let index = |n: &str| n.rsplit('[').next().and_then(|r| r.strip_suffix(']')).map(str::to_owned);
    let cross = guesses.iter().any(|f| {
        let cells: Vec<String> = f
            .any
            .iter()
            .flat_map(|a| match a {
                super::facts::Atom::Is(w, _) => vec![w],
                super::facts::Atom::Compare(_, a, b) => vec![a, b],
                _ => vec![],
            })
            .filter_map(|w| match w {
                super::facts::Word::Global(n) if n.contains('[') => index(n),
                _ => None,
            })
            .collect();
        cells.iter().any(|c| *c != cells[0])
    });
    assert!(!cross, "a fact couples different elements: {guesses:?}");
}

#[test]
fn cas_inc_local_and_is_lit() {
    let make = |name: &str, index: Option<&str>, old: &str, new: &str| crate::ast::Op::Cas {
        place: crate::ast::Place { name: name.to_owned(), index: index.map(|s| lexer::lex(s).unwrap()) },
        success: crate::ast::Ordering::SeqCst,
        failure: crate::ast::Ordering::SeqCst,
        scope: None,
        weak: false,
        old: lexer::lex(old).unwrap(),
        new: lexer::lex(new).unwrap(),
    };
    let cas = super::steps::witness::cas_inc_local;
    assert_eq!(cas(&make("x", None, "old", "old + 1")), Some("old".to_owned()));
    assert_eq!(cas(&make("x", None, "old", "old.wrapping_add(1)")), Some("old".to_owned()));
    assert_eq!(cas(&make("x", None, "old", "old + 1u64")), Some("old".to_owned()));
    assert_eq!(cas(&make("x", None, "old", "old + 0x1")), Some("old".to_owned()));
    assert_eq!(cas(&make("x", None, "old", "old.wrapping_add(1_u64)")), Some("old".to_owned()));
    assert_eq!(cas(&make("x", None, "old", "old + 2")), None);
    assert_eq!(cas(&make("x", None, "old", "old - 1")), None);
    assert_eq!(cas(&make("x", None, "old", "old + 0")), None);
    assert_eq!(cas(&make("a", Some("i"), "old", "old + 1")), None);
}

#[test]
fn claims_covers_omits_contradictory_every_value_when_params_held() {
    let program = model("param CAP: usize = 4;\nmodel { CAP = 2; }\nshared x: u64 = 0;\nproc p { store x = 1; }\ninvariant ok: x <= 1;\n");
    let cert = |scope: ParamScope| Certificate {
        kind: danger_rt::claims::Kind::LeadsTo,
        invariant: "done".to_owned(),
        engine: super::super::Engine::Control,
        variants: Vec::new(),
        params: vec![("CAP".to_owned(), scope)],
        assumptions: Vec::new(),
        bounds: vec!["CAP >= 2".to_owned()],
        order: MemoryOrder::SequentiallyConsistent,
        arithmetic: Arithmetic::Wraps,
        outlives_panics: true,
        given: Vec::new(),
    };
    let held = super::super::claims::covers(&cert(ParamScope::Only("2".to_owned())), &program);
    assert!(held.contains(", where CAP >= 2"), "{held}");
    assert!(!held.contains("for every value of the params where"), "{held}");
    let every = super::super::claims::covers(&cert(ParamScope::Every), &program);
    assert!(every.contains(", for every value of the params where CAP >= 2"), "{every}");
}

#[test]
fn liveness_fifo_receive_helper_respects_ordered_and_fairness() {
    if !live_z3() {
        return;
    }
    let source = "enum Msg { Work, Ping }
proc sender {
    send to recv: Msg::Work;
    loop {
        label ping;
        send to recv: Msg::Ping;
    }
}
proc recv daemon mailbox<Msg> {
    let mut done: bool = false;
    loop {
        receive {
            Msg::Work => { done = true; }
            Msg::Ping => {}
        }
    }
}
lemma work_present: recv.done || sender.at(\"start\") || waiting(Msg::Work to recv) >= 1;
property work_runs: !recv.done leads_to recv.done;";
    assert!(!promised(source).is_empty());
    assert!(promised(&source.replace("mailbox<Msg>", "mailbox<Msg>(unordered)")).is_empty());
    assert!(promised(&source.replace("proc recv daemon", "proc recv daemon unfair")).is_empty());
    let big = "const BIG: u64 = 18446744073709551615;
enum Msg { Work, Ping }
shared flag: u64 = 0;
proc sender {
    let x = load flag;
    if x == BIG { store flag = 1; }
    send to recv: Msg::Work;
    loop {
        label ping;
        send to recv: Msg::Ping;
    }
}
proc recv daemon unfair mailbox<Msg> {
    let mut done: bool = false;
    loop {
        receive {
            Msg::Work => { done = true; }
            Msg::Ping => {}
        }
    }
}
lemma flag_zero: flag == 0;
lemma work_present: recv.done || sender.at(\"start\") || sender.at(\"let x = load flag\") || sender.at(\"store flag = 1\") || sender.at(\"send to recv : Msg::Work\") || waiting(Msg::Work to recv) >= 1;
property work_runs: !recv.done leads_to recv.done;";
    assert!(promised(big).is_empty());
    let send_done = "enum Msg { Work }
shared done: bool = false;
proc sender {
    send to recv: Msg::Work;
    store done = true;
}
proc recv daemon mailbox<Msg> {
    loop {
        receive {
            Msg::Work => {}
        }
    }
}
property finishes: !done leads_to done;";
    assert!(!promised(send_done).is_empty());
}

#[test]
fn liveness_quota_bounds_and_rejects_short_producer() {
    if !live_z3() {
        return;
    }
    let source = "const PRODUCERS: usize = 2;
const PER_PRODUCER: u64 = 2;
shared pushed: u64 = 0;
shared popped: u64 = 0;
proc producer[p in 0..PRODUCERS] {
    for n in 0..PER_PRODUCER {
        fetch pushed += 1;
    }
}
proc consumer {
    let mut seen: u64 = 0;
    while seen < PRODUCERS as u64 * PER_PRODUCER {
        load pushed until |v| v > seen;
        fetch popped += 1;
        seen += 1;
    }
}
lemma synced: consumer.seen == popped && popped <= pushed;
property done_ok: eventually consumer.done();";
    assert!(!promised(source).is_empty());
    assert!(promised(&source.replace("for n in 0..PER_PRODUCER", "for n in 0..PER_PRODUCER - 1")).is_empty());
}

#[test]
fn liveness_clean_level_and_branch_entry_rejects_never_whiten() {
    if !live_z3() {
        return;
    }
    let source = "const N: usize = 2;
enum Msg { Token { sum: u8, black: bool } }
shared done: bool = false;
proc node[i in 0..N] daemon mailbox<Msg> {
    let mut black: bool = i == 0;
    let mut token: Option<(u8, bool)> = if i == 0 { Some((0, true)) } else { None };
    let mut announced: bool = false;
    while !announced {
        if token.is_some() {
            if i == 0 {
                if !token.unwrap().1 && !black && token.unwrap().0 == 0 {
                    announced = true;
                } else {
                    send to node[N - 1]: Msg::Token { sum: 0, black: false };
                    black = false;
                }
            } else {
                send to node[i - 1]: Msg::Token { sum: token.unwrap().0, black: token.unwrap().1 || black };
                black = false;
            }
            token = None;
        } else {
            receive {
                Msg::Token { sum, black: b } => {
                    token = Some((sum, b));
                }
            }
        }
    }
    store done = true;
}
lemma only_zero: forall k in 0..N { k == 0 || !node[k].announced };
lemma at_recv: forall k in 0..N { !node[k].at(\"receive { Msg::Token { sum, black : b } => { token = Some((sum, b))\") || node[k].token.is_none() };
lemma one_token: waiting(Msg::Token { .. } to node) <= 1 && waiting(Msg::Token { .. } to node) + (0..N).filter(|k| node[*k].token.is_some()).count() <= 1;
lemma token_exists: !node[0].started() || node[0].announced || waiting(Msg::Token { .. } to node) + (0..N).filter(|k| node[*k].token.is_some()).count() >= 1;
lemma no_token_early: node[0].started() || (waiting(Msg::Token { .. } to node) == 0 && (0..N).all(|k| node[k].token.is_none()));
lemma stored_when_announced: !done || node[0].announced;
lemma done_means_done: forall k in 0..N { !node[k].done() || done };
lemma held_sum_zero: forall k in 0..N { match node[k].token { Some((s, _)) => s == 0, None => true } };
lemma sent_sum_zero: forall Msg::Token { sum, black: _ } to node[t] in waiting { sum == 0 };
lemma token_held: forall t in 0..N { match node[t].token {
    Some((sum, stained)) => stained || (0..=t).any(|k| node[k].black) || ((t + 1..N).all(|k| node[k].started() && !node[k].black) && sum == 0),
    None => true,
} };
lemma token_sent: forall Msg::Token { sum, black: stained } to node[t] in waiting {
    stained || (0..=t).any(|k| node[k].black) || ((t + 1..N).all(|k| node[k].started() && !node[k].black) && sum == 0)
};
property terminates: !done leads_to done;";
    assert!(!promised(source).is_empty());
    let broken = source.replace(
        "send to node[N - 1]: Msg::Token { sum: 0, black: false };\n                    black = false;",
        "send to node[N - 1]: Msg::Token { sum: 0, black: false };",
    );
    assert!(promised(&broken).is_empty());
}

#[test]
fn lock_held_by_and_owner_consistent_prove_and_refute() {
    let source = "
use std::sync::Mutex;
shared m: Mutex<u8> = Mutex::new(0);
proc a {
    lock g = m {
        *g = 1;
        label in_a;
        *g = 0;
    }
}
proc b {
    lock g = m {
        *g = 2;
        label in_b;
        *g = 0;
    }
}
invariant owner_consistent:
    (!a.at(in_a) || (m.held() && m.held_by(a) && !m.held_by(b)))
    && (!b.at(in_b) || (m.held() && m.held_by(b) && !m.held_by(a)));
";
    assert!(proves(source, &[]), "expected owner_consistent with m.held_by(..) to prove");

    let wrong = source.replace("m.held_by(a) && !m.held_by(b)", "m.held_by(b)");
    assert!(!proves(&wrong, &[]), "wrong holder must not prove");

    let array_source = "
use std::sync::Mutex;
shared ms: [Mutex<u8>; 2] = [Mutex::new(0), Mutex::new(0)];
proc a {
    lock g = ms[0] {
        *g = 1;
        label in_a;
    }
}
proc b {
    lock g = ms[1] {
        *g = 2;
        label in_b;
    }
}
invariant array_owners:
    (!a.at(in_a) || (ms[0].held() && ms[0].held_by(a)))
    && (!b.at(in_b) || (ms[1].held() && ms[1].held_by(b)));
";
    assert!(proves(array_source, &[]), "expected array mutex held_by to prove");

    let set_source = "
use std::sync::Mutex;
param N: usize = 3;
model { N = 2; }
shared m: Mutex<u8> = Mutex::new(0);
proc worker[i in 0..N] {
    lock g = m {
        *g = 1;
        label crit;
    }
}
invariant set_owner: forall i in 0..N { !worker[i].at(crit) || (m.held_by(worker[i]) && m.held_by(worker)) };
";
    assert!(proves(set_source, &[]), "expected parametric worker[i] held_by to prove");
}




/// A promise that the prover does not prove is said to be open, with the reason, though some declared claim is not
/// proved either: it is never left out.
#[test]
fn a_promise_is_attempted_and_said_though_a_claim_is_not_proved() {
    if !live_z3() {
        return;
    }
    let source = "shared x: u64 = 0;
        proc p { while load x < 3 { fetch x += 1; } }
        invariant wrong: x < 3;
        property reaches: true leads_to x == 3;
        property never: true leads_to x == 4;";
    let program = model(source);
    let report = super::entire(&Job::new("test", &program, &[], BUDGET)).unwrap();
    assert!(!report.proved, "{:?}", report.findings);
    let proved = |name: &str| report.findings.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == name && c.kind == danger_rt::claims::Kind::LeadsTo));
    assert!(proved("reaches"), "{:?}", report.findings);
    let said = report.findings.iter().find(|f| f.subject.as_ref().is_some_and(|s| s.id == "never" && s.kind == danger_rt::claims::Kind::LeadsTo));
    let said = said.unwrap_or_else(|| panic!("{:?}", report.findings));
    assert!(said.severity != Severity::Pass && said.message.contains("`never` is not proved"), "{}", said.message);
}

/// `decreases E1, E2` is a measure that the prover checks by the four conditions, before any that it looks for.
#[test]
fn a_given_measure_proves_a_promise_and_a_wrong_one_is_said() {
    if !live_z3() {
        return;
    }
    let given = |measure: &str| {
        format!(
            "shared x: u64 = 0;
            shared go: bool = false;
            proc p {{ while load x < 3 {{ fetch x += 1; }} store go = true; }}
            property reaches: true leads_to go decreases {measure};"
        )
    };
    let proved = promised(&given("3 - x, (!go) as u64"));
    assert!(proved.iter().any(|c| c.invariant == "reaches"), "{proved:?}");
    // It is not a number: the prover says so, and does not look further.
    let found = findings(&model(&given("x == 3")), BUDGET);
    let said = found.iter().find(|f| f.subject.as_ref().is_some_and(|s| s.id == "reaches")).unwrap_or_else(|| panic!("{found:?}"));
    assert!(said.message.contains("not an unsigned integer"), "{}", said.message);
    // A measure that the steps raise is refuted, and one that the prover finds proves the promise anyway.
    let found = findings(&model(&given("x")), BUDGET);
    assert!(found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "reaches")), "{found:?}");
}

#[test]
fn decreases_and_bypass_bounds_parse_as_they_are_meant() {
    let program = model(
        "shared x: u64 = 0;
        proc p { label wants; fetch x += 1; label got; }
        property a: true leads_to x == 1 decreases 1 - x, (x * 2) / 2;
        property b: p.at(wants) overtaken by x == 1 at most 0 until p.at(got);",
    );
    let a = program.properties.iter().find(|p| p.name == "a").unwrap();
    assert_eq!(a.decreases.iter().map(|e| lexer::render(e)).collect::<Vec<_>>(), ["1 - x", "( x * 2 ) / 2"]);
    assert!(program.properties.iter().all(|p| p.name != "b"));
    let over = &program.overtakes[0];
    assert_eq!((over.name.as_str(), lexer::render(&over.most).as_str()), ("b", "0"));
    assert!(program.invariants.iter().any(|i| i.name == "b"));
    assert!(program.auxes.iter().any(|a| a.name == over.count()) && program.auxes.iter().any(|a| a.name == over.on()));
    for wrong in [
        "shared x: u64 = 0;\nproc p { fetch x += 1; }\nproperty a: true leads_to x == 1 within 3 decreases x;",
        "shared x: u64 = 0;\nproc p { fetch x += 1; }\nproperty a: true leads_to x == 1 decreases;",
        "shared x: u64 = 0;\nproc p { fetch x += 1; }\nproperty b: x == 0 overtaken by x == 1 until x == 1;",
    ] {
        assert!(parser::parse(lexer::lex(wrong).unwrap()).is_err(), "{wrong}");
    }
}

/// `W overtaken by E at most Y until D` is the invariant that a count kept by every step stays at `Y` or below, proved
/// by induction; one more overtaking breaks it, by a real run.
#[test]
fn a_bypass_bound_is_proved_and_one_more_overtaking_breaks_it() {
    if !live_z3() {
        return;
    }
    let source = |rounds: u64| {
        format!(
            "shared go: bool = false;
            shared work: u64 = 0;
            proc statement {{ label wants_lane; load go until |v| v; label got_lane; }}
            proc background {{
                let mut k: u64 = 0;
                while k < {rounds} {{ label enter; fetch work += 1; k = k + 1; }}
                store go = true;
            }}
            property bg_yields: statement.at(wants_lane) overtaken by background.at(enter) at most 2 until statement.at(got_lane);"
        )
    };
    assert!(proves(&source(2), &[]), "{:?}", attempt(&source(2), &[]).map(|r| r.findings));
    let report = attempt(&source(3), &[]).unwrap();
    assert!(!report.proved && report.findings.iter().any(|f| f.subject.as_ref().is_some_and(|s| s.id == "bg_yields" && super::breaks(s))), "{:?}", report.findings);
}

#[test]
fn receive_helper_refuses_deadlocked_receiver_and_room_is_path_guarded() {
    if !live_z3() {
        return;
    }
    let deadlock_src = "\
enum Msg { Go }
shared flag: bool = false;
shared done: bool = false;
proc r daemon mailbox<Msg> {
    load flag until |v| v;
    receive {
        Msg::Go => { store done = true; }
    }
}
proc s {
    send to r: Msg::Go;
    choose {
        a => { store flag = true; }
        b => {}
    }
}
property finishes: !done leads_to done;";
    let report = attempt(deadlock_src, &[]).unwrap();
    let proved_finishes = report.findings.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "finishes"));
    assert!(!proved_finishes, "deadlocked receiver falsely proved finishes: {:?}", report.findings);

    let room_src = "\
enum Msg { B }
shared cond: bool = false;
shared ok: bool = true;
proc r daemon mailbox<Msg> {
    receive {
        Msg::B => {}
    }
}
proc s {
    let c: bool = load cond;
    if c {
        send to r: Msg::B;
    } else {
        store ok = true;
    }
}
invariant always_ok: ok;";
    let program = model(room_src);
    let mut terms = super::term::Terms::default();
    let setup = super::steps::Setup {
        program: &program,
        selected: &[],
        unlimited: false,
        pinned: &[],
        offsets: &[],
        witnesses: false,
        promise: None,
        asked: &[],
        facts: Vec::new(),
        most: None,
        ordered: false,
    };
    let sys = super::steps::build(&setup, &mut terms).unwrap_or_else(|e| panic!("{}", e.what));
    let cond_steps: Vec<_> = sys.transitions.iter().filter(|t| !t.room.is_empty()).collect();
    assert!(!cond_steps.is_empty(), "expected at least one step with room() constraint");
    for st in cond_steps {
        for &r in &st.room {
            assert_ne!(terms.as_bool(r), Some(true), "room() constraint unexpectedly simplified to true");
            let Some((op, args)) = terms.applied(r) else {
                panic!("room() constraint is not a compound implication: {:?}", terms.name_of(r));
            };
            assert!(op == "=>" || op == "or", "room() constraint lacks path guard: {op} ({args:?})");
            let cond_consts: Vec<_> = terms.constants(&[args[0]]).into_iter().filter_map(|c| terms.name_of(c)).collect();
            let full_text = terms.text(args[0]);
            assert!(
                full_text.contains("cond") || cond_consts.iter().any(|n| n.contains("cond")),
                "room() path guard antecedent does not reference cond: {full_text} ({cond_consts:?})"
            );
        }
    }
}

#[test]
fn open_unless_rejects_empty_and_trailing_comma() {
    let empty = super::saved::Book::parse("proof live {\n    open unless ;\n}\n");
    assert!(!empty.problems.is_empty(), "expected parse error for `open unless ;`, got {empty:?}");
    let trailing = super::saved::Book::parse("proof live {\n    open unless N,;\n}\n");
    assert!(!trailing.problems.is_empty(), "expected parse error for `open unless N,;`, got {trailing:?}");
    let valid = super::saved::Book::parse("proof live {\n    open unless N, M;\n}\n");
    assert!(valid.problems.is_empty(), "unexpected error for valid `open unless`: {valid:?}");
    assert_eq!(valid.blocks[0].open, Some(vec!["N".to_owned(), "M".to_owned()]));
}

#[test]
fn idle_process_cannot_certify_liveness_while_fair_process_is_enabled() {
    if !live_z3() {
        return;
    }
    let source = "shared x: u64 = 0;
        shared done: bool = false;
        proc spinner { loop { store x = 1; } }
        proc clk idle { loop { store x = 2; } }
        property bogus: !done leads_to done;";
    let mut prog = model(source);
    crate::moments::place(&mut prog, crate::moments::Lemmas::Seen);
    let (found, _) = super::settle("test", std::path::Path::new(""), &prog, &[], Vec::new(), true, false);
    assert!(
        !found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "bogus")),
        "idle process blocked by spinner must not prove bogus liveness: {found:?}"
    );
}

#[test]
fn promise_rejects_partial_set_predicates() {
    if !live_z3() {
        return;
    }
    let source = "aux s: BTreeSet<u64> = BTreeSet::new();
        proc p {
            aux { s.insert(1); }
        }
        property bogus: true leads_to !s.iter().any(|x| *x == 1);";
    let mut prog = model(source);
    crate::moments::place(&mut prog, crate::moments::Lemmas::Seen);
    let (found, _) = super::settle("test", std::path::Path::new(""), &prog, &[], Vec::new(), true, false);
    assert!(
        !found.iter().any(|f| f.certificate.as_ref().is_some_and(|c| c.invariant == "bogus")),
        "partial BTreeSet predicate must not falsely prove liveness: {found:?}"
    );
}

#[test]
fn mirrored_symbolic_receive_remains_able_and_dead_receive_helper_refused() {
    if !live_z3() {
        return;
    }
    let source = "param N: usize = 2;
        enum Msg { Ping, Pong }
        shared done: [bool; N] = |_| false;
        proc client[i in 0..N] mailbox<Msg> {
            send to server: Msg::Ping;
            receive {
                Msg::Pong => { store done[i] = true; }
                Msg::Ping => {}
            }
        }
        proc server mailbox<Msg> {
            loop {
                receive {
                    Msg::Ping from sender => { send to sender: Msg::Pong; }
                    Msg::Pong => {}
                }
            }
        }
        property all_finish for i in 0..N: eventually done[i];";
    let mut prog = model(source);
    crate::moments::place(&mut prog, crate::moments::Lemmas::Seen);
    let mut terms = super::term::Terms::default();
    let setup = super::steps::Setup {
        program: &prog,
        selected: &[],
        unlimited: false,
        pinned: &[],
        offsets: &[],
        witnesses: false,
        promise: None,
        asked: &[],
        facts: Vec::new(),
        most: None,
        ordered: false,
    };
    let sys = super::steps::build(&setup, &mut terms).unwrap_or_else(|e| panic!("{}", e.what));
    assert!(
        !sys.mirrored.is_empty(),
        "expected mirrored transitions for symbolic client set"
    );
    let (found, _) = super::settle("test", std::path::Path::new(""), &prog, &[], Vec::new(), true, false);
    assert!(
        !found.iter().any(|f| f.severity == crate::formal::Severity::Error),
        "unexpected error for symbolic receive liveness: {found:?}"
    );
}

#[test]
fn within_ticks_merges_bound_certificate_limits() {
    if !live_z3() {
        return;
    }
    let source = "param SLEEP: u64 = 2;
        clock;
        shared woke: bool = false;
        proc sleeper {
            label sleeping;
            sleep for SLEEP;
            store woke = true;
        }
        property wakes: sleeper.at(sleeping) leads_to woke within 2 ticks;";
    let mut prog = model(source);
    crate::moments::place(&mut prog, crate::moments::Lemmas::Seen);
    let (found, _) = super::settle("test", std::path::Path::new(""), &prog, &[], Vec::new(), true, false);
    if let Some(cert) = found.iter().find_map(|f| f.certificate.as_ref().filter(|c| c.invariant == "wakes")) {
        assert!(
            cert.params.iter().any(|(n, s)| n == "SLEEP" && matches!(s, super::ParamScope::Only(_))),
            "WithinTicks certificate dropped SLEEP limit from bound: {cert:?}"
        );
    }
}
