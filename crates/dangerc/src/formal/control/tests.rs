use super::super::{live_z3, Arithmetic, Certificate, MemoryOrder, ParamScope, Severity};
use super::{alone, prove, Job, Report, BUDGET};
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
    let _alone = alone();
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
    assert_eq!((kept.params, kept.assumptions.len()), (vec![("N".to_owned(), ParamScope::Every)], 1));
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
    let queue = include_str!("../../../../../examples/mpmc_queue.dg");
    let kept = proof(queue);
    let scope = |name: &str| kept.params.iter().find(|p| p.0 == name).map(|p| p.1.clone());
    assert_eq!(scope("PRODUCERS"), Some(ParamScope::Every));
    assert_eq!(scope("PER_PRODUCER"), Some(ParamScope::Every));
    assert_ne!(scope("CAP"), Some(ParamScope::Every));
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
            let Verdict::Violates(name) = &expected.verdict else { continue };
            let program = model(source);
            if !program.invariants.iter().any(|i| i.name == *name) {
                continue;
            }
            tried += 1;
            let _alone = alone();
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
    assert_eq!(bounded.assumptions.len(), 1);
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
    refused("proc b { send to a: 1u8; }\nproc a mailbox<u8> { receive { x => {} } }\nshared n: u8 = 0;\ninvariant i: n == 0;", 2, "mailbox");
    refused("shared n: u64 = 0;\nproc p {\nlet v = load n;\nlet w: u32 = v.leading_zeros();\nif w == 3 { store n = 1; }\n}\ninvariant i: n <= 1;", 4, "leading_zeros");
    refused("param N: usize = 9;\nshared n: u8 = 0;\nproc p[i in 0..N] { store n = 1; label at; }\ninvariant i: forall a in 0..N { forall b in 0..N { forall c in 0..N { p[a].at(at) || p[b].at(at) || p[c].at(at) || n <= 1 } } };", 4, "more than two processes");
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
    refused(&format!("{program}invariant bits: (if b {{ 1 }} else {{ 200 }}) + 100 > a;"), 4, "integer type is not written");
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
        let _alone = alone();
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
    let _alone = super::alone();
    super::BLIND.store(true, std::sync::atomic::Ordering::Relaxed);
    let few = ["x.wrapping_sub(y) <= N as u64", "x == y || x <= y.wrapping_add(N as u64)"].map(|claim| {
        let program = crate::parser::parse(crate::lexer::lex(&source(claim)).unwrap()).unwrap();
        let texts: Vec<String> = [claim.to_owned()].into_iter().chain(facts.iter().cloned()).collect();
        super::covers(&program, 200_000_000, &texts, true).and_then(|proved| proved[0])
    });
    super::BLIND.store(false, std::sync::atomic::Ordering::Relaxed);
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
    let _alone = super::alone();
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
    let _alone = super::alone();
    let report = prove(&Job::new("test", &program, &[], 8_000_000)).unwrap();
    let verdict = |name: &str| report.findings.iter().find(|f| f.message.contains(&format!("`{name}`"))).map(|f| f.severity);
    let (pass, error) = (Some(Severity::Pass), Some(Severity::Error));
    assert_eq!([verdict("low"), verdict("hard"), verdict("up")], [pass, error, pass], "{:?}", report.findings);
    assert!(!report.proved);
}
