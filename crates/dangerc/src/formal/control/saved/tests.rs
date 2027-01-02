use super::super::super::live_z3;
use super::super::facts::{Atom, Fact as Clause, Order, Who, Word};
use super::super::steps::{build, Setup};
use super::super::term::Terms;
use super::super::{prove, Effort, Fate, Job, Report, BUDGET, REDUCING};
use super::*;
use crate::ast::{Only, Program};

fn model(source: &str) -> Program {
    let program = crate::parser::parse(lex(source).unwrap()).unwrap();
    let mut program = program.for_build(Only::Model);
    program.apply_model(None).unwrap();
    program
}

fn facts(texts: &[&str]) -> Seeds {
    let mut seeds = Seeds::default();
    seeds.add(&texts.iter().map(|t| Fact::parse(t).unwrap_or_else(|e| panic!("{t}: {e}"))).collect::<Vec<_>>());
    seeds
}

/// Checks the claims of `source` with `texts` alone.
fn given(source: &str, seeds: &Seeds) -> Result<Report, String> {
    let program = model(source);
    let job = Job { seeds: Some(seeds), search: Effort::None, ..Job::new("test", &program, &[], BUDGET) };
    prove(&job).map_err(|halt| halt.to_string())
}

fn fates(source: &str, texts: &[&str]) -> Vec<&'static str> {
    let report = given(source, &facts(texts)).unwrap();
    let name = |fate: &Fate| match fate {
        Fate::Proved { .. } => "proved",
        Fate::Failed { .. } => "failed",
        Fate::Refused(_) => "refused",
    };
    report.fates.iter().map(|(_, f)| name(f)).collect()
}

const TWICE: &str = "shared n: u32 = 0; proc p[i in 0..2] { fetch n += 1; label up; }";

#[test]
fn a_book_reads_back_as_it_was_written() {
    let text = "proof [slow, bug] one { hold CAP; given overflow; fact x<=1; fact forall a in 0..N{!(w[a].at( \"store x = \\\"1\\\"\" ,2)||w[a].done())||s[a as usize].wrapping_sub(1)==-1}; }
        proof two { }
        proof deadlock { open unless CAP,N; }
        proof leak { open; }";
    let book = Book::parse(text);
    assert!(book.problems.is_empty(), "{:?}", book.problems);
    assert_eq!((book.blocks[0].variants.clone(), book.blocks[0].held.clone()), (vec!["bug".into(), "slow".into()], vec!["CAP".into()]));
    assert_eq!(book.blocks[0].given, ["overflow"]);
    let out = book.text(Path::new("dir/lock.dg"));
    assert_eq!(Book::parse(&out).text(Path::new("lock.dg")), out);
    assert!(out.contains("    fact x <= 1;\n"), "{out}");
    let open = |claim: &str| book.blocks.iter().find(|b| b.claim == claim).unwrap().open.clone();
    assert_eq!((open("one"), open("leak"), open("deadlock")), (None, Some(vec![]), Some(vec!["CAP".into(), "N".into()])));
    assert!(out.contains("    open unless CAP, N;\n") && Book::parse("proof a { open unless CAP N; }").problems.len() == 1, "{out}");
    assert!(book.select(&["bug".into()]).is_none());
    assert!(book.select(&["bug".into(), "slow".into()]).is_some());
    assert!(book.select(&[]).is_some_and(|s| s.facts.is_empty()), "a claim without facts still needs no search");
}

/// A clause over two processes and one array cell is the widest shape that the search guesses.
/// Each question starts from what another one needed, and the answers are the same.
#[test]
fn a_wrong_trail_proves_nothing_and_hides_nothing() {
    if !live_z3() {
        return;
    }
    let book = Book::parse(include_str!("../../../../../../examples/two_phase_commit.proof"));
    assert!(book.problems.is_empty() && book.trail.len() > 9, "{:?}", book.problems);
    let wrong: trail::Trail = book.trail.keys().copied().zip(book.trail.values().cycle().skip(5).cloned()).collect();
    assert_ne!(wrong, book.trail);
    trail::follow(&wrong);
    let program = model(include_str!("../../../../../../examples/two_phase_commit.dg"));
    let seeds = book.select(&[]).unwrap();
    let proves = |variants: &[String], most: u64| prove(&Job { seeds: Some(&seeds), search: Effort::None, ..Job::new("test", &program, variants, most) }).is_ok_and(|r| r.proved);
    assert!(proves(&[], BUDGET));
    assert!(!proves(&["eager".to_owned()], BUDGET / 10));
}

#[test]
fn a_file_grants_what_every_proof_of_it_is_given() {
    use crate::formal::control::eval::Kind::{Ghost, Overflow, Panic, Unread};
    let granted = |text: &str| Book::parse(text).granted(&[]);
    assert_eq!(granted("proof a { given overflow; given panic; }\nproof b { given overflow; }\nproof panic { open; }"), [Overflow]);
    assert_eq!(granted("proof a { given panic; given overflow; }"), [Overflow, Panic, Unread, Ghost]);
    assert!(granted("proof a { given overflow; }\nproof b { }").is_empty());
    assert!(granted("proof live { open unless N; }").is_empty());
    assert!(granted("proof panic { open; }").is_empty());
    assert!(Book::parse("proof [fast] a { given overflow; }").granted(&[]).is_empty());
    assert_eq!(Book::parse("proof [fast] a { given overflow; }").granted(&["fast".to_owned()]), [Overflow]);
}

/// Claims proved apart each say what they hold, and a check holds no more than that for each.
#[test]
fn a_file_says_what_each_claim_holds() {
    let seeds = Book::parse("proof first { }\nproof second { hold N; }").select(&[]).unwrap();
    assert!(seeds.apart["first"].is_empty());
    assert_eq!(seeds.apart["second"], seeds.held);
}

#[test]
fn a_disjunction_over_processes_and_a_cell_survives_writing_and_proves() {
    let clause = "forall a in 0..2 { forall i in 0..4 { !(p[a].at(up) || p[a].at(\"fetch n += 1\") || p[a].done()) || i != a || cells[i] == 1 || cells[i] == 3 } }";
    let fact = Fact::parse(clause).unwrap();
    assert_eq!(Fact::parse(&fact.text).unwrap().text, fact.text);
    if !live_z3() {
        return;
    }
    let source = "shared cells: [u8; 4] = [0; 4]; shared n: u32 = 0;
        proc p[i in 0..2] { store cells[i] = 1; label up; fetch n += 1; }
        invariant small: n < 4000000000 || n >= 0;";
    assert_eq!(fates(source, &[clause, &clause.replace("== 1", "== 2")]), ["proved", "failed"]);
}

#[test]
fn a_damaged_file_loses_only_what_does_not_read() {
    let book = Book::parse("proof a { fact x == 1; fact x ==; proved; fact { let y = 1; y == x }; fact x = 1; fact x == 2 }\nverdict a passes;\nproof b { fact y == 1; }\nproof c { fact z == 1;");
    let read: Vec<(&str, usize)> = book.blocks.iter().map(|b| (b.claim.as_str(), b.facts.len())).collect();
    assert_eq!(read, [("a", 2), ("b", 1), ("c", 1)]);
    assert_eq!(book.problems.len(), 6, "{:?}", book.problems);
    let conflict = Book::parse("proof a {\n<<<<<<< ours\n fact x == 1;\n=======\n fact x == 2;\n>>>>>>> theirs\n fact x == 3;\n}\n");
    assert!(!conflict.problems.is_empty());
}

#[test]
fn a_hostile_file_costs_little() {
    let deep = |open: &str, close: &str, n: usize| format!("proof a {{ fact {}x{}; }}", open.repeat(n), close.repeat(n));
    for text in [deep("(", ")", 100_000), deep("!", "", 100_000), deep("- ", "", 100_000), deep("{", "}", 100_000), deep("f(", ")", 5000), deep("|x| ", "", 300)] {
        let book = Book::parse(&text);
        assert!(!book.problems.is_empty() && book.blocks.iter().all(|b| b.facts.is_empty()));
    }
    for text in ["", "}", "proof", "proof [", "proof a", "proof a {", "{{{", ";;;", "\"", "/*", "proof a { fact", "proof a { hold", "proof a { fact ) ; }"] {
        Book::parse(text);
    }
    let many = format!("proof a {{ {} }}", "fact x == 1; ".repeat(5 * MOST_FACTS));
    assert_eq!(Book::parse(&many).blocks[0].facts.len(), MOST_FACTS);
    assert!(Fact::parse("forall a in 0..2 { forall b in 0..2 { forall c in 0..2 { forall d in 0..2 { a == b } } } }").is_err());
    assert!(Fact::parse("__dg_choose(1, 2) == 1").is_err());
}

/// Every one of these would prove the false claim if the engine assumed it.
#[test]
fn no_fact_proves_a_false_claim() {
    if !live_z3() {
        return;
    }
    let source = format!("{TWICE} aux g: u32 = 0; invariant one: n <= 1;");
    let lies: &[&[&str]] = &[
        &["false"],
        &["n <= 1"],
        &["n == 0"],
        &["n <= 1", "n < 2", "!(n >= 2)"],
        &["n == 0", "n == 1"],
        &["!(p[0].at(up) && p[1].at(up))", "!(p[0].done() && p[1].done())"],
        &["n + 4294967295 > 0 || n <= 1"],
        &["n * 0 == 0 && n + 4294967294 < 4294967295"],
        &["n / g == 0"],
        &["old.n <= 1"],
        &["n <= 1 || missing"],
        &["forall a in 0..0 { false }", "forall a in 0..n { false }"],
        &["exists a in 0..0 { true }"],
        &["p[7].at(up)"],
        &["!p[7].at(up) && n <= 1"],
        &["p[n].done() || n <= 1"],
        &["p[0].at(\"no such statement\") || n <= 1"],
        &["(n as u8) < 2 && n <= 1"],
        &["one", "one()"],
    ];
    for texts in lies {
        let mut seeds = facts(texts);
        for held in [vec![], vec!["n".to_owned(), "nothing".to_owned()]] {
            seeds.held = held.into_iter().collect();
            assert!(!given(&source, &seeds).is_ok_and(|r| r.proved), "{texts:?}");
        }
    }
    let all: Vec<&str> = lies.iter().flat_map(|l| l.iter().copied()).collect();
    assert!(!given(&source, &facts(&all)).is_ok_and(|r| r.proved));
}

#[test]
fn a_lie_beside_a_true_fact_does_not_spoil_a_proof() {
    if !live_z3() {
        return;
    }
    let source = format!("{TWICE} invariant two: n <= 2;");
    let truth = "n == (if p[0].at(\"start\")";
    assert!(Fact::parse(truth).is_err(), "a fact is a plain predicate");
    let truth = [
        "!(p[0].at(\"fetch n += 1\") || p[0].at(\"start\")) || !(p[1].at(\"fetch n += 1\") || p[1].at(\"start\")) || n == 0",
        "!(p[0].at(\"fetch n += 1\") || p[0].at(\"start\")) || n <= 1",
        "!(p[1].at(\"fetch n += 1\") || p[1].at(\"start\")) || n <= 1",
    ];
    assert!(given(&source, &facts(&truth)).unwrap().proved);
    let mut more = truth.to_vec();
    more.extend(["n == 0", "false", "missing == 1"]);
    let report = given(&source, &facts(&more)).unwrap();
    assert!(report.proved);
    assert_eq!(fates(&source, &more), ["proved", "proved", "proved", "failed", "failed", "refused"]);
}

/// A fact that is arithmetic about words may overflow, and then it says nothing.
#[test]
fn a_fact_that_may_overflow_is_not_proved() {
    if !live_z3() {
        return;
    }
    let source = "shared n: u8 = 0; proc p[i in 0..2] { loop { store n = 255; store n = 0; } } invariant any: n >= 0;";
    assert_eq!(fates(source, &["n + 1 > n", "n.wrapping_add(1) != n", "n <= 255"]), ["failed", "proved", "proved"]);
}

/// A quantifier covers processes that the engine does not model, also where a name or a negation
/// stands between it and the claim.
#[test]
fn a_claim_cannot_hide_a_quantifier_behind_a_name() {
    if !live_z3() {
        return;
    }
    let head = "param N: usize = 9; model { N = 2; } shared n: u32 = 0; proc p[i in 0..N] { fetch n += 1; label up; }";
    for claim in [
        "{ let none = forall a in 0..N { !p[a].at(up) }; !none || n == 0 }",
        "{ let some = exists a in 0..N { p[a].at(up) }; !some }",
        "!(forall a in 0..N { !p[a].at(up) }) == false",
    ] {
        for keyword in ["invariant", "lemma"] {
            let source = format!("{head} {keyword} hidden: {claim}; invariant never: forall a in 0..N {{ !p[a].at(up) }};");
            assert!(!given(&source, &Seeds::default()).is_ok_and(|r| r.proved), "{source}");
        }
    }
}

/// The facts of a proof can be saved whole, so a proof is never lost for want of work.
#[test]
fn a_proof_is_saved_however_little_is_left_to_reduce_it() {
    if !live_z3() {
        return;
    }
    let program = model(super::super::tests::TICKET);
    let mut counts = Vec::new();
    for most in [1, 1_000_000, REDUCING] {
        let report = prove(&Job { reduce: Some(most), ..Job::new("test", &program, &[], BUDGET) }).unwrap_or_else(|e| panic!("{e}"));
        let facts = report.facts.unwrap_or_else(|| panic!("nothing saved after {most}"));
        let mut seeds = Seeds::default();
        facts.values().for_each(|f| seeds.add(f));
        let again = prove(&Job { seeds: Some(&seeds), search: Effort::None, ..Job::new("test", &program, &[], BUDGET) }).unwrap_or_else(|e| panic!("{e}"));
        assert!(again.proved && again.held.is_empty(), "{most}");
        counts.push(seeds.facts.len());
    }
    assert!(counts[0] > counts[2] && counts[2] <= 12, "{counts:?}");
}

const PAIR: &str = "shared m: Mutex<u8> = Mutex::new(0); shared a: u32 = 0; shared b: u32 = 0;
    proc w[i in 0..2] { loop { lock g = m { let v: u32 = load a;
        if v < 10 { store a = v + 1; store b = v + 1; } else { store a = 0; store b = 0; } } } }
    invariant bound: b <= 10;";
const HANDOVER: &str = "shared turn: u8 = 0; shared inside: u8 = 0;
    proc p[i in 0..3] { loop { load turn until |t| t == i as u8; fetch inside += 1; label cs; fetch inside -= 1; store turn = ((i + 1) % 3) as u8; } }
    invariant one: inside <= 1;";
const FLAGS: &str = "param N: usize = 4; model { N = 2; } shared held: bool = false; shared owner: u64 = 0;
    proc p[i in 0..N] { loop { let old = swap held = true; if !old { store owner = i as u64; label cs; store held = false; } } }
    invariant alone: forall a in 0..N { forall b in 0..N { a == b || !(p[a].at(cs) && p[b].at(cs)) } };";
const WINDOW: &str = "shared sent: u32 = 0; shared taken: u32 = 0;
    proc s { loop { let n: u32 = load sent; let t: u32 = load taken; if n - t < 4 { store sent = n + 1; } } }
    proc r { loop { let t: u32 = load taken; let n: u32 = load sent; if t < n { store taken = t + 1; } } }
    invariant window: sent - taken <= 4;";
const EVENS: &str = "shared n: u32 = 0; proc p[i in 0..2] { loop { fetch n += 2; } } invariant seven: n != 7;";
const ODD: &str = "shared x: u32 = 1; shared y: u32 = 1; proc p { loop { let a: u32 = load x; let b: u32 = load y; store x = a.wrapping_mul(3); store y = b.wrapping_mul(5); } }
    invariant apart: x != 6 && y != 14;";
/// True, since `x % 8` is 0, 1, 4 or 5. No one remainder says that.
const EIGHTHS: &str = "shared x: u32 = 1; proc p { loop { let a: u32 = load x; store x = a.wrapping_mul(3).wrapping_add(1); } } invariant never: x != 6;";

/// It needs a count of the processes at some places, which no claim names.
const CROWD: &str = "param N: usize = 4; model { N = 2; } shared inside: u64 = 0;
    proc p[i in 0..N] { loop { fetch inside += 1; label cs; fetch inside -= 1; } } invariant few: inside <= N as u64;";
/// The reason is a cell at a local index, which the claim does not name.
const SLOTS: &str = "param N: usize = 4; model { N = 2; } shared next: usize = 0; shared mark: [bool; 3] = [false; 3];
    proc p[i in 0..N] { loop { let k: usize = load next; store next = (k + 1) % 3; if k < 3 { let old = swap mark[k] = true; if !old { label cs; store mark[k] = false; } } } }
    invariant alone: forall a in 0..N { forall b in 0..N { a == b || !p[a].at(cs) || !p[b].at(cs) || p[a].k != p[b].k } };";

/// The facts that a printed command tries.
fn tries(command: &str) -> Vec<String> {
    command.split(" --try '").skip(1).map(|t| t.trim_end_matches('\'').to_owned()).collect()
}

/// Does what the reports say and nothing else, with a search too short to help. Says whether that
/// proves the claims, and in how many steps.
fn followed(source: &str, first: &[&str], most: u64) -> (bool, usize) {
    let program = model(source);
    let mut seen: Vec<Vec<String>> = Vec::new();
    let mut facts: Vec<String> = first.iter().map(|f| (*f).to_owned()).collect();
    loop {
        let mut seeds = Seeds::default();
        seeds.add(&facts.iter().map(|f| Fact { tried: true, ..Fact::parse(f).unwrap_or_else(|e| panic!("{f}: {e}")) }).collect::<Vec<_>>());
        let job = Job { seeds: Some(&seeds), most, reduce: Some(REDUCING), ..Job::new("test", &program, &[], BUDGET) };
        let report = prove(&job).unwrap_or_else(|halt| panic!("{halt}"));
        if report.proved {
            return (true, seen.len());
        }
        let next = report.next.unwrap_or_default();
        println!("  {next}");
        let Some(offer) = report.offer else { return (false, seen.len()) };
        assert!(!facts.contains(&offer.fact), "{next}");
        seen.push(facts);
        facts = tries(&next);
        assert_eq!(facts.last(), Some(&offer.fact), "{next}");
        assert!(!seen.contains(&facts) && seen.len() <= super::super::MOST_TRIES, "{seen:?}");
    }
}

/// Follows the suggestions for each model and returns how many that proves.
fn closed(all: &[(&str, &str, &[&str])]) -> usize {
    let mut closed = 0;
    for (name, source, first) in all {
        let began = std::time::Instant::now();
        let (proved, steps) = followed(source, first, 100_000);
        println!("{name}: {} after {steps} ({:?})", if proved { "proved" } else { "no suggestion" }, began.elapsed());
        closed += usize::from(proved);
    }
    println!("{closed} of {} proved", all.len());
    closed
}

#[test]
fn following_the_suggestions_ends() {
    if !live_z3() {
        return;
    }
    let all: [(&str, &str, &[&str]); 9] = [
        ("odd", ODD, &[]),
        ("pair", PAIR, &[]),
        ("pair, a loose bound", PAIR, &["b <= 200"]),
        ("pair, the other word", PAIR, &["a <= 10"]),
        ("flags", FLAGS, &[]),
        ("evens", EVENS, &["n != 5"]),
        ("window", WINDOW, &[]),
        ("handover", HANDOVER, &[]),
        ("crowd", CROWD, &[]),
    ];
    assert_eq!(closed(&all), all.len());
    let (proved, steps) = followed(EIGHTHS, &[], 100_000);
    assert!(!proved && steps <= 2, "ruling out one value at a time leads nowhere: {steps}");
}

/// Run it after a change to the suggestions: `cargo test --release -p dangerc suggestions -- --ignored --nocapture`.
#[test]
#[ignore = "takes minutes"]
fn following_the_suggestions_ends_for_larger_models() {
    let all: [(&str, &str, &[&str]); 3] = [
        ("peterson", include_str!("../../../../../../examples/peterson.dg"), &[]),
        ("stale_generation", include_str!("../../../../../../examples/stale_generation.dg"), &[]),
        ("ticket", super::super::tests::TICKET, &[]),
    ];
    assert!(closed(&all) >= 2);
}

#[test]
fn a_proof_from_a_cell_at_a_local_index_is_saved() {
    if !live_z3() {
        return;
    }
    let program = model(SLOTS);
    let report = prove(&Job { reduce: Some(REDUCING), ..Job::new("test", &program, &[], BUDGET) }).unwrap_or_else(|halt| panic!("{halt}"));
    assert!(report.proved && report.held.is_empty(), "{:?}", report.held);
    assert!(report.facts.is_some(), "{:?}", report.unsaved);
}

#[test]
fn an_edited_statement_keeps_its_facts() {
    let places = |all: &[&str]| BTreeMap::from([("w".to_owned(), all.iter().map(|s| (*s).to_owned()).collect::<Vec<_>>())]);
    let seeds = facts(&["!w[a].at(\"let old = load x\") || x == 1", "w.at(\"store x = 1\")"]);
    assert!(seeds.follow(&places(&["let old = load x", "store x = 1"])).is_none());
    let followed = seeds.follow(&places(&["store x = 1", "store y = 2", "let new = load x"])).unwrap();
    assert_eq!(followed.facts[0].text, "!w[a].at(\"let new = load x\") || x == 1");
    assert_eq!(followed.facts[1].text, seeds.facts[1].text);
    assert!(seeds.follow(&places(&["store x = 1", "fence"])).is_none(), "nothing like it is left");
}

#[test]
fn a_fact_names_the_sender_of_a_message_that_waits() {
    let stated = |kind: &str| {
        let source = format!("#[derive(Clone, Copy)]\nenum Msg {{ A }}\nproc sink daemon mailbox<Msg>{kind} {{ loop {{ receive {{ Msg::A => {{}} }} }} }}\nproc p[i in 0..2] {{ send to sink: Msg::A; }}\ninvariant few: waiting(Msg::A to sink) <= 2;");
        let program = model(&source);
        let mut terms = Terms::default();
        let setup = Setup { program: &program, selected: &[], unlimited: false, pinned: &[], offsets: &[], witnesses: false, promise: None, asked: &[], most: None, facts: Vec::new(), ordered: false };
        let system = build(&setup, &mut terms).unwrap_or_else(|e| panic!("{}", e.what));
        let count = Word::Local(0, "__waiting(Msg::A to sink) by sender set, sender".into());
        let fact = Clause::new(vec![Who::Slot(1)], Vec::new(), vec![Atom::Compare(Order::Eq, count, Word::Number(0))]);
        written::fact(&terms, &system, &written::Names::new(&system), &fact)
    };
    for kind in ["", "(unordered)", "(lossy)"] {
        assert_eq!(stated(kind).as_deref(), Some("waiting(Msg::A from p[0] to sink) == 0"), "{kind}");
    }
}

#[test]
fn a_fact_names_the_variant_of_an_enum_with_fields() {
    let source = "enum Mood { Idle, Busy { n: u8 }, Gone } shared x: u8 = 0; aux seen: bool = false; \
        proc p { let state: Mood = Mood::Busy { n: 3 }; loop { let v = load x; aux { seen = seen || state == Mood::Idle; } } } invariant never: !seen;";
    let program = model(source);
    let mut terms = Terms::default();
    let setup = Setup { program: &program, selected: &[], unlimited: false, pinned: &[], offsets: &[], witnesses: false, promise: None, asked: &[], most: None, facts: Vec::new(), ordered: false };
    let system = build(&setup, &mut terms).unwrap_or_else(|e| panic!("{}", e.what));
    let text = |op, n| {
        let fact = Clause::new(vec![Who::Slot(0)], Vec::new(), vec![Atom::Compare(op, Word::Local(0, "state variant".into()), Word::Number(n))]);
        written::fact(&terms, &system, &written::Names::new(&system), &fact)
    };
    let all = [(Order::Ne, 0), (Order::Eq, 1), (Order::Ne, 2), (Order::Eq, 0), (Order::Ne, 1)].map(|(op, n)| text(op, n).unwrap());
    assert_eq!(all[0], "p.state != Mood::Idle");
    assert_eq!(all[1], "(p.state != Mood::Idle && p.state != Mood::Gone)");
    assert_eq!(all[4], "(p.state == Mood::Idle || p.state == Mood::Gone)");
    assert_eq!(text(Order::Eq, 3), None);
    let shown = super::super::facts::view(&terms, &system.state);
    let held: Vec<&String> = shown.slots[0].locals.keys().filter(|name| name.starts_with("state.")).collect();
    assert!(!held.is_empty());
    for name in held {
        let fact = Clause::new(vec![Who::Slot(0)], Vec::new(), vec![Atom::Compare(Order::Eq, Word::Local(0, name.clone()), Word::Number(3))]);
        assert_eq!(written::fact(&terms, &system, &written::Names::new(&system), &fact), None, "{name}");
    }
    if live_z3() {
        let later = all.map(|text| format!("!p.at(\"let v = load x\") || {text}"));
        let fates = fates(source, &later.each_ref().map(String::as_str));
        assert_eq!(fates[..3], ["proved"; 3], "{fates:?}");
        assert!(!fates[3..].contains(&"proved"), "{fates:?}");
    }
}
