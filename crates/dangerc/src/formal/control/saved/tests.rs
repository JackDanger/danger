use super::super::super::live_z3;
use super::super::{alone, prove, Effort, Fate, Job, Report, BUDGET, REDUCING};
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
    let _alone = alone();
    let program = model(source);
    let job = Job { seeds: Some(seeds), search: Effort::None, ..Job::new("test", &program, &[], BUDGET) };
    prove(&job).map_err(|halt| halt.to_string())
}

fn fates(source: &str, texts: &[&str]) -> Vec<&'static str> {
    let report = given(source, &facts(texts)).unwrap();
    let name = |fate: &Fate| match fate {
        Fate::Proved => "proved",
        Fate::Failed { .. } => "failed",
        Fate::Refused(_) => "refused",
    };
    report.fates.iter().map(|(_, f)| name(f)).collect()
}

const TWICE: &str = "shared n: u32 = 0; proc p[i in 0..2] { fetch n += 1; label up; }";

#[test]
fn a_book_reads_back_as_it_was_written() {
    let text = "proof [slow, bug] one { hold CAP; given overflow; fact x<=1; fact forall a in 0..N{!(w[a].at( \"store x = \\\"1\\\"\" ,2)||w[a].done())||s[a as usize].wrapping_sub(1)==-1}; }
        proof two { }";
    let book = Book::parse(text);
    assert!(book.problems.is_empty(), "{:?}", book.problems);
    assert_eq!((book.blocks[0].variants.clone(), book.blocks[0].held.clone()), (vec!["bug".into(), "slow".into()], vec!["CAP".into()]));
    assert_eq!(book.blocks[0].given, ["overflow"]);
    let out = book.text(Path::new("dir/lock.dg"));
    assert_eq!(Book::parse(&out).text(Path::new("lock.dg")), out);
    assert!(out.contains("    fact x <= 1;\n"), "{out}");
    assert!(book.select(&["bug".into()]).is_none());
    assert!(book.select(&["bug".into(), "slow".into()]).is_some());
    assert!(book.select(&[]).is_some_and(|s| s.facts.is_empty()), "a claim without facts still needs no search");
}

/// A clause over two processes and one array cell is the widest shape that the search guesses.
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
        let _alone = alone();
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
