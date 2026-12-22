// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A checked file IN PART (docs/packaging.md §4.3a): the file of a module that was not admitted whole. It holds what was admitted, and states what was not: on its
//! `skipped` line the reports of the declarations that were plainly skipped, for resting on a name that was not admitted; on its `refused` line the names of all the others.
//!
//! What is held here:
//! - what READS such a module has an ordinary checked file, is judged by its reads, and stands as judged;
//! - a module in which nothing but skips is amiss is TAKEN from its file, on every road, with a row for each skip, in the words of the run that elaborated it;
//! - a module with a refusal of its own is made from its text, unless the record keeps its refusals;
//! - a mend below unseats each skip that rests on it;
//! - no report of such a module ever reads as an admitted module's. A host goes by the rows, so a report that has lost them is a wrong yes.
//!
//! Every [`World::run`] holds a run with the record of what was judged to one without it and to one over an empty directory: the verdicts, every row that is not simply admitted with its
//! words, places and steps, and what lies in the directories. So most tests here need to state only how each module came.

use super::*;

// ------------------------------------------------------------------------------------------------ the texts

/// It has a refusal of its own, `bad`, and a declaration that is skipped for resting on that.
const FAILS: &str = "abbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : Type 0\nbad = Type 0\n\nabbrev pub worse : Type 1\nworse = bad\n";
/// [`FAILS`], mended.
const MENDED: &str = "abbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : Type 1\nbad = Type 0\n\nabbrev pub worse : Type 1\nworse = bad\n";
/// It uses what is admitted of `A`, and nothing else.
const USES_GOOD: &str = "from A use good\n\nabbrev pub q : Type 1\nq = good\n";
/// One declaration of it is admitted, and one is skipped.
const USES_BAD: &str = "from A use good, bad\n\nabbrev pub fine : Type 1\nfine = good\n\nabbrev pub waits : Type 1\nwaits = bad\n";
/// Two skips, the second of which rests on the first, a row of its own module.
const USES_BAD_TWICE: &str = "from A use good, bad\n\nabbrev pub x : Type 1\nx = good\n\nabbrev pub y : Type 1\ny = bad\n\nabbrev pub z : Type 1\nz = y\n";
/// It is admitted whole, over a module that is not.
const USES_FINE: &str = "from S use fine\n\nabbrev pub k : Type 1\nk = fine\n";
/// A link further in the chain: it rests on a name that was itself skipped.
const USES_WAITS: &str = "from S use waits\n\nabbrev pub further : Type 1\nfurther = waits\n";
/// It imports `A`, and uses nothing of it. Its `use` line names the failing proof, which is a read of that row.
const ONLY_IMPORTS: &str = "from A use bad\n\nabbrev pub i : Type 1\ni = Type 0\n";

/// The author's loop: one module with a failing proof, and what stands above it and beside it.
const LOOP: [(&str, &str); 8] = [
    ("A", FAILS),
    ("Q", USES_GOOD),
    ("S", USES_BAD),
    ("S1", USES_BAD_TWICE),
    ("K", USES_FINE),
    ("K2", USES_WAITS),
    ("I", ONLY_IMPORTS),
    ("D", D),
];

fn names<const N: usize>(texts: &[(&'static str, &str); N]) -> [&'static str; N] {
    texts.map(|(name, _)| name)
}

fn commented(text: &str) -> String {
    format!("{text}-- a comment\n")
}

/// What a run told, by name: the order of the reports is [`World::run`]'s to hold.
fn by_name(told: &Told) -> BTreeMap<&str, How> {
    told.iter()
        .map(|(name, how)| (name.as_str(), *how))
        .collect()
}

/// [`by_name`] of a list that is written out.
fn so<'a>(list: &[(&'a str, How)]) -> BTreeMap<&'a str, How> {
    list.iter().copied().collect()
}

/// The head of what lies at the place of the module `name` in the directory that keeps its record.
fn head(w: &World, name: &str) -> crate::artifact::Header {
    let bytes = std::fs::read(w.cache(WITH).path_of(name)).expect("a file lies there");
    crate::artifact::Header::parse(&bytes).expect("it has a head")
}

/// What lies at the place of each of `names` in that directory.
fn places(w: &World, names: &[&str]) -> Vec<Option<Vec<u8>>> {
    (names.iter())
        .map(|name| std::fs::read(w.cache(WITH).path_of(name)).ok())
        .collect()
}

/// Those of `names` at whose places other bytes lie `now` than lay there `before` ([`places`]).
fn moved<'n>(
    before: &[Option<Vec<u8>>],
    now: &[Option<Vec<u8>>],
    names: &[&'n str],
) -> Vec<&'n str> {
    let differ = before
        .iter()
        .zip(now)
        .zip(names)
        .filter(|((a, b), _)| a != b);
    differ.map(|(_, name)| *name).collect()
}

/// The names that the skipped line of a head lists.
fn skipped(head: &crate::artifact::Header) -> Vec<String> {
    let rows = head.skipped.iter().flat_map(|line| line.0.as_array());
    (rows.flatten())
        .map(|row| row["name"].as_str().expect("a name").to_string())
        .collect()
}

// ------------------------------------------------------------------------------------------------ axioms below, in and above a refusal

/// A FILE IN PART STATES WHAT THE ITEMS THAT IT HOLDS REST ON, and nothing of what was not admitted. `Ax` has two axioms. `A` has an axiom of its own, an abstract
/// definition over one of `Ax`'s, and `bad`, which mentions the other and is refused or mended. Above it: a reader of the good half, a module with a skip and an axiom of its own, a reader of
/// that one's good half, and a skip over a skip. After each edit three runs over all the modules, and one over each of two roots alone: what each module rests on, and the run's own list, are
/// what a run from nothing gives. So an axiom that only the text of a refused declaration mentions is on no list above it; it comes onto the lists above with the mend, and goes with the next refusal; and an
/// abstract body that takes up another axiom beside a refusal moves the lists of all that rests on it.
#[test]
fn a_file_in_part_states_the_axioms_that_what_it_holds_rests_on() {
    let a = |good: &str, bad: &str| {
        format!(
            "from Ax use low, other\n\naxiom pub own : Type 1\n\npub good : Type 1\ngood = {good}\n\npub by-own : Type 1\nby-own = own\n\npub bad : Type 1\nbad = {bad}\n\npub worse : Type 1\nworse = bad\n"
        )
    };
    let above = [
        ("Q", "from A use good\n\npub q : Type 1\nq = good\n"),
        (
            "S",
            "from A use good, bad\n\naxiom pub top : Type 1\n\npub fine : Type 1\nfine = good\n\npub by-top : Type 1\nby-top = top\n\npub waits : Type 1\nwaits = bad\n",
        ),
        ("K", "from S use fine\n\npub k : Type 1\nk = fine\n"),
        ("W", "from S use waits\n\npub w : Type 1\nw = waits\n"),
    ];
    let world = |test: &str, a: &str| {
        let low = [
            ("Ax", "axiom pub low : Type 1\n\naxiom pub other : Type 1\n"),
            ("A", a),
        ];
        let texts: Vec<(&str, &str)> = low.into_iter().chain(above).collect();
        World::memory(test, &texts)
    };
    let lists = |c: &LibraryChecked| -> (BTreeMap<String, Vec<String>>, Vec<String>) {
        let whole = |on: &[crate::session::RestedOn]| on.iter().map(|a| a.whole_name()).collect();
        (
            (c.modules.iter())
                .map(|m| (m.name.clone(), whole(&m.rests_on)))
                .collect(),
            whole(&c.axioms_rested_on()),
        )
    };
    const REFUSED: &str = "other other";
    // (refused too, over a `where` function that rests on the axiom; and that one mended)
    const REFUSED_OVER_A_HELPER: &str = "h h\n  where\n    h : Type 1\n    h = other";
    const BY_A_HELPER: &str = "h\n  where\n    h : Type 1\n    h = other";
    let all = ["Ax", "A", "Q", "S", "K", "W"];
    // (the text of `A`; what `K` rests on; what `W` rests on)
    let steps: [(String, &[&str], &[&str]); 10] = [
        (a("low", REFUSED), &["Ax.low"], &[]),
        (commented(&a("low", REFUSED)), &["Ax.low"], &[]),
        (a("other", REFUSED), &["Ax.other"], &[]),
        (a("low", "other"), &["Ax.low"], &["Ax.other"]),
        (a("low", REFUSED), &["Ax.low"], &[]),
        (a("Type 0", REFUSED), &[], &[]),
        (a("Type 0", "own"), &[], &["A.own"]),
        (a("low", REFUSED_OVER_A_HELPER), &["Ax.low"], &[]),
        (a("low", BY_A_HELPER), &["Ax.low"], &["Ax.other"]),
        (a("low", REFUSED_OVER_A_HELPER), &["Ax.low"], &[]),
    ];
    let mut w = world("axioms", &steps[0].0);
    for (n, (text, of_k, of_w)) in steps.iter().enumerate() {
        w.set("A", text);
        let cold = |roots: &[&str]| {
            let test = format!("axioms-cold-{n}-{}", roots.concat());
            lists(&world(&test, text).run_under(roots, plainly))
        };
        let from_nothing = cold(&all);
        assert_eq!(from_nothing.0["K"], *of_k, "PREMISE, step {n}");
        assert_eq!(from_nothing.0["W"], *of_w, "PREMISE, step {n}");
        for run in 1..=3 {
            let c = w.run_under(&all, plainly);
            assert_eq!(lists(&c), from_nothing, "step {n}, run {run}");
            if run == 3 && of_w.is_empty() {
                let how = told(&c);
                assert_eq!(
                    (of(&how, "A"), of(&how, "S"), of(&how, "K")),
                    (Refused, StandsInPart, Stands),
                    "step {n}: {how:?}"
                );
                let stated: Vec<String> = (head(&w, "A").rests_on.iter().flatten())
                    .map(|a| a.whole_name())
                    .collect();
                assert_eq!(stated, from_nothing.0["A"], "step {n}: A's file in part");
            }
        }
        for root in ["K", "W"] {
            let c = w.run_under(&[root], plainly);
            assert_eq!(lists(&c), cold(&[root]), "step {n}, {root} alone");
        }
    }
}

/// WHICH AXIOMS A CHECK ACCEPTS IS ASKED OF A MODULE IN PART IN EVERY RUN. `S` has a skip, an axiom of its own and a definition over an axiom below. It stands in
/// part whatever the run accepts. What it lacks goes by that run alone; and it only waits where it lacks nothing.
#[test]
fn the_axioms_that_a_module_in_part_lacks_go_by_the_run() {
    fn accepting(names: &[&str], opts: CheckOptions) -> CheckOptions {
        let names = names.iter().map(|name| name.to_string()).collect();
        CheckOptions {
            axioms: crate::session::AcceptedAxioms::Only(names),
            ..opts
        }
    }
    let both: Under = |opts| accepting(&["Ax.low", "S.top"], opts);
    let low: Under = |opts| accepting(&["Ax.low"], opts);
    let w = World::memory(
        "accepted",
        &[
            ("Ax", "axiom pub low : Type 1\n"),
            ("A", FAILS),
            (
                "S",
                "from A use bad\nfrom Ax use low\n\naxiom pub top : Type 1\n\npub fine : Type 1\nfine = low\n\npub waits : Type 1\nwaits = bad\n",
            ),
        ],
    );
    let roots = ["Ax", "A", "S"];
    w.run(&roots);
    let runs: [(Under, &[&str]); 4] = [
        (both, &[]),
        (low, &["S.top"]),
        (plainly, &["Ax.low", "S.top"]),
        (both, &[]),
    ];
    for (under, lacks) in runs {
        let c = w.run_under(&roots, under);
        assert_eq!(of(&told(&c), "S"), StandsInPart);
        let s = c.module("S").expect("reported");
        let mut lacked: Vec<String> = s.not_accepted.iter().map(|a| a.whole_name()).collect();
        lacked.sort();
        assert_eq!(lacked, lacks);
        assert_eq!(s.only_waiting(), lacks.is_empty());
        assert_eq!(s.verdict(), Verdict::RejectedUser);
    }
}

/// A line that says nothing but what was SKIPPED has places in it, so the module's text is read for it.
#[test]
fn a_line_that_says_nothing_but_its_skips_is_read_against_the_text() {
    let w = World::memory("skips-alone", &[("A", FAILS), ("S", USES_BAD)]);
    w.run(&["A", "S"]);
    let c = w.run_under(&["A", "S"], plainly);
    assert_eq!(of(&told(&c), "S"), StandsInPart);
    let s = c.module("S").expect("reported");
    assert!(
        (s.decls.iter()).any(|d| d.name == "waits" && d.status != Status::Admitted),
        "{:?}",
        s.decls
    );
}

// ------------------------------------------------------------------------------------------------ the author's loop

/// THE AUTHOR'S LOOP, step by step. One proof fails. From nothing, all is made. Then, with nothing edited, all stands: the module with the failing proof, its refusals kept, and the modules
/// that wait for it too, refused as they were judged. A comment in the failing module: all that reaches it is visited, and kept. The mend: each module with a skip that rests on it is made
/// again, and admitted, and so is the module whose `use` line names the proof; what read only the rest is kept. Broken again: the same modules are made again, and skipped.
#[test]
fn with_one_proof_failing_only_what_an_edit_moves_is_made_again() {
    let mut w = World::memory("loop", &LOOP);
    let roots = names(&LOOP);
    let failing_from_source = so(&[
        ("A", Refused),
        ("S", Refused),
        ("S1", Refused),
        ("K2", Refused),
    ]);
    let cold = w.run(&roots);
    let mut wanted = failing_from_source.clone();
    wanted.extend(so(&[("Q", Made), ("K", Made), ("I", Made), ("D", Made)]));
    assert_eq!(by_name(&cold), wanted);
    let at_rest = so(&[
        ("A", Refused),
        ("Q", Stands),
        ("S", StandsInPart),
        ("S1", StandsInPart),
        ("K", Stands),
        ("K2", StandsInPart),
        ("I", Stands),
        ("D", Stands),
    ]);
    for run in 2..=4 {
        let c = w.run_under(&roots, plainly);
        assert_eq!(by_name(&told(&c)), at_rest, "run {run}");
        let a = c.module("A").expect("reported");
        assert!(refusals_kept(a) && !a.file_written, "run {run}");
    }
    // what lies there
    assert_eq!(head(&w, "A").refused, ["bad"]);
    assert_eq!(skipped(&head(&w, "A")), ["worse"]);
    for (name, waits) in [
        ("S", &["waits"][..]),
        ("S1", &["y", "z"]),
        ("K2", &["further"]),
    ] {
        let head = head(&w, name);
        assert!(head.refused.is_empty() && !head.source_only, "{name}");
        assert_eq!(skipped(&head), waits, "{name}");
    }
    for name in ["Q", "K", "I", "D"] {
        assert!(
            !head(&w, name).in_part() && !head(&w, name).source_only,
            "{name}"
        );
    }
    // a comment in the failing module
    w.set("A", &commented(FAILS));
    let visited = so(&[
        ("A", Refused),
        ("Q", Stands),
        ("S", StandsInPart),
        ("S1", StandsInPart),
        ("K", Stands),
        ("K2", StandsInPart),
        ("I", Stands),
        ("D", Stands),
    ]);
    assert_eq!(by_name(&w.run(&roots)), visited);
    assert_eq!(by_name(&w.run(&roots)), at_rest);
    // the mend
    w.set("A", MENDED);
    let mended = so(&[
        ("A", Made),
        ("Q", Stands),
        ("S", Made),
        ("S1", Made),
        ("K", Stands),
        ("K2", Made),
        ("I", Made),
        ("D", Stands),
    ]);
    let c = w.run_under(&roots, plainly);
    assert_eq!(by_name(&told(&c)), mended);
    assert!(c.accepted());
    assert_eq!(w.run(&roots), all(&roots, Stands));
    for name in roots {
        assert!(!head(&w, name).in_part(), "{name}");
    }
    // broken again
    w.set("A", FAILS);
    let mut broken = failing_from_source;
    broken.extend(so(&[
        ("Q", Stands),
        ("K", Stands),
        ("I", Made),
        ("D", Stands),
    ]));
    assert_eq!(by_name(&w.run(&roots)), broken);
    assert_eq!(by_name(&w.run(&roots)), at_rest);
}

/// A REFUSAL IS KEPT while neither its module nor anything that it reaches changes. `A` rests on `L`, and `Q` on `A`. At rest `A` stands. After an edit above it, it is
/// taken from its file. An edit beneath it has it made again: one that moves nothing, one that moves its words, one that mends it. [`World::run_under`] holds the rows to a fresh run's.
#[test]
fn a_refusal_is_kept_while_nothing_that_it_reaches_changes() {
    let low = |level: u32, name: &str| {
        format!(
            "abbrev pub {name} : Type {level}\n{name} = Type 0\n\nabbrev pub t : Type {level}\nt = {name}\n"
        )
    };
    let a = "from L use t\n\nabbrev pub good : Type 1\ngood = Type 0\n\nabbrev pub bad : t\nbad = Type 0\n\nabbrev pub gap : Type 1\ngap = ?\n";
    let texts = [("L", &low(1, "u")[..]), ("A", a), ("Q", USES_GOOD)];
    let mut w = World::memory("kept", &texts);
    let roots = names(&texts);
    let came = |w: &World| {
        let c = w.run_under(&roots, plainly);
        let a = c.module("A").expect("reported");
        assert!(!c.accepted() && a.decls.iter().any(|d| !d.goals.is_empty()));
        match &a.checked_file {
            CheckedFile::Held(Validity::StandsAsJudged) if refusals_kept(a) => "stands",
            CheckedFile::Held(_) if refusals_kept(a) => "taken",
            _ => "made",
        }
    };
    assert_eq!([came(&w), came(&w)], ["made", "stands"]);
    w.set("Q", &commented(USES_GOOD));
    assert_eq!([came(&w), came(&w)], ["taken", "stands"]);
    let mends = "pub data u : Type 1 where\n\nabbrev pub t : Type 2\nt = Type 1\n";
    for beneath in [&commented(&low(1, "u")), &low(1, "v"), mends] {
        w.set("L", beneath);
        assert_eq!([came(&w), came(&w)], ["made", "stands"], "{beneath}");
    }
    // A run that keeps no record writes the checked file of another state. With the edit undone a check from above does not take that file.
    w.set("L", &low(1, "u"));
    w.run_under(&roots, session_wanted);
    w.set("L", mends);
    w.set("Q", USES_GOOD);
    assert_eq!([came(&w), came(&w)], ["made", "stands"]);
    // not for a run under other limits, nor for one that allows holes
    for under in [more_steps, allow_holes] {
        let c = w.run_under(&roots, under);
        assert!(!refusals_kept(c.module("A").expect("reported")));
    }
    // Under the flag they are kept too, beside the hole's row.
    w.set("L", &low(1, "u"));
    for (kept, above) in [(false, 1), (true, 1), (true, 2)] {
        w.set("Q", &format!("{USES_GOOD}-- {above}\n"));
        let c = w.run_under(&roots, allow_holes);
        let a = c.module("A").expect("reported");
        assert_eq!(refusals_kept(a), kept);
        assert!(a.decls.iter().any(|d| d.stands_in_with_holes()));
    }
    w.set("L", mends);
    w.set("A", &a.replace('?', "Type 0"));
    assert!(w.run_under(&roots, plainly).accepted());
}

/// The same where the run is asked for one module alone, which is admitted whole and stands: what it reaches that is not admitted is reported all the same, with its rows, and the run is
/// not accepted. To some hosts no report means good.
#[test]
fn a_root_that_stands_above_a_refusal_does_not_hide_it() {
    let w = World::memory("one-root", &LOOP);
    for roots in [&["K"][..], &["K2"], &["Q", "K"]] {
        for run in 1..=3 {
            let c = w.run_under(roots, plainly);
            assert!(!c.accepted(), "{roots:?}, run {run}");
            let a = c.module("A").expect("it is reported");
            assert_eq!(how(a), Refused, "{roots:?}, run {run}");
            let row = |name: &str| a.decls.iter().find(|d| d.name == name).expect("its row");
            assert_eq!(
                (row("bad").status, row("worse").status),
                (Status::Rejected, Status::Skipped),
                "{roots:?}, run {run}"
            );
            let s = c.module("S").expect("it is reported");
            assert!(!s.verdict().builds(), "{roots:?}, run {run}");
        }
    }
}

/// A RUN THAT KEEPS NO RECORD leaves the failing module's line, which what stands above needs. So an author who checks one file, or whose editor asks for a session, and who then checks the folder, finds all above the refusal standing as before.
#[test]
fn a_run_that_keeps_no_record_does_not_unseat_what_stands_above_a_refusal() {
    let w = World::memory("no-record-between", &LOOP);
    let roots = names(&LOOP);
    w.run(&roots);
    let said = w.run(&roots);
    let at_rest = by_name(&said);
    assert_eq!(at_rest["K"], Stands, "PREMISE");
    assert_eq!(at_rest["K2"], StandsInPart, "PREMISE");
    // for a caller that wants the session, over all the roots and over some
    for between in [&roots[..], &["K2"], &["A"]] {
        w.run_under(between, session_wanted);
        assert_eq!(
            by_name(&w.run(&roots)),
            at_rest,
            "after a session for {between:?}"
        );
    }
    // the check of one file, which makes what the file imports
    for line in [
        "from K2 use further\n",
        "from A use good\n",
        "from K use k\nfrom Q use q\n",
    ] {
        for which in [WITH, WITHOUT] {
            let (Texts::Memory(texts), cache) = (w.texts.clone(), w.cache(which)) else {
                unreachable!()
            };
            antt_terms::with_large_stack(move |stack| {
                let opts = CheckOptions {
                    cache: Some(cache),
                    ..CheckOptions::on(stack)
                };
                let mut resolve = MemoryModules(texts.into_iter().collect());
                crate::session::check_with(line, "File", &mut resolve, opts)
            });
        }
        assert_eq!(
            by_name(&w.run(&roots)),
            at_rest,
            "after the check of a file: {line}"
        );
    }
}

// ------------------------------------------------------------------------------------------------ every kind of row that stands for nothing

/// The kinds of declaration that can be refused, each in a module of its own with a reader above it: a data type, a record, a
/// member of a `mutual` block, a function one of whose clauses has a `where` that was admitted before another clause was skipped, and a module that passes a refused row on by `pub use`.
const KINDS: [(&str, &str); 20] = [
    ("A", FAILS),
    // (declarations of each kind that are themselves SKIPPED: at the signature, a data type at a constructor's type, a record at a field's type; each with a reader)
    ("SG", "from A use bad\n\nabbrev pub g : bad\ng = Type 0\n"),
    ("USG", "from SG use g\n\nabbrev pub ug : Type 1\nug = g\n"),
    (
        "SD",
        "from A use bad\n\npub data DD : Type 1 where\n  c0 : DD\n  c : bad → DD\n",
    ),
    (
        "USD",
        "from SD use DD, c0\n\nabbrev pub ud0 : DD\nud0 = c0\n",
    ),
    (
        "SR",
        "from A use bad\n\npub record RR : Type 1 where\n  pub f : bad\n",
    ),
    (
        "USR",
        "from SR use RR\n\nabbrev pub ur0 : RR → Type 1\nur0 r = r.f\n",
    ),
    ("BD", "pub data BadD : Type 0 where\n  c1 : Type 5 → BadD\n"),
    (
        "UD",
        "from BD use BadD, c1\n\nabbrev pub ud : Type 1\nud = BadD\n",
    ),
    ("BR", "pub record BadR : Type 0 where\n  pub f1 : Type 5\n"),
    (
        "UR",
        "from BR use BadR\n\nabbrev pub ur : Type 1\nur = BadR\n",
    ),
    (
        "MU",
        "from A use good, bad\n\nmutual\n  abbrev pub m1 : Type 1\n  m1 = good\n  abbrev pub m2 : Type 1\n  m2 = bad\n",
    ),
    ("UM", "from MU use m1\n\nabbrev pub um : Type 1\num = m1\n"),
    (
        "W",
        "from A use good, bad\n\nabbrev pub const2 : Type 1 → Type 1 → Type 1\nconst2 a b = a\n\nabbrev pub w : Type 1\nw = const2 h bad\n  where\n    h : Type 1\n    h = good\n",
    ),
    (
        "W2",
        "from A use good, bad\n\npub data B : Type 0 where\n  tt ff : B\n\nabbrev pub id1 : Type 1 → Type 1\nid1 a = a\n\nabbrev pub w2 : B → Type 1\nw2 tt = go good\n  where\n    go : Type 1 → Type 1\n    go a = id1 a\nw2 ff = bad\n",
    ),
    (
        "UW",
        "from W2 use id1\n\nabbrev pub uw : Type 1 → Type 1\nuw a = id1 a\n",
    ),
    (
        "UW2",
        "from W2 use w2, tt\nfrom W use w\n\nabbrev pub uw2 : Type 1\nuw2 = w2 tt\n\nabbrev pub uw3 : Type 1\nuw3 = w\n",
    ),
    ("P", "pub from A use bad, good\n"),
    ("UP", "from P use bad\n\nabbrev pub up : Type 1\nup = bad\n"),
    (
        "UP2",
        "from P use good\n\nabbrev pub up2 : Type 1\nup2 = good\n",
    ),
];

/// Over each kind of row that stands for nothing in the kernel, a run says what a fresh run says: from nothing; with nothing edited, where all but the modules with a refusal of their own stand;
/// and with a comment in every reader, so that each is made from its text over the file in part beneath it. No module with a refusal of its own is ever taken from its file. With `--allow-holes` as without it.
#[test]
fn readers_over_every_kind_of_refused_declaration_say_what_a_fresh_run_says() {
    readers_over_every_kind("kinds", plainly, false);
    readers_over_every_kind("kinds-flag", allow_holes, true);
}

/// `flag`: refused bodies stand in, so that what uses them is checked.
fn readers_over_every_kind(test: &str, under: Under, flag: bool) {
    let mut w = World::memory(test, &KINDS);
    let roots = names(&KINDS);
    w.run_under(&roots, under);
    // which modules have a refusal of their own is read off what lies there
    let own: Vec<&str> = (roots.into_iter())
        .filter(|name| !head(&w, name).refused.is_empty())
        .collect();
    for name in ["A", "BD", "BR"] {
        assert!(
            own.contains(&name),
            "{name} has a refusal of its own: {own:?}"
        );
    }
    for name in [
        "UD", "UR", "UM", "UW", "P", "UP", "UP2", "SG", "USG", "SD", "USD", "SR", "USR",
    ] {
        assert!(flag || !own.contains(&name), "{name} has none: {own:?}");
    }
    for run in 2..=3 {
        let said = told(&w.run_under(&roots, under));
        for (name, how) in &said {
            match own.contains(&name.as_str()) {
                true => assert_eq!(*how, Refused, "{name}, run {run}: {said:?}"),
                false => assert!(stands(*how), "{name}, run {run}: {said:?}"),
            }
        }
        assert_eq!(of(&said, "UD"), StandsInPart, "run {run}");
        assert_eq!(of(&said, "UR"), StandsInPart, "run {run}");
        if flag {
            continue;
        }
        assert_eq!(of(&said, "UP"), StandsInPart, "run {run}");
        for name in ["SG", "USG", "SD", "USD", "SR", "USR"] {
            assert_eq!(of(&said, name), StandsInPart, "{name}, run {run}");
        }
        assert_eq!(of(&said, "UW"), Stands, "run {run}");
        assert_eq!(of(&said, "UP2"), Stands, "run {run}");
    }
    let readers = [
        "UD", "UR", "UM", "UW", "UW2", "UP", "UP2", "USG", "USD", "USR",
    ];
    for (name, text) in KINDS.iter().filter(|(name, _)| readers.contains(name)) {
        w.set(name, &commented(text));
    }
    let said = told(&w.run_under(&roots, under));
    for name in readers {
        assert!(
            matches!(of(&said, name), Made | Refused),
            "{name}: {said:?}"
        );
    }
    // and each of the lower modules in turn gets a comment, so that its readers are judged by their reads against what it shows now
    for (name, text) in KINDS.iter().filter(|(name, _)| !readers.contains(name)) {
        w.set(name, &commented(text));
        let said = told(&w.run_under(&roots, under));
        for reader in readers {
            assert!(
                stands(of(&said, reader)) || kept(of(&said, reader)) || own.contains(&reader),
                "a comment in {name}: {reader} is made again: {said:?}"
            );
        }
    }
}

/// A skip whose CAUSE changes its kind. `bad` is refused by its type; then by the scope check, for a name that is nowhere; then it has a hole; then it is gone from the text; then it is
/// private. Each time what rests on it says what a fresh run says, which [`World::run`] holds.
#[test]
fn a_skip_whose_cause_changes_is_told_as_a_fresh_run_tells_it() {
    let mut w = World::memory("cause", &LOOP);
    let roots = names(&LOOP);
    let texts = [
        FAILS.replace("bad = Type 0", "bad = nowhere"),
        FAILS.replace("bad = Type 0", "bad = ?"),
        FAILS.replace("abbrev pub bad : Type 0\nbad = Type 0\n\n", ""),
        FAILS.replace("abbrev pub bad", "abbrev bad"),
        FAILS.to_string(),
        FAILS.replace("abbrev pub bad : Type 0", "abbrev pub bad : nowhere"),
        FAILS.replace(
            "abbrev pub bad : Type 0\nbad = Type 0",
            "pub data bad : Type 0 where\n  c : Type 5 → bad",
        ),
        MENDED.to_string(),
    ];
    w.run(&roots);
    w.run(&roots);
    for text in &texts {
        w.set("A", text);
        let said = w.run(&roots);
        assert!(!stands(of(&said, "A")) && of(&said, "D") == Stands);
        // (and at rest)
        w.run(&roots);
        w.run(&roots);
    }
}

/// What a skipped declaration's elaboration went through on its way to the skip is among its module's reads. `r` is skipped at its last argument; before that its check has unfolded `m`, and
/// through it `n`, two modules away, to see that `U` has the type `m`. When `n` is no longer an abbreviation, that argument is ill-typed, and `r` is rejected on its own account. A kept skip
/// would hide that.
#[test]
fn a_kept_skip_goes_stale_with_what_its_elaboration_went_through() {
    let n = "abbrev pub n : Type 1\nn = Type 0\n";
    let texts = [
        ("A", FAILS),
        ("N", n),
        ("E", "from N use n\n\nabbrev pub m : Type 1\nm = n\n"),
        (
            "R",
            "from E use m\nfrom A use bad\n\npub data U : Type 0 where\n  u : U\n\nabbrev pub pick : (A : Type 1) → A → Type 1 → Type 1\npick A a b = b\n\nabbrev pub r : Type 1\nr = pick m U bad\n",
        ),
    ];
    let mut w = World::memory("went-through", &texts);
    let roots = names(&texts);
    w.run(&roots);
    assert_eq!(of(&w.run(&roots), "R"), StandsInPart);
    w.set("N", "pub n : Type 1\nn = Type 0\n");
    let c = w.run_under(&roots, plainly);
    assert_eq!(of(&told(&c), "R"), Refused);
    w.set("N", n);
    w.run(&roots);
    assert_eq!(of(&w.run(&roots), "R"), StandsInPart);
}

/// A MEND IN THE MIDDLE OF A MODULE. A definition's number is its place among its module's definitions in the order of admission, so when `mid` comes to be admitted, the definitions after
/// it shift their places; and which of two definitions is unfolded first goes by their places. The readers compare `before` and `after`, which lie on the two sides of it, with one another and
/// with a definition of another module. They read nothing of `mid`, so they are kept through the mend and through the break. One of them then gets a comment, and is made from its text. All say what a fresh run
/// says, and take the steps that it takes: [`World::run`] holds the rows that are amiss to that, and this test the rows that are admitted.
#[test]
fn a_mend_in_the_middle_of_a_module_moves_nothing_above_it() {
    let nat = "pub data N : Type 0 where\n  z : N\n  s : N → N\n";
    let low = |mid: &str| {
        format!(
            "from T use N, z, s\n\nunfoldable pub before : N → N\nbefore n = s n\n\npub mid : N\nmid = {mid}\n\nunfoldable pub after : N → N\nafter n = s n\n\nunfoldable pub last : N → N\nunfolding after\nlast n = after n\n"
        )
    };
    let other = "from T use N, z, s\n\nunfoldable pub beside : N → N\nbeside n = s n\n";
    let reader = "from T use N, z, s\nfrom Low use before, after, last\nfrom Other use beside\n\npub p1 : Id N (before (s z)) (after (s z))\nunfolding before after\np1 = refl\n\npub p2 : Id N (last (s z)) (beside (s z))\nunfolding last after beside\np2 = refl\n\npub p3 : Id N (beside (s z)) (before (s z))\nunfolding beside before\np3 = refl\n";
    let waits = "from T use N\nfrom Low use mid, after\n\npub uses-mid : N\nuses-mid = after mid\n";
    let texts = [
        ("T", nat),
        ("Low", &*low("N")),
        ("Other", other),
        ("Reader", reader),
        ("Reader2", reader),
        ("Waits", waits),
    ];
    let mut w = World::memory("middle", &texts);
    let roots = names(&texts);
    // the steps of every row of a module that the run made from its text, held to a fresh run's
    let steps_as_fresh = |w: &World, c: &LibraryChecked| {
        let fresh = w.fresh(&roots, plainly);
        for m in c
            .modules
            .iter()
            .filter(|m| m.origin.taken_from_its_file().is_none())
        {
            let rows = |m: &ModuleReport| -> Vec<_> {
                (m.decls.iter())
                    .map(|d| {
                        (
                            d.name.clone(),
                            d.status,
                            d.steps.elaboration,
                            d.steps.kernel,
                        )
                    })
                    .collect()
            };
            assert_eq!(
                rows(m),
                rows(fresh.module(&m.name).expect("reported")),
                "{}",
                m.name
            );
        }
    };
    let c = w.run_under(&roots, plainly);
    assert_eq!(
        (
            of(&told(&c), "Low"),
            of(&told(&c), "Reader"),
            of(&told(&c), "Waits")
        ),
        (Refused, Made, Refused),
        "PREMISE: the readers are admitted over the refusal: {:?}",
        told(&c)
    );
    assert_eq!(of(&w.run(&roots), "Waits"), StandsInPart);
    for (mid, mended) in [("s z", true), ("N", false), ("z", true), ("N", false)] {
        w.set("Low", &low(mid));
        let c = w.run_under(&roots, plainly);
        let said = told(&c);
        assert_eq!(c.accepted(), mended, "{said:?}");
        assert!(
            stands(of(&said, "Reader")) && stands(of(&said, "Reader2")),
            "{said:?}"
        );
        assert_eq!(
            of(&said, "Waits"),
            if mended { Made } else { Refused },
            "{said:?}"
        );
        steps_as_fresh(&w, &c);
        // one reader is made from its text over what lies there now
        let now = if mended {
            commented(reader)
        } else {
            reader.to_string()
        };
        w.set("Reader2", &now);
        let c = w.run_under(&roots, plainly);
        assert_eq!(of(&told(&c), "Reader2"), Made);
        steps_as_fresh(&w, &c);
        w.run(&roots);
    }
}

// ------------------------------------------------------------------------------------------------ the rows, on every road

/// EVERY ROAD BRINGS THE ROWS. A module that is taken from a file in part can come in three ways: it stands as judged, and its report is made from the record; it is visited and left
/// unopened, and its report is made from the head of its file; or it is loaded, for a caller that wants the session. Its report is the same on all three: the same rows, field by field, the
/// same origin, verdict and "only waits". The rows say what the run that elaborated the module said. And what is read over all the modules together is the same: whether the run is accepted, its verdict,
/// and each module's verdict among the others.
#[test]
fn a_module_taken_from_a_file_in_part_has_its_rows_on_every_road() {
    let w = World::memory("roads", &LOOP);
    let roots = names(&LOOP);
    let cold = w.run_under(&roots, plainly);
    let roads = [
        (w.with_the_record(&roots, plainly).checked, StandsInPart),
        (
            w.without_the_record(&roots, plainly).checked,
            UnopenedInPart,
        ),
        (
            w.with_the_record(&roots, session_wanted).checked,
            LoadedInPart,
        ),
    ];
    let whole = |c: &LibraryChecked| {
        let among = crate::session::verdicts_among(&c.modules);
        let among: BTreeMap<String, Verdict> =
            (c.modules.iter().map(|m| m.name.clone()).zip(among)).collect();
        (c.accepted(), Verdict::of_file(&[], None, &c.modules), among)
    };
    assert_eq!(whole(&cold).1, Verdict::RejectedUser);
    for (c, road) in &roads {
        assert_eq!(whole(c), whole(&cold), "{road:?}");
    }
    for (name, rows) in [("S", 1), ("S1", 2), ("K2", 1)] {
        let first = cold.module(name).expect("reported");
        let [stood, ..] = &roads;
        let stood = stood.0.module(name).expect("reported");
        assert_eq!(stood.decls.len(), rows, "{name}");
        for (c, road) in &roads {
            let m = c.module(name).expect("reported");
            assert_eq!(how(m), *road, "{name}");
            assert_eq!(
                amiss(m),
                amiss(first),
                "{name}, {road:?}: as the run that elaborated it"
            );
            assert_eq!(
                format!("{:?}", m.decls),
                format!("{:?}", stood.decls),
                "{name}, {road:?}: as where it stands"
            );
            assert_eq!(m.origin, stood.origin, "{name}, {road:?}");
            assert_eq!(
                (m.verdict(), m.only_waiting(), m.accepted()),
                (Verdict::RejectedUser, true, false),
                "{name}, {road:?}"
            );
            assert!(
                m.decls
                    .iter()
                    .all(|d| d.status == Status::Skipped && !d.errors.is_empty()),
                "{name}, {road:?}"
            );
        }
    }
    // what the origin counts is what was admitted
    let counted = |name: &str| match roads[0].0.module(name).expect("reported").origin {
        ModuleOrigin::ArtifactInPart { declarations, .. } => declarations,
        ref other => panic!("{name}: {other:?}"),
    };
    assert_eq!((counted("S"), counted("S1"), counted("K2")), (1, 1, 0));
}

/// So too for a module that is no root: it never stands, and is visited below the root that asks for it.
#[test]
fn a_module_that_is_no_root_has_its_rows_too() {
    let w = World::memory("no-root", &LOOP);
    let cold = w.run_under(&["K2", "K"], plainly);
    for run in 2..=3 {
        let c = w.run_under(&["K2", "K"], plainly);
        assert_eq!(
            by_name(&told(&c)),
            so(&[
                ("A", Refused),
                ("S", UnopenedInPart),
                ("K2", StandsInPart),
                ("K", Stands)
            ]),
            "run {run}"
        );
        for name in ["A", "S", "K2"] {
            let (now, first) = (c.module(name), cold.module(name));
            assert_eq!(
                amiss(now.expect("reported")),
                amiss(first.expect("reported")),
                "{name}"
            );
        }
    }
}

/// So too for a module that A PLUG-IN FILLS, whose declarations stand in no text: the place of a skip, and of the mention that it refuses, is a ticket, which the file keeps by its number and the
/// report hands back with the plug-in's own handle. `G.Given` cites `A.good` and `A.bad`. While `bad` is refused it stands in part, and the plug-in is not asked to fill it; a text above it that uses what was admitted
/// of it stands whole. The mend has it filled again.
#[test]
fn a_module_that_a_plugin_fills_stands_in_part_with_its_rows_at_their_tickets() {
    let plugin = Given {
        cites: true,
        ..Given::new("this test", true)
    };
    let asked = Arc::clone(&plugin.asked);
    let texts = [
        ("A", FAILS),
        ("User", "pub u : Type 1\nu = G.Given.tie-good\n"),
        ("Waits", "pub v : Type 1\nv = G.Given.tie-bad\n"),
    ];
    let roots = ["A", "G.Given", "User", "Waits"];
    let mut w = World::plugged("filled", &texts, plugin);
    let cold = w.run_under(&roots, plainly);
    assert_eq!(
        by_name(&told(&cold)),
        so(&[
            ("A", Refused),
            ("G.Given", Refused),
            ("User", Made),
            ("Waits", Refused)
        ])
    );
    let handle_of_the_skip = |c: &LibraryChecked| {
        let m = c.module("G.Given").expect("reported");
        let [row] = &m
            .decls
            .iter()
            .filter(|d| d.status == Status::Skipped)
            .collect::<Vec<_>>()[..]
        else {
            panic!("one skip: {:?}", m.decls)
        };
        assert_eq!(row.name, "tie-bad");
        (
            format!("{:?}", m.placed(row.span)),
            format!("{:?}", m.placed(row.errors[0].span)),
        )
    };
    let first = handle_of_the_skip(&cold);
    assert!(
        first.0.contains("11"),
        "PREMISE: the plug-in's handle for that place: {first:?}"
    );
    for run in 2..=3 {
        asked.lock().expect("not poisoned").clear();
        let c = w.with_the_record(&roots, plainly).checked;
        // (It is asked for the module, of which the row's places are places, as for any module of which a standing report has something to say. It is not asked to fill it.)
        assert!(
            !asked
                .lock()
                .expect("not poisoned")
                .contains(&"fill G.Given".to_string()),
            "run {run}: the plug-in is asked to fill a module that stands"
        );
        assert_eq!(
            by_name(&told(&c)),
            so(&[
                ("A", Refused),
                ("G.Given", StandsInPart),
                ("User", Stands),
                ("Waits", StandsInPart)
            ]),
            "run {run}"
        );
        assert_eq!(handle_of_the_skip(&c), first, "run {run}");
        w.without_the_record(&roots, plainly);
    }
    // (the three roads, held to one another and to a fresh run)
    assert_eq!(handle_of_the_skip(&w.run_under(&roots, plainly)), first);
    assert_eq!(
        handle_of_the_skip(&w.run_under(&roots, session_wanted)),
        first
    );
    w.set("A", MENDED);
    let c = w.run_under(&roots, plainly);
    assert!(c.accepted(), "{:?}", told(&c));
    assert_eq!(of(&told(&c), "G.Given"), Made);
}

/// [`ModuleReport::over_a_file_in_part`]: whether the module's own checked file, whole or not, rests on a file in part at any remove. `A` is in part, and rests on nothing. All that reaches it says
/// so: by a `use` line, by a whole path alone, or through another module; admitted whole or not. A module beside them does not. It is the same in the run that writes the files and on each of the
/// three roads by which they are taken. With the mend it is false of all, in that very run.
#[test]
fn a_report_says_whether_its_file_rests_on_a_file_in_part() {
    let mut texts = LOOP.to_vec();
    texts.extend([
        ("QQ", "from Q use q\n\nabbrev pub qq : Type 1\nqq = q\n"),
        ("ByAPath", "abbrev pub c : Type 1\nc = A.good\n"),
        ("Above", "abbrev pub cc : Type 1\ncc = ByAPath.c\n"),
    ]);
    let roots: Vec<&str> = texts.iter().map(|(name, _)| *name).collect();
    let mut w = World::memory("rests-on", &texts);
    let resting = |c: &LibraryChecked| -> Vec<String> {
        let resting = c.modules.iter().filter(|m| m.over_a_file_in_part);
        let mut names: Vec<String> = resting.map(|m| m.name.clone()).collect();
        names.sort();
        names
    };
    let above = ["Above", "ByAPath", "I", "K", "K2", "Q", "QQ", "S", "S1"];
    assert_eq!(
        resting(&w.run_under(&roots, plainly)),
        above,
        "from nothing"
    );
    assert_eq!(
        resting(&w.with_the_record(&roots, plainly).checked),
        above,
        "standing"
    );
    assert_eq!(
        resting(&w.without_the_record(&roots, plainly).checked),
        above,
        "unopened"
    );
    assert_eq!(
        resting(&w.with_the_record(&roots, session_wanted).checked),
        above,
        "loaded"
    );
    // (a root alone: what is said of it does not turn on who else is asked for)
    assert_eq!(resting(&w.run_under(&["QQ"], plainly)), ["Q", "QQ"]);
    assert_eq!(resting(&w.run_under(&["QQ"], plainly)), ["Q", "QQ"]);
    w.set("A", MENDED);
    for run in 1..=3 {
        assert!(
            resting(&w.run_under(&roots, plainly)).is_empty(),
            "mended, run {run}"
        );
    }
    w.set("A", FAILS);
    for run in 1..=3 {
        assert_eq!(
            resting(&w.run_under(&roots, plainly)),
            above,
            "broken again, run {run}"
        );
    }
}

/// The same across libraries: a module of `app` over a module of its dependency `base` that is not admitted whole.
#[test]
fn a_file_rests_on_a_file_in_part_of_another_library() {
    let mut w = World::disk(
        "rests-on-a-dependency",
        "antt-project.json",
        "app",
        &[
            (
                "antt-project.json",
                r#"{"name": "app", "src": "app", "mounts": {"base": "base"}}"#,
            ),
            ("base/antt-project.json", r#"{"name": "base", "src": "."}"#),
            ("base/Lib.antt", "pub mod A\n"),
            ("base/A.antt", FAILS),
            (
                "app/Lib.antt",
                "pub mod Q\npub mod QQ\npub mod S\npub mod D\n",
            ),
            ("app/Q.antt", &USES_GOOD.replace("from A ", "from base.A ")),
            (
                "app/QQ.antt",
                "from app.Q use q\n\nabbrev pub qq : Type 1\nqq = q\n",
            ),
            ("app/S.antt", &USES_BAD.replace("from A ", "from base.A ")),
            ("app/D.antt", D),
        ],
    );
    let roots = ["app.Q", "app.QQ", "app.S", "app.D"];
    for run in 1..=3 {
        let c = w.run_under(&roots, plainly);
        for (name, rests) in [
            ("base.A", false),
            ("app.Q", true),
            ("app.QQ", true),
            ("app.S", true),
            ("app.D", false),
        ] {
            let m = c.module(name).expect("reported");
            assert_eq!(m.over_a_file_in_part, rests, "{name}, run {run}");
        }
        if run > 1 {
            let said = told(&c);
            assert_eq!(
                (of(&said, "base.A"), of(&said, "app.QQ"), of(&said, "app.S")),
                (Refused, Stands, StandsInPart),
                "run {run}"
            );
        }
    }
    w.set("base/A.antt", MENDED);
    let c = w.run_under(&roots, plainly);
    assert!(c.accepted() && c.modules.iter().all(|m| !m.over_a_file_in_part));
}

// ------------------------------------------------------------------------------------------------ the two roads over one directory

const HOLED: &str = "abbrev pub h : Type 1\nh = ?\n";
const USES_THE_HOLE: &str = "from H use h\n\nabbrev pub uh : Type 1\nuh = h\n";

fn with_a_hole() -> Vec<(&'static str, &'static str)> {
    let mut texts = LOOP.to_vec();
    // (refused in its signature, so that nothing stands in for it under the flag)
    texts[0].1 = FAILS.replace("bad : Type 0", "bad : good good").leak();
    texts.extend([("H", HOLED), ("UH", USES_THE_HOLE)]);
    texts
}

/// A PLAIN RUN AND A RUN THAT ALLOWS HOLES over one directory, the plain run first. It leaves files in part: for the failing module, for what waits for it, and for the module with a hole,
/// which without the flag is a refusal like any other. Where the run under the flag CAN FILE a module, its file takes the place: the module with the hole, which
/// stands in by its signature there, and what rests on that. The plain runs after it leave those two files, and find their own at the second places. The other
/// files in part serve it as they serve a plain run: it moves none of them.
#[test]
fn a_run_that_allows_holes_takes_the_files_in_part_of_a_plain_run() {
    let texts = with_a_hole();
    let roots: Vec<&str> = texts.iter().map(|(name, _)| *name).collect();
    let w = World::memory("plain-then-holes", &texts);
    w.run(&roots);
    w.run(&roots);
    let plain = places(&w, &roots);
    assert!(
        plain.iter().all(Option::is_some),
        "PREMISE: every module has a file"
    );
    for name in ["A", "S", "S1", "K2", "H", "UH"] {
        assert!(
            head(&w, name).in_part(),
            "PREMISE: {name} has a file in part"
        );
    }
    assert_eq!(head(&w, "H").refused, ["h"]);
    let c = w.run_under(&roots, allow_holes);
    assert_eq!(moved(&plain, &places(&w, &roots), &roots), ["H", "UH"]);
    let wrote: Vec<&str> = (c.modules.iter().filter(|m| m.file_written))
        .map(|m| m.name.as_str())
        .collect();
    assert_eq!(wrote, ["H", "UH"]);
    for name in &roots {
        assert!(
            !head(&w, name).source_only,
            "a mark lies at the place of {name}"
        );
    }
    assert!(head(&w, "H").not_without_holes(false).is_some() && !head(&w, "H").in_part());
    assert!(!head(&w, "UH").in_part());
    for name in ["S", "S1", "K2"] {
        let m = c.module(name).expect("reported");
        assert!(taken_in_part(how(m)), "{name}: {:?}", how(m));
    }
    // from here on no byte moves, whichever run comes
    let both = places(&w, &roots);
    for (run, flag) in [true, false, false, true, false].into_iter().enumerate() {
        let under: Under = if flag { allow_holes } else { plainly };
        let said = told(&w.run_under(&roots, under));
        assert_eq!(
            moved(&both, &places(&w, &roots), &roots),
            [""; 0],
            "run {run}"
        );
        if !flag {
            for (name, how) in &said {
                match name.as_str() {
                    "A" | "H" => assert_eq!(*how, Refused, "{name}, run {run}"),
                    _ => assert!(
                        kept(*how) || stands(*how),
                        "{name} is made again in run {run}: {said:?}"
                    ),
                }
            }
        } else {
            // (they stand by the lines that the first run under the flag made, since no plain run has written at their places)
            assert_eq!(
                (of(&said, "H"), of(&said, "UH")),
                (Stands, Stands),
                "run {run}: {said:?}"
            );
            for (name, how) in said.iter().filter(|(name, _)| name != "A") {
                assert!(kept(*how) || stands(*how), "{name}, run {run}: {said:?}");
            }
        }
    }
}

/// The other way about: the run under the flag is first, and leaves a file that states a hole, and a whole file above it. The plain run takes neither, and writes no file in part over either.
/// (A promise which the file in part must not break.) The files in part that the run under the flag left, which state no hole, serve the plain run as they are.
#[test]
fn a_plain_run_leaves_the_files_that_state_holes_and_what_stands_above_them() {
    let texts = with_a_hole();
    let roots: Vec<&str> = texts.iter().map(|(name, _)| *name).collect();
    let w = World::memory("holes-then-plain", &texts);
    w.run_under(&roots, allow_holes);
    w.run_under(&roots, allow_holes);
    let of_the_flag = places(&w, &roots);
    assert!(
        head(&w, "H").not_without_holes(false).is_some(),
        "PREMISE: it states a hole"
    );
    assert!(
        !head(&w, "UH").source_only && !head(&w, "UH").in_part(),
        "PREMISE"
    );
    for name in ["A", "S", "S1", "K2"] {
        assert!(head(&w, name).in_part(), "{name}");
    }
    for run in 1..=2 {
        w.run(&roots);
        assert_eq!(
            moved(&of_the_flag, &places(&w, &roots), &roots),
            [""; 0],
            "the plain run {run}"
        );
    }
    let plain = places(&w, &roots);
    let c = w.run_under(&roots, allow_holes);
    assert_eq!(
        moved(&plain, &places(&w, &roots), &roots),
        [""; 0],
        "the run under the flag after it"
    );
    // (and they stand by the lines of the runs under the flag, which the plain runs have left, since they wrote nothing at those places)
    let said = told(&c);
    assert_eq!(
        (of(&said, "H"), of(&said, "UH")),
        (Stands, Stands),
        "{said:?}"
    );
}

/// TWO RUNS AT ONE TIME, one of each kind. The plain run has written its file in part for what rests on a hole, and before it makes its lines the run under the flag puts a whole file of the same
/// text at that place. The plain run makes no line of that file: its line would say that the module was admitted.
#[test]
fn no_line_is_made_of_a_file_that_another_run_has_put_over_the_one_written() {
    let (texts, roots) = ([("H", HOLED), ("UH", USES_THE_HOLE)], ["H", "UH"]);
    let other = World::memory("put-over-by", &texts);
    other.run_under(&roots, allow_holes);
    let whole = places(&other, &["UH"]).remove(0).expect("it has a file");
    let w = World::memory("put-over", &texts);
    MEDDLE.set(Some(("UH", w.cache(WITH).path_of("UH"), whole)));
    w.with_the_record(&roots, plainly);
    assert!(!head(&w, "UH").in_part(), "PREMISE");
    let next = w.with_the_record(&roots, plainly).checked;
    assert!(!next.module("UH").expect("reported").accepted());
}

// ------------------------------------------------------------------------------------------------ what is never kept

/// Under a limit of `N` steps for each task.
fn steps<const N: u64>(opts: CheckOptions) -> CheckOptions {
    let limits = antt_terms::store::Limits {
        max_steps: N,
        ..opts.limits
    };
    CheckOptions { limits, ..opts }
}

/// Under a limit of `N` bytes for each task's values.
fn bytes<const N: u64>(opts: CheckOptions) -> CheckOptions {
    let limits = opts.limits.with_max_bytes(N);
    CheckOptions { limits, ..opts }
}

const OVER_A_DATA_TYPE: [(&str, &str); 3] = [
    (
        "L",
        "pub data N : Type 0 where\n  z : N\n  s : Unit {0} → N → N\n",
    ),
    ("U", "from L use N\n\nabbrev pub n : Type 0\nn = N\n"),
    ("V", "from U use n\n\nabbrev pub v : Type 0\nv = n\n"),
];

/// The first of `limits` that the data type meets, with plain skips above it. (Which that is moves with what they cost.)
fn met_by_the_data_type(limits: &[Under], verdict: Verdict) -> Under {
    let plain = crate::incr::reuse::is_plainly_skipped;
    let met = |(at, under): &(usize, &Under)| {
        let w = World::memory(&format!("which-{verdict:?}-{at}"), &OVER_A_DATA_TYPE);
        let c = w.fresh(&names(&OVER_A_DATA_TYPE), **under);
        let of = |name: &str| c.module(name).expect("reported");
        of("L").verdict() == verdict && ["U", "V"].iter().all(|it| of(it).decls.iter().all(plain))
    };
    let found = limits.iter().enumerate().find(met);
    *found.expect("PREMISE: at some limit that is so").1
}

/// A REFUSAL AT THE MEMORY LIMIT is never kept, nor is a skip that rests on one. The module that met the limit gets a mark; so what reads it
/// has no file, however plain its skip; so nothing of the chain is taken from a file in any run, and with room all is accepted at once. The files that
/// were made with room get no mark, also where the module below them has been edited since.
#[test]
fn a_refusal_at_the_memory_limit_and_what_rests_on_it_are_made_again_in_every_run() {
    let limits: [Under; 6] = [
        bytes::<64>,
        bytes::<256>,
        bytes::<512>,
        bytes::<1024>,
        bytes::<2048>,
        bytes::<4096>,
    ];
    let under = met_by_the_data_type(&limits, Verdict::MemoryLimit);
    let roots = names(&OVER_A_DATA_TYPE);
    let mut w = World::memory("at-a-limit", &OVER_A_DATA_TYPE);
    for run in 1..=3 {
        let c = w.run_under(&roots, under);
        assert_eq!(told(&c), all(&roots, Refused), "run {run}");
        for name in roots {
            assert!(head(&w, name).source_only, "{name}, run {run}");
        }
    }
    assert!(w.run_under(&roots, plainly).accepted());
    w.set("L", &format!("{}-- edited\n", OVER_A_DATA_TYPE[0].1));
    w.run_under(&roots, under);
    let marks = ["L", "U", "V"].map(|name| head(&w, name).source_only);
    assert_eq!(marks, [true, false, false]);
}

/// A file in part that was made under other limits gives way, so that what stands above a refusal is not made again in every run. One run is enough, also for `Q`, whose import `A` has a whole
/// file of the other limits.
#[test]
fn a_file_in_part_gives_way_to_one_made_under_other_limits() {
    let texts = [
        ("B", "pub b : Unit {0}\nb = Type 0\n"),
        (
            "P",
            "from B use b\n\np : Unit {0}\np = b\n\npub q : Type 1\nq = Type 0\n",
        ),
        ("A", "from P use q\n\npub a : Type 1\na = q\n"),
        (
            "Q",
            "from A use a\nfrom B use b\n\np : Unit {0}\np = b\n\npub q : Type 1\nq = a\n",
        ),
    ];
    let others: [Under; 3] = [steps::<60_000>, steps::<100_000_000>, bytes::<{ 16 << 30 }>];
    for (n, other) in others.into_iter().enumerate() {
        let w = World::memory(&format!("in-part-gives-way-{n}"), &texts);
        w.run_under(&names(&texts), other);
        w.run_under(&names(&texts), plainly);
        let c = w.run_under(&names(&texts), plainly);
        for name in ["P", "A", "Q"] {
            let origin = &c.module(name).expect("reported").origin;
            assert!(origin.taken_from_its_file().is_some(), "{name}, {n}");
        }
    }
}

/// A refusal at the STEP limit is kept under that very limit. It keeps its class, so does what waits on it, and a note says that it is an earlier check's. With room all is accepted at once.
#[test]
fn a_refusal_at_the_step_limit_is_kept_under_that_limit() {
    let limits: [Under; 6] = [
        steps::<4>,
        steps::<8>,
        steps::<16>,
        steps::<32>,
        steps::<64>,
        steps::<128>,
    ];
    let under = met_by_the_data_type(&limits, Verdict::StepLimit);
    let roots = names(&OVER_A_DATA_TYPE);
    let w = World::memory("at-the-step-limit", &OVER_A_DATA_TYPE);
    for kept in [false, true, true] {
        let c = w.run_under(&roots, under);
        let verdicts = crate::session::verdicts_among(&c.modules);
        assert_eq!(verdicts, [Verdict::StepLimit; 3]);
        let l = c.module("L").expect("reported");
        let notes = l.decls.iter().flat_map(|d| &d.notes);
        let told = notes.filter(|(_, words)| words == crate::session::MET_EARLIER);
        assert_eq!((refusals_kept(l), told.count()), (kept, usize::from(kept)));
    }
    assert!(w.run_under(&roots, plainly).accepted());
}

/// The step ceiling of a tactic's call is no limit of the run. A refusal at it is kept like any other, and what reads the module has its file.
#[test]
fn a_refusal_at_a_calls_ceiling_is_kept() {
    let many = format!("{}s z{}", "dbl (".repeat(27), ")".repeat(27));
    let away = format!(
        "pub data N : Type 0 where\n  z : N\n  s : N → N\n\nabbrev dbl : N → N\ndbl z = z\ndbl (s n) = s (s (dbl n))\n\n\
         abbrev spin : N → N\nspin z = s z\nspin (s n) = spin n\n\ndata Q : N → Type 0 where\n  q : (n : N) → Q (s n)\n\n\
         q-s : (n : N) → Q (s n)\nq-s n = q n\n\nruns-away : Q (spin ({many}))\nruns-away = search q-s\n"
    );
    let texts = [
        ("A", &away[..]),
        ("R", "from A use N\n\nabbrev pub n : Type 0\nn = N\n"),
    ];
    let (w, roots) = (World::memory("at-a-ceiling", &texts), names(&texts));
    for kept in [false, true] {
        let c = w.run_under(&roots, plainly);
        let a = c.module("A").expect("reported");
        let said = (a.decls.iter().flat_map(|d| &d.errors)).map(|e| e.words().into_owned());
        assert!(said.into_iter().any(|it| it.contains("broke off")));
        assert_eq!(
            (a.verdict(), refusals_kept(a)),
            (Verdict::RejectedUser, kept)
        );
        assert!(!head(&w, "R").source_only);
    }
}

/// Nor is there a file in part where a group only FELT a limit.
/// What the module holds is known for that limit alone. Such a module gets no file in part where something else in it is refused. (Where the limit
/// is only felt is looked for, a hundred steps at a time.)
#[test]
fn a_module_that_felt_a_limit_has_no_file_in_part() {
    let feels = crate::tests::carried::FEELS;
    let felt = &format!(
        "pub data M : Type 0 where\n  a b : M\n{feels}\nabbrev pub bad : Type 0\nbad = Type 0\n"
    );
    let reader = "from F use M, a\n\nabbrev pub m : M\nm = a\n";
    let room = std::env::temp_dir().join(format!("antt-in-part-felt-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&room);
    let under = |steps: Option<u64>, dir: PathBuf| {
        let texts = World::by_name(&[("F", felt), ("R", reader)]);
        antt_terms::with_large_stack(move |stack| {
            let on = CheckOptions::on(stack);
            let opts = CheckOptions {
                cache: Some(Cache { dir, threads: 0 }),
                limits: steps.map_or(on.limits, |n| on.limits.with_max_steps(n)),
                ..on
            };
            let mut texts = MemoryModules(texts.into_iter().collect());
            check_modules(&["F".to_string(), "R".to_string()], &mut texts, opts)
                .expect("the session opens")
        })
    };
    // (nothing met the limit, and a group felt it)
    let only_felt = |c: &LibraryChecked| {
        let f = c.module("F").expect("reported");
        let refused: Vec<&str> = (f.decls.iter().filter(|d| d.status != Status::Admitted))
            .map(|d| d.name.as_str())
            .collect();
        let felt = f.group_records.iter().any(|g| g.felt_the_limit);
        refused == ["bad"] && f.verdict() == Verdict::RejectedUser && felt
    };
    let limits = (0..400).map(|i| 500 + 100 * i);
    let (limit, c) = (limits.map(|l| (l, under(Some(l), room.join(l.to_string())))))
        .find(|(_, c)| only_felt(c))
        .expect("no step limit from 500 to 40,400 is only felt");
    let head = |dir: &Path, name: &str| {
        let bytes = std::fs::read(dir.join(format!("{name}.oantt"))).expect("a file lies there");
        crate::artifact::Header::parse(&bytes).expect("it has a head")
    };
    let dir = room.join(limit.to_string());
    assert!(head(&dir, "F").source_only && head(&dir, "R").source_only);
    assert!(c.module("R").expect("reported").accepted());
    // (PREMISE: with room it has one, and its reader a whole file)
    let roomy = room.join("room");
    under(None, roomy.clone());
    assert_eq!(head(&roomy, "F").refused, ["bad"]);
    assert!(!head(&roomy, "R").source_only && !head(&roomy, "R").in_part());
    let _ = std::fs::remove_dir_all(&room);
}

/// RUNS UNDER LOWER LIMITS over a directory that holds files in part, and plain runs between them. Each says what a fresh run under its own limits says, which [`World::run_under`] holds. Under the
/// lowest of these limits the failing proof is no longer refused by its type: it meets the limit, and so what waited for a refusal of the user's now waits for a limit. A skip that was kept from the plain
/// run would bring the right words and the wrong class. And such a run UNMAKES NOTHING: it can give the failing module no file in part, but it puts no mark over the one that lies there, nor over any
/// file above it, as it puts none over a whole file that was made under higher limits. So the next plain run makes nothing again but the failing module.
#[test]
fn a_run_under_lower_limits_puts_no_mark_over_a_file_in_part_or_above_one() {
    let w = World::memory("lower-limits", &LOOP);
    let roots = names(&LOOP);
    w.run(&roots);
    w.run(&roots);
    let limits: [(u64, Under); 6] = [
        (1, steps::<1>),
        (4, steps::<4>),
        (16, steps::<16>),
        (40, steps::<40>),
        (64, steps::<64>),
        (1024, steps::<1024>),
    ];
    for (limit, under) in limits {
        for _ in 0..2 {
            w.run_under(&roots, under);
            for name in roots {
                assert!(
                    !head(&w, name).source_only,
                    "{limit} steps: a mark lies at the place of {name}"
                );
            }
        }
        let said = w.run(&roots);
        for (name, how) in &said {
            match name.as_str() {
                "A" => assert_eq!(*how, Refused, "after {limit} steps"),
                _ => assert!(
                    kept(*how) || stands(*how),
                    "after {limit} steps {name} is made again: {said:?}"
                ),
            }
        }
        assert_eq!(of(&w.run(&roots), "S"), StandsInPart, "after {limit} steps");
    }
}

/// Nor is anything kept of a module in which A PANIC WAS CAUGHT: a fault of antt's own says nothing of the text. `S` has a plain skip. While a fault is planted in another declaration of it,
/// it gets a mark, is made again in every run, and what reads it has no file. With the fault gone it is as it ever was.
#[test]
fn nothing_is_kept_of_a_module_in_which_a_panic_was_caught() {
    let w = World::memory("caught", &LOOP);
    let roots = names(&LOOP);
    let planted = crate::session::Fault {
        declaration: "fine".to_string(),
        at: crate::session::FaultAt::Body,
    };
    FAULT.set(Some(planted));
    for run in 1..=3 {
        let c = w.run_under(&roots, plainly);
        let s = c.module("S").expect("reported");
        assert_eq!(how(s), Refused, "run {run}");
        assert_eq!(s.caught.len(), 1, "PREMISE: the panic was caught");
        assert!(head(&w, "S").source_only, "run {run}");
        for name in ["K", "K2"] {
            assert!(head(&w, name).source_only, "{name}, run {run}");
            assert!(
                matches!(of(&told(&c), name), Made | Refused),
                "{name}, run {run}"
            );
        }
        // (beside it all is as in the loop)
        assert_eq!(
            of(&told(&c), "S1"),
            if run == 1 { Refused } else { StandsInPart }
        );
    }
    FAULT.set(None);
    w.run(&roots);
    let said = w.run(&roots);
    assert_eq!(
        (of(&said, "S"), of(&said, "K"), of(&said, "K2")),
        (StandsInPart, Stands, StandsInPart)
    );
}

/// Nor of a module for which antt's two readings of its names differ: the scope check refuses `sr` at a name that is nowhere, and so never reads the whole path behind it, which the reading ahead
/// has read. Such a module gets a mark that says no more than that it was not admitted. (With a file in part it would fall into the arm for an admitted module whose readings
/// differ, and leave a sticky mark that asks the user to report a bug.) The mark is not sticky: a mend is taken up at once.
#[test]
fn a_scope_refusal_with_a_path_behind_it_leaves_a_plain_mark() {
    let refused =
        "abbrev pub ok3 : Type 1\nok3 = Type 0\n\nabbrev pub sr : Type 1\nsr = nowhere D2.n\n";
    let texts = [
        ("D2", "abbrev pub n : Type 1\nn = Type 0\n"),
        ("T3", refused),
        (
            "U3",
            "from T3 use ok3\n\nabbrev pub u3 : Type 1\nu3 = ok3\n",
        ),
    ];
    let mut w = World::memory("path-behind", &texts);
    let roots = names(&texts);
    for run in 1..=3 {
        let c = w.run_under(&roots, plainly);
        let origin = &c.module("T3").expect("reported").origin;
        assert!(
            matches!(origin, ModuleOrigin::SourceOnly(why) if why.starts_with("Unadmitted")),
            "run {run}: {origin:?}"
        );
        let origin = &c.module("U3").expect("reported").origin;
        assert!(
            matches!(origin, ModuleOrigin::SourceOnly(why) if why.starts_with("ImportFromSource")),
            "run {run}: {origin:?}"
        );
    }
    w.set("T3", &refused.replace("nowhere D2.n", "D2.n"));
    assert!(w.run_under(&roots, plainly).accepted());
    assert_eq!(w.run(&roots), all(&roots, Stands));
}

// ------------------------------------------------------------------------------------------------ a record or a file that cannot be read

/// What a line says is read before the loop, and a root whose line cannot be read is visited: it does not stand with fewer rows, which would read as admitted. Here the record's bytes are
/// changed wherever a list of reports begins, and its sum is made anew: so the record is read, and the `skipped` string of each line that has one is no list. The run visits those roots, has their rows from
/// their files, and makes the lines anew.
#[test]
fn a_root_whose_skipped_rows_cannot_be_read_from_its_line_is_visited() {
    let w = World::memory("unreadable-skips", &LOOP);
    let roots = names(&LOOP);
    let cold = w.run_under(&roots, plainly);
    w.run(&roots);
    let mut bytes = std::fs::read(w.record()).expect("the record");
    let body = bytes.len() - 8;
    // (long enough that no hash in the record holds it by chance)
    let list = br#"[{""#;
    let lists: Vec<usize> = (0..body - 3)
        .filter(|&at| bytes[at..at + 3] == *list && bytes[at + 3].is_ascii_lowercase())
        .collect();
    assert!(
        lists.len() >= 3,
        "PREMISE: each of the three modules with skips alone has a list on its line"
    );
    for at in lists {
        bytes[at] = b'(';
    }
    let sum = crate::judged::sum(&bytes[..body]);
    bytes[body..].copy_from_slice(&sum.to_le_bytes());
    std::fs::write(w.record(), bytes).expect("written");
    let c = w.with_the_record(&roots, plainly).checked;
    let said = told(&c);
    for name in ["S", "S1", "K2"] {
        assert_eq!(of(&said, name), UnopenedInPart, "{said:?}");
        let (now, first) = (c.module(name), cold.module(name));
        assert_eq!(
            amiss(now.expect("reported")),
            amiss(first.expect("reported")),
            "{name}"
        );
    }
    for name in ["Q", "K", "I", "D"] {
        assert_eq!(of(&said, name), Stands, "{said:?}");
    }
    // (and that run has made the lines anew)
    let said = told(&w.with_the_record(&roots, plainly).checked);
    for name in ["S", "S1", "K2"] {
        assert_eq!(of(&said, name), StandsInPart, "{said:?}");
    }
}

/// Changes the value of the head line `key` of the checked file of `module`, in both directories, and makes the file's sums anew, as whoever can write the directory can. `change` is handed the
/// value as JSON; if it leaves `null`, the line goes. The records go too: with its line a module would stand, and its file would not be looked at.
fn forge(w: &World, module: &str, key: &str, change: impl Fn(&mut serde_json::Value)) {
    for which in [WITH, WITHOUT] {
        let path = w.cache(which).path_of(module);
        let bytes = std::fs::read(&path).expect("a file");
        let begins = format!("\n--@ {key} ");
        let at = (bytes.windows(begins.len())).position(|at| at == begins.as_bytes());
        let line = at.unwrap_or_else(|| panic!("{module} has no {key} line")) + 1;
        let from = line + begins.len() - 1;
        let upto = from + (bytes[from..].iter().position(|&b| b == b'\n')).expect("its end");
        let mut value = serde_json::from_slice(&bytes[from..upto]).expect("JSON");
        change(&mut value);
        let changed = match value {
            serde_json::Value::Null => [&bytes[..line], &bytes[upto + 1..]].concat(),
            value => [&bytes[..from], value.to_string().as_bytes(), &bytes[upto..]].concat(),
        };
        let resealed = crate::artifact::resealed(&changed).expect("sealed anew");
        std::fs::write(&path, resealed).expect("written");
        super::super::without_the_record(&w.cache(which).dir);
    }
}

/// A file in part whose `skipped` line does not say what such a line is to say is treated as a damaged file: the module is made from its text, and tells its rows anew. Each change here is made to
/// the file as it lies, and its sums are made anew, so that only the line's own reader can refuse it.
#[test]
fn a_skipped_line_that_is_not_what_it_is_to_be_is_not_gone_by() {
    use serde_json::{Value, json};
    let texts = [("A", FAILS), ("S", USES_BAD)];
    let roots = names(&texts);
    type Change = fn(&mut Value);
    let changes: [(&str, Change); 7] = [
        ("no row", |rows| *rows = json!([])),
        ("a row with no mention", |rows| {
            rows[0]["mentions"] = json!([])
        }),
        ("a mention at a place past the text", |rows| {
            rows[0]["mentions"][0][0] = json!([100_000, 100_001])
        }),
        ("a mention of no name", |rows| {
            rows[0]["mentions"][0][1] = Value::Null
        }),
        ("a signature that got nowhere known", |rows| {
            rows[0]["signature"] = json!("nothing")
        }),
        ("an axiom", |rows| rows[0]["axiom"] = json!(true)),
        ("a note beside the skip", |rows| {
            rows[0]["notes"] = json!([[[0, 1], "derived", "words"]])
        }),
    ];
    for (nth, (what, change)) in changes.into_iter().enumerate() {
        let w = World::memory(&format!("bad-line-{nth}"), &texts);
        let cold = w.run_under(&roots, plainly);
        forge(&w, "S", "skipped", change);
        let c = w.run_under(&roots, plainly);
        let s = c.module("S").expect("reported");
        assert_eq!(how(s), Refused, "{what}");
        assert_eq!(
            amiss(s),
            amiss(cold.module("S").expect("reported")),
            "{what}"
        );
        assert_eq!(
            of(&w.run(&roots), "S"),
            StandsInPart,
            "{what}: the file is written anew"
        );
    }
}

/// The two lines of a file in part, as the reader of a head takes them: each at most once; each a list with something in it, since a file with nothing to state has no such line. A head with
/// neither is a whole file's.
#[test]
fn the_two_lines_of_a_file_in_part_are_read_strictly() {
    let with = |lines: &str| {
        let text = format!(
            "--@ antt-checked {}\n--@ kernel k\n--@ module M\n--@ library \n--@ source sha256:00\n--@ content sha256:00\n--@ exports sha256:00 sha256:00\n--@ imports-written \n--@ declarations 0\n--@ limits steps 1 bytes 1 nodes 1\n--@ natives \n--@ holes []\n--@ axioms []\n--@ rests-on []\n{lines}--@ notes []\n--@ reads incomplete\n--@ head sha256:ff\n--@ digest sha256:ff\n--@ body 0\n",
            crate::artifact::FORMAT
        );
        crate::artifact::Header::parse(text.as_bytes())
    };
    let whole = with("").expect("a head");
    assert!(!whole.in_part() && whole.skipped.is_none() && whole.refused.is_empty());
    assert_eq!(whole.skipped_rows("").map(|rows| rows.len()), Ok(0));
    let refused = with("--@ refused [\"a\",\"b\"]\n").expect("a head");
    assert!(refused.in_part() && refused.skipped.is_none());
    assert_eq!(refused.refused, ["a", "b"]);
    assert!(with("--@ skipped [{}]\n").expect("a head").in_part());
    for (lines, says) in [
        (
            "--@ refused [\"a\"]\n--@ refused [\"b\"]\n",
            "two refused lines",
        ),
        ("--@ refused []\n", "bad refused line: an empty list"),
        ("--@ refused {}\n", "bad refused line"),
        ("--@ refused [1]\n", "bad refused line"),
        ("--@ skipped [{}]\n--@ skipped [{}]\n", "two skipped lines"),
        (
            "--@ skipped []\n",
            "bad skipped line: not a list, or an empty one",
        ),
        (
            "--@ skipped {}\n",
            "bad skipped line: not a list, or an empty one",
        ),
        ("--@ skipped [\n", "bad skipped line"),
    ] {
        let refusal = with(lines).expect_err(lines);
        assert!(refusal.contains(says), "{lines}: {refusal}");
    }
    // (a row that is no report is refused where the rows are asked for)
    let unreadable = with("--@ skipped [{}]\n").expect("a head").skipped_rows("");
    assert!(
        unreadable
            .expect_err("no report")
            .contains("the skipped line")
    );
}

/// NOTHING COMES IN UNADMITTED AND UNREPORTED. Each row of a checked file's interface that stands for nothing in the kernel must be of a declaration that the `skipped` line or the `refused` line
/// names, as each definition with no body must be on the holes line or the axioms line. The writer asks that of every file that it writes, and whoever LOADS a file asks it first. Two files are forged
/// here, and sealed anew. A file in part loses its `refused` line: it would read as the file of a module in which nothing but a skip is amiss, the module would be taken from it, and the refusal would never
/// be told again. A whole file has one row turned into a row that stands for nothing: its readers would be skipped for a declaration that no report names. A run that loads such a file refuses
/// it. No honest run writes one, so that run stops the module and says that antt is at fault; it retires the file, and the run after that says what a fresh run says.
///
/// (The runs here want the session, so that the file is loaded. A file that is left unopened is believed as its writer left it, as it is for its axioms: the rows lie behind the head, and a
/// module that stands has no file read at all. The guard is against a slip of antt's own writer, not against whoever can write the cache directory.)
#[test]
fn a_row_that_stands_for_nothing_and_that_neither_line_names_is_refused_on_load() {
    use serde_json::{Value, json};
    let roots = ["A", "Q", "S"];
    // the run that meets the forged file of `A`, over each of the two directories: the module is not taken from it
    let meets_it = |w: &World| {
        for c in [
            w.with_the_record(&roots, session_wanted),
            w.without_the_record(&roots, session_wanted),
        ] {
            let a = c.checked.module("A").expect("reported");
            assert!(a.origin.taken_from_its_file().is_none(), "{:?}", a.origin);
            let stop = a.stopped.as_ref().expect("it is stopped").words();
            assert!(stop.contains("stands for nothing in the kernel"), "{stop}");
        }
    };
    // the refused line goes
    let texts = [("A", FAILS), ("Q", USES_GOOD), ("S", USES_BAD)];
    let w = World::memory("refused-line-gone", &texts);
    w.run_under(&roots, session_wanted);
    forge(&w, "A", "refused", |names| *names = Value::Null);
    assert!(
        head(&w, "A").refused.is_empty() && head(&w, "A").in_part(),
        "PREMISE"
    );
    meets_it(&w);
    assert!(
        head(&w, "A").source_only,
        "the forged file still lies there"
    );
    let c = w.run_under(&roots, session_wanted);
    assert_eq!(how(c.module("A").expect("reported")), Refused);
    // a row of a whole file
    let texts = [("A", MENDED), ("Q", USES_GOOD), ("S", USES_BAD)];
    let w = World::memory("row-forged", &texts);
    assert!(w.run_under(&roots, session_wanted).accepted());
    forge(&w, "A", "interface", |interface| {
        let rows = interface["globals"].as_array_mut().expect("rows");
        let row = rows.iter_mut().find(|row| row["name"] == "bad");
        row.expect("the row")["kernel"] = json!({"unadmitted": true});
    });
    meets_it(&w);
    assert!(
        head(&w, "A").source_only,
        "the forged file still lies there"
    );
    let c = w.run_under(&roots, session_wanted);
    assert!(c.accepted(), "{:?}", told(&c));
}

/// An error that belongs to no declaration's report, here a clause with no signature behind the clauses of `ok`, is a refusal of the module's own: the module has a file in part, and every
/// run tells the error. What rests on `ok`, which goes down with the stray clause, stands in part; what reads the rest stands whole.
#[test]
fn a_module_with_a_stray_clause_has_a_file_in_part() {
    let texts = [
        (
            "A",
            "pub data N : Type 0 where\n  z : N\n\npub ok : N\nok = z\n\nloose = z\n",
        ),
        ("B", "from A use N, ok\n\npub b : N\nb = ok\n"),
        ("C", "from A use N, z\n\npub c : N\nc = z\n"),
    ];
    let w = World::memory("stray-clause", &texts);
    let roots = names(&texts);
    assert_eq!(
        w.run(&roots),
        these(&[("A", Refused), ("B", Refused), ("C", Made)])
    );
    assert!(!head(&w, "A").refused.is_empty() && !head(&w, "A").source_only);
    for run in 2..=3 {
        assert_eq!(
            w.run(&roots),
            these(&[("A", Refused), ("B", StandsInPart), ("C", Stands)]),
            "run {run}"
        );
    }
}

/// `B` passes on a refused definition of `A` that is marked `pattern` or `instance`, and then declares one of that name itself. That is another row: the file of `C`,
/// which passes it on, names the row's module; and `E` brings the name from both.
#[test]
fn a_refused_row_with_a_mark_is_told_apart_by_its_module() {
    for mark in ["pattern", "instance"] {
        let refused = format!("\n{mark} abbrev pub nah : N\nnah = N\n");
        let up = "from C use N, g\n\npub h : N\nh = g\n";
        let texts = [
            (
                "A",
                &*format!("pub data N : Type 0 where\n  z : N\n{refused}"),
            ),
            ("B", "pub from A use N, z\nunfoldable pub from A use nah\n"),
            ("C", "pub from B use N, z, nah\n\npub g : N\ng = z\n"),
            ("D", up),
            ("E", "pub from A use nah\npub from B use nah\n"),
        ];
        let mut w = World::memory(&format!("refused-{mark}"), &texts);
        let roots = names(&texts);
        assert_eq!(of(&w.run(&roots), "E"), Made, "{mark}");
        w.set("B", &format!("pub from A use N, z\n{refused}"));
        w.set("D", &format!("{up}-- a comment\n"));
        let told = w.run(&roots);
        assert_eq!([of(&told, "C"), of(&told, "E")], [Made, Refused], "{mark}");
    }
}

// ------------------------------------------------------------------------------------------------ a walk

/// The pieces of which the walk's modules are made, each with the texts that it can have, the first at the start.
const PIECES: [(&str, &[&str]); 22] = [
    // (an instance whose value rests on the failing proof, and a definition that finds it by instance search)
    (
        "A.class",
        &[
            "",
            "pub record Cl : Type 0 where\n  pub v : N\n\nabbrev pub get : ⦃c : Cl⦄ → N\nget ⦃c⦄ = c.v\n\ninstance abbrev pub i : Cl\ni = record { v = bad }\n",
            "pub record Cl : Type 0 where\n  pub v : N\n\nabbrev pub get : ⦃c : Cl⦄ → N\nget ⦃c⦄ = c.v\n\nabbrev pub i : Cl\ni = record { v = bad }\n",
        ],
    ),
    ("C.look", &["", "pub look : N\nlook = l.A.get\n"]),
    (
        "A.good",
        &[
            "pub good : N\ngood = z\n",
            "good : N\ngood = z\n",
            "",
            "pub good : N\ngood = s z\n",
        ],
    ),
    (
        "A.bad",
        &[
            "pub bad : N\nbad = N\n",
            "pub bad : N\nbad = s z\n",
            "bad : N\nbad = N\n",
            "",
            "pub bad : N → N\nbad n = n\n",
            "pub bad : N\nbad = nope\n",
            "pub bad : N\nbad = ?\n",
            "pub bad : N\nbad = z\n",
        ],
    ),
    (
        "A.worse",
        &[
            "pub worse : N\nworse = bad\n",
            "",
            "pub worse : N\nworse = good\n",
        ],
    ),
    ("A.ax", &["", "axiom ax : N\n"]),
    ("A.order", &["", "turned"]),
    (
        "A.rec",
        &[
            "",
            "pub record Rc : Type 0 where\n  f : N\n",
            "pub record Rc : Type 0 where\n  f : bad\n",
        ],
    ),
    ("A.comment", &["", "-- a comment\n"]),
    (
        "C.use",
        &[
            "from l.A use N, bad, good\n",
            "from l.A use N, good\n",
            "from l.A use N, bad\n",
            "from l.A use N\n",
            "from l.P use bad\nfrom l.A use N, good\n",
            "from l.A use N, bad, good, i\n",
        ],
    ),
    (
        "C.y",
        &[
            "pub y : N\ny = bad\n",
            "pub y : N\ny = l.A.bad\n",
            "pub y : N\ny = good\n",
            "pub y : N\ny = N\n",
            "pub y : N\ny = l.A.s bad\n",
            "pub y : N\ny = l.A.worse\n",
        ],
    ),
    (
        "C.c0",
        &[
            "pub c0 : N\nc0 = l.A.good\n",
            "",
            "pub c0 : N\nc0 = l.A.z\n",
        ],
    ),
    (
        "C.w",
        &[
            "",
            "pub w : N\nw = go bad\n  where\n    go : N → N\n    go n = n\n",
        ],
    ),
    ("C.comment", &["", "-- a comment\n"]),
    (
        "D.use",
        &[
            "from l.A use N\nfrom l.C use y\n",
            "from l.A use N\n",
            "from l.A use N\nfrom l.C use y, c0\n",
        ],
    ),
    (
        "D.z",
        &[
            "pub z1 : N\nz1 = y\n",
            "pub z1 : N\nz1 = l.C.y\n",
            "pub z1 : N\nz1 = l.A.z\n",
            "pub z1 : N\nz1 = l.C.c0\n",
        ],
    ),
    ("D.comment", &["", "-- a comment\n"]),
    (
        "E.use",
        &["from l.D use z1\n", "", "from l.D use z1\nfrom l.C use y\n"],
    ),
    (
        "E.e",
        &[
            "pub e : Type 1\ne = Type 0\n",
            "pub e : l.A.N\ne = z1\n",
            "pub e : l.A.N\ne = l.D.z1\n",
        ],
    ),
    (
        "P.text",
        &[
            "pub from l.A use bad\n",
            "pub from l.A use bad, good\n",
            "",
            "from l.A use good\n",
        ],
    ),
    ("F.there", &["", "it is"]),
    (
        "F.text",
        &[
            "from l.C use y\n\npub f : l.A.N\nf = y\n",
            "from l.E use e\n",
            "pub f : Type 1\nf = Type 0\n",
        ],
    ),
];

/// The modules of the walk where the piece number `k` has its text number `at[k]`; `None`: the module has no text.
fn made_of(at: &[usize; 22]) -> [(&'static str, Option<String>); 6] {
    let piece = |name: &str| {
        let k = (PIECES.iter().position(|(piece, _)| *piece == name)).expect("a piece");
        PIECES[k].1[at[k]]
    };
    let joined = |pieces: &[&str]| -> String {
        let there: Vec<&str> =
            (pieces.iter().map(|p| piece(p)).filter(|t| !t.is_empty())).collect();
        there.join("\n")
    };
    let a = match piece("A.order") {
        "" => joined(&["A.good", "A.bad", "A.worse", "A.ax", "A.rec", "A.class"]),
        _ => joined(&["A.worse", "A.bad", "A.good", "A.ax", "A.rec", "A.class"]),
    };
    let data = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\n";
    [
        ("l.A", Some(format!("{}{data}{a}", piece("A.comment")))),
        (
            "l.C",
            Some(format!(
                "{}{}\n{}",
                piece("C.comment"),
                piece("C.use"),
                joined(&["C.c0", "C.y", "C.w", "C.look"])
            )),
        ),
        (
            "l.D",
            Some(format!(
                "{}{}\n{}",
                piece("D.comment"),
                piece("D.use"),
                piece("D.z")
            )),
        ),
        ("l.E", Some(format!("{}\n{}", piece("E.use"), piece("E.e")))),
        ("l.P", Some(piece("P.text").to_string())),
        (
            "l.F",
            (!piece("F.there").is_empty()).then(|| piece("F.text").to_string()),
        ),
    ]
}

/// A WALK AROUND A FAILING PROOF, made by a fixed rule. Six small modules: one with the proof, a chain of three above it, one that passes the proof's name on, and one that comes and goes. Each step
/// gives one to three pieces of them another of their texts: the proof is mended, broken in another way, made private, given another type, a hole, or taken away; its users name it by a `use`
/// line, by a path, through the module that passes it on, or not at all; declarations change places; comments come and go. Then all the modules are checked, or some. Now and then the record is
/// taken away, or the check allows holes, has a low step limit, or wants the session. [`World::run_under`] holds every step to the road without the record and to a fresh run, row by row. The test itself
/// sees to it that the walk has runs in which a module is taken from a file in part, on each of the three roads.
#[test]
fn a_walk_around_a_failing_proof_says_what_a_fresh_run_says() {
    let met = walk_around(815, 150);
    assert!(
        met.iter().all(|&runs| runs >= 5),
        "runs with a module that stood in part, was left unopened in part, was loaded in part: {met:?}"
    );
}

/// The same walk from sixteen other starts, each of three hundred steps.
#[test]
#[ignore = "it takes minutes of processor time: run it after a change to what crates/antt-elab/src/session/checking.rs, crates/antt-elab/src/session/files.rs or crates/antt-elab/src/session/standing.rs does with a checked file in part"]
fn longer_walks_around_a_failing_proof_say_what_a_fresh_run_says() {
    let starts: Vec<u64> = (1..=16).collect();
    // (eight at a time)
    for some in starts.chunks(8) {
        std::thread::scope(|scope| {
            let walks: Vec<_> = (some.iter())
                .map(|&start| scope.spawn(move || walk_around(start, 300)))
                .collect();
            for walk in walks {
                if let Err(panic) = walk.join() {
                    std::panic::resume_unwind(panic);
                }
            }
        });
    }
}

/// The walk of `length` steps that begins at `start`. It gives the number of runs in which a module stood in part, of those in which one was left unopened in part, and of those in which one was loaded
/// in part.
fn walk_around(start: u64, length: usize) -> [usize; 3] {
    let mut at = [0; 22];
    let laid: Vec<(&str, String)> = (made_of(&at).into_iter())
        .filter_map(|(name, text)| Some((name, text?)))
        .collect();
    let laid: Vec<(&str, &str)> = laid.iter().map(|(name, text)| (*name, &text[..])).collect();
    // (a run under the flag files a module that has a hole beside its refusal, and the plain runs after it leave that file)
    let mut w = World::memory(&format!("walk-around-{start}"), &laid);
    // (a generator of the plainest kind: the same walk in every run of the test)
    let mut state = start;
    let mut next = |below: usize| {
        state = state
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        (state >> 33) as usize % below
    };
    /// Says where a walk was when a comparison failed.
    struct At(u64, std::cell::Cell<usize>, std::cell::RefCell<String>);
    impl Drop for At {
        fn drop(&mut self) {
            if std::thread::panicking() {
                eprintln!(
                    "the walk around a failing proof that begins at {} stopped at step {}, its pieces at {}",
                    self.0,
                    self.1.get(),
                    self.2.borrow()
                );
            }
        }
    }
    let place = At(start, Default::default(), Default::default());
    let every = ["l.A", "l.C", "l.D", "l.E", "l.P", "l.F"];
    w.run(&every);
    let mut met = [0; 3];
    for step in 0..length {
        for _ in 0..[1, 1, 1, 2, 3][next(5)] {
            let k = next(PIECES.len());
            at[k] = next(PIECES[k].1.len());
        }
        place.1.set(step);
        *place.2.borrow_mut() = format!("{at:?}");
        for (name, text) in made_of(&at) {
            match text {
                Some(text) => w.set(name, &text),
                None if w.has(name) => w.remove(name),
                None => {}
            }
        }
        // (two steps in three are over all the modules; the third over those that a mask picks)
        let mask = next(1 << every.len()) | 1 << next(every.len());
        let roots: Vec<&str> = (0..every.len())
            .filter(|k| step % 3 != 2 || mask & (1 << k) != 0)
            .map(|k| every[k])
            .collect();
        if next(10) == 0 {
            let _ = std::fs::remove_file(w.record());
        }
        let under: Under = match next(20) {
            0 | 1 => allow_holes,
            2 => steps::<60>,
            3 | 4 => session_wanted,
            _ => plainly,
        };
        let said = told(&w.run_under(&roots, under));
        for (road, met) in [StandsInPart, UnopenedInPart, LoadedInPart]
            .iter()
            .zip(&mut met)
        {
            *met += usize::from(said.iter().any(|(_, how)| how == road));
        }
    }
    met
}
