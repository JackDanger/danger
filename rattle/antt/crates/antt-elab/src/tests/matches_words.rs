// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words of a match's refusals (the matches specification, 18.8, test 2): what no text draws is shown here. One finding is built BY HAND for each code of
//! [`CODES`], and one more for each arm that changes the words. Each is held to the form of a refusal's words, and every sentence is pinned in a golden text, so that a reader sees each once
//! and a later change of a word shows in a diff. The samples lie in five files under `matches_words/`, by the specification's sections, each with its golden beside it; here is what they share.
//!
//! THE FORM. The finding says what cannot be done, why, and last where; it has no imperative. What to write is the advice: one imperative clause, with no capital and no full stop. The
//! command's lines put advice that bears FIRST (`report::laid_out`), so the first line, of `report::LINE` characters, says the kind, the place and what to write; and so such advice
//! stands by itself: it names what it speaks of, and does not point back to a sentence that comes after it ("that argument", "take it out").
//!
//! To renew the goldens: `ANTT_BLESS_MATCHES_WORDS=1 cargo test -p antt-elab --lib matches_words`; then READ THE DIFF.

use std::collections::{BTreeMap, BTreeSet};

use crate::matter::matches::{
    Asked, CODES, Call, Clause, ComparedAt, Entry, EntryKind, Equation, Form, HangsOn, NotBefore,
    Of, Premise, Rule, Sides, Skeleton, SkeletonHolds, SkeletonPlace, Stands, TypeOrValue, Valued,
};
use crate::matter::reason::Reason;
use crate::matter::type_mismatch::Finding as Mismatch;
use crate::matter::{Matter, NamedItem, Quoted, ShownTerm};
use crate::message::{Message, antt_syntax};
use crate::session::{CheckOptions, check_file_with};
use crate::span::Span;

mod cubes;
mod equations;
mod faults;
mod recursion;
mod tree;

// ---------------------------------------------------------------- the samples' data

/// The terms that the samples show, by their prints. A shown term is a copy of a core term, which no hand can build: each is HARVESTED from a small text that is refused with "expected type
/// `Stop`, but this has type `…`". Every name in a print is a variable of that text, over `Type 0`, so a print may read like a value.
const PRINTS: &[&str] = &[
    "ℕ",
    "Bool",
    "a",
    "suc a",
    "m",
    "suc m",
    "n",
    "k x",
    "g a",
    "fz n",
    "fs n i",
    "Fin (suc n)",
    "true",
    "false",
    "zero",
    "φ",
    "ψ",
    "ℕ × ℕ",
    "ℕ → ℕ",
    "T b",
];

struct Terms(BTreeMap<&'static str, ShownTerm>);

impl Terms {
    fn harvested() -> Terms {
        let (plain, unary, binary) = (
            "ℕ Bool a b i m n x true false zero φ ψ",
            "suc g k fz Fin T",
            "fs",
        );
        let mut text = "data Stop : Type 0 where\n  stop : Stop\n\n".to_string();
        for (k, print) in PRINTS.iter().enumerate() {
            text += &format!(
                "t{k} : ({plain} : Type 0) ({unary} : Type 0 → Type 0) ({binary} : Type 0 → Type 0 → Type 0) → ({print}) → Stop\n\
                 t{k} {plain} {unary} {binary} w = w\n\n"
            );
        }
        let text: &'static str = Box::leak(text.into_boxed_str());
        let checked = antt_terms::with_large_stack(move |stack| {
            check_file_with(text, CheckOptions::on(stack))
        });
        let harvest = PRINTS.iter().enumerate().map(|(k, print)| {
            let name = format!("t{k}");
            let d = (checked.decls.iter())
                .find(|d| d.name == name)
                .expect("declared");
            let e = d
                .errors
                .first()
                .unwrap_or_else(|| panic!("{name} is admitted"));
            let Some(Matter::TypeMismatch(finding)) = e.message.matter() else {
                panic!("{name}: {}", e.words())
            };
            let Mismatch::OfATerm { actual, .. } = &**finding else {
                panic!("{name}: {finding:?}")
            };
            assert_eq!(antt_syntax::part(&actual.part()), *print, "{name}");
            (*print, actual.clone())
        });
        Terms(harvest.collect())
    }

    fn t(&self, print: &str) -> ShownTerm {
        self.0
            .get(print)
            .unwrap_or_else(|| panic!("no sample prints `{print}`: add it to PRINTS"))
            .clone()
    }

    fn valued(&self, value: &str, ty: &str) -> Box<Valued> {
        Box::new(Valued {
            value: self.t(value),
            ty: self.t(ty),
        })
    }

    fn entry(&self, n: &str) -> Entry {
        Entry {
            name: Some(name(n)),
            ty: Some(self.t("ℕ")),
            kind: EntryKind::Variable,
            stands: None,
        }
    }

    /// An entry that stands at a pattern place of argument `argument`: that argument whole, or a part of its pattern; named by the text, or not.
    fn standing(&self, n: &str, argument: u32, whole: bool, named_in_the_text: bool) -> Entry {
        Entry {
            stands: Some(Stands {
                argument,
                whole,
                named_in_the_text,
                part_of: None,
            }),
            ..self.entry(n)
        }
    }

    /// A no of "lives before `before`", which hangs on `first`.
    fn not_before_of(&self, before: Entry, first: Entry) -> Box<NotBefore> {
        Box::new(NotBefore {
            before,
            hangs_on: Some(HangsOn {
                entry: first,
                typed_over_before: false,
            }),
            ..*self.not_before("a", None)
        })
    }

    fn boxed(&self, n: &str) -> Box<Entry> {
        Box::new(self.entry(n))
    }

    /// `suc m` = `n` at `ℕ`: two sides that differ, so that a swap shows.
    fn equation(&self) -> Box<Equation> {
        Box::new(Equation {
            ty: self.t("ℕ"),
            target: self.t("suc m"),
            scrutinee: self.t("n"),
            index: 1,
            path: Some(Vec::new()),
        })
    }

    fn demanded(&self) -> Box<ComparedAt> {
        let sides = Sides::Demanded {
            expected: self.t("true"),
            actual: self.t("false"),
        };
        Box::new(ComparedAt {
            sides,
            ty: Some(self.t("Bool")),
            reason: Reason(Vec::new()),
        })
    }

    fn either_way(&self) -> Box<ComparedAt> {
        let sides = Sides::EitherWay {
            one: self.t("suc m"),
            other: self.t("m"),
        };
        Box::new(ComparedAt {
            sides,
            ty: Some(self.t("ℕ")),
            reason: Reason(Vec::new()),
        })
    }

    /// A no of "lives before `before`", which hangs on `first`, once that has been sought.
    fn not_before(&self, before: &str, first: Option<&str>) -> Box<NotBefore> {
        Box::new(NotBefore {
            asked_of: TypeOrValue::Value,
            compared: *self.either_way(),
            before: self.entry(before),
            asked: *asked(Rule::Binder, Premise::OtherSide),
            hangs_on: first.map(|n| HangsOn {
                entry: self.entry(n),
                typed_over_before: false,
            }),
        })
    }
}

/// A variable's name, as a message's terms show it.
fn name(spelled: &str) -> NamedItem {
    NamedItem::made(None, None, spelled.to_string(), false)
}

/// A declared thing's.
fn declared(spelled: &str) -> NamedItem {
    NamedItem::made(
        Some(&format!("scratch.T.{spelled}")),
        None,
        spelled.to_string(),
        false,
    )
}

fn quoted(text: &str) -> Quoted {
    Quoted::of_the_source(Some(text.to_string()))
}

fn place() -> Span {
    Span::new(2, 6)
}

fn asked(rule: Rule, premise: Premise) -> Box<Asked> {
    Box::new(Asked { rule, premise })
}

fn clause(number: u32) -> Clause {
    Clause {
        at: place(),
        number,
    }
}

/// A call of `callee`; none: a hypothesis's name in an `elim` expression.
fn call(written: &str, callee: Option<&str>) -> Box<Call> {
    Box::new(Call {
        callee: callee.map(declared),
        at: place(),
        written: quoted(written),
    })
}

fn at(holds: SkeletonHolds) -> SkeletonPlace {
    SkeletonPlace {
        implicit: None,
        holds,
    }
}

fn var(n: &str) -> SkeletonPlace {
    at(SkeletonHolds::Variable {
        name: Some(name(n)),
    })
}

fn con(c: &str, parts: u32) -> SkeletonPlace {
    at(SkeletonHolds::Con {
        constructor: declared(c),
        parts,
        operator: false,
    })
}

fn skeleton(head: Option<&str>, columns: u32, places: Vec<SkeletonPlace>) -> Skeleton {
    Skeleton {
        head: head.map(declared),
        operator: false,
        arguments: columns,
        places,
    }
}

/// `f a (suc n)`, by clauses.
fn of_f() -> Box<Of> {
    let label = skeleton(Some("f"), 2, vec![var("a"), con("suc", 1), var("n")]);
    Box::new(Of {
        label,
        written_as: Form::Clauses,
    })
}

/// `elim (suc n)`: a case of an `elim` expression.
fn of_an_elim() -> Box<Of> {
    let label = skeleton(None, 1, vec![con("suc", 1), var("n")]);
    Box::new(Of {
        label,
        written_as: Form::LocalElim,
    })
}

/// What a sample's words are to have.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Advice {
    Bears,
    MayNotBear,
    /// antt is at fault, or could not tell, or no remedy is known
    None,
}

struct Sample {
    /// which arm it shows, for the golden's reader
    shows: &'static str,
    advice: Advice,
    matter: Matter,
}

fn sample(shows: &'static str, advice: Advice, finding: impl Into<Matter>) -> Sample {
    Sample {
        shows,
        advice,
        matter: finding.into(),
    }
}

/// Every code is shown in one of the five files, and nothing else is: so a code that is added must be shown too. Each is a match's refusal by the field, not by its code's first letters.
#[test]
fn every_code_of_a_match_is_built_and_no_other() {
    let s = Terms::harvested();
    let samples: Vec<Sample> = [
        tree::samples(&s),
        equations::samples(&s),
        recursion::samples(&s),
        cubes::samples(&s),
        faults::samples(&s),
    ]
    .into_iter()
    .flatten()
    .collect();
    let built: BTreeSet<&str> = samples.iter().map(|s| s.matter.code()).collect();
    let listed: BTreeSet<&str> = CODES.iter().copied().collect();
    assert_eq!(built, listed);
    // (it stood before this compiler, and keeps the fields that it had)
    let with_no_of = ["mutual-functions-in-different-universes"];
    for s in &samples {
        let code = s.matter.code();
        assert_eq!(
            s.matter.of_a_match().is_none(),
            with_no_of.contains(&code),
            "{code}"
        );
    }
}

// ---------------------------------------------------------------- the tests

/// What the command puts before a message on its first line: the kind and the place. (A long kind and a long path.)
const AROUND: usize = "error[IndexEquationNotSolved] src/Some/Module.antt:123:45: ".len();

/// Holds each of `samples` to the form of a refusal's words (the head of this file).
fn held_to_the_form(samples: Vec<Sample>) {
    let imperatives = [
        "declare", "write", "state", "take", "name", "match", "make", "give", "recurse", "pass",
        "put", "annotate", "let",
    ];
    let mut amiss = Vec::new();
    for s in samples {
        let (code, shows) = (s.matter.code(), s.shows);
        let message = Message::of(s.matter);
        let finding = message.finding();
        let advice = message.advice().map(antt_syntax::parts);
        let mut wrong = |what: &str| amiss.push(format!("{code} ({shows}): {what}"));
        let has = match (&advice, message.advice_may_not_bear()) {
            (None, _) => Advice::None,
            (Some(_), true) => Advice::MayNotBear,
            (Some(_), false) => Advice::Bears,
        };
        if has != s.advice {
            wrong(&format!(
                "{:?} is wanted of its advice, and it is {has:?}",
                s.advice
            ));
        }
        for verb in imperatives {
            let capital = verb[..1].to_uppercase() + &verb[1..];
            if finding.contains(&format!(". {capital} ")) || finding.contains(&format!(": {verb} "))
            {
                wrong(&format!(
                    "its finding tells the author to `{verb}`: that is advice"
                ));
            }
        }
        let Some(advice) = advice else { continue };
        if advice.starts_with(char::is_uppercase) {
            wrong("its advice begins with a capital");
        }
        if advice.ends_with('.') {
            wrong("its advice ends in a full stop");
        }
        if has == Advice::Bears {
            // (it stands BEFORE the sentence in the lines, so it cannot lean on it)
            for back in [
                "that argument",
                "that call",
                "that face",
                "that type",
                "that clause",
                "this one",
                " there",
                " for it",
                "take it out",
                "name it",
            ] {
                if advice.contains(back) {
                    wrong(&format!(
                        "its advice points back to the sentence, which comes after it: \"{back}\""
                    ));
                }
            }
            let lines = crate::report::laid_out(&message, AROUND);
            // (of advice in several lines, a list of clauses to paste, the first leads; the lines leave out the colon at its end)
            let leads = advice.lines().next().unwrap_or_default();
            let begins: String = leads.trim_end_matches(':').chars().take(40).collect();
            if !lines[0].contains(&begins) {
                wrong(&format!(
                    "its first line does not say what to write: {}",
                    lines[0]
                ));
            }
        }
    }
    assert!(amiss.is_empty(), "\n{}", amiss.join("\n"));
}

/// Every sentence of `samples`, for a reader, and so that a changed word shows in a diff: held to the golden text `matches_words/{group}.golden.txt`.
fn pinned(group: &str, samples: Vec<Sample>) {
    let mut text = format!(
        "The words of a match's refusals, on samples built by hand: crates/antt-elab/src/tests/matches_words/{group}.rs; matches_words.rs beside that folder says how to renew this file.\n"
    );
    for s in samples {
        let (code, shows) = (s.matter.code(), s.shows);
        let message = Message::of(s.matter);
        text += &format!(
            "\n{code}{}{shows}\n  {}\n",
            if shows.is_empty() { "" } else { ": " },
            message.finding()
        );
        match (
            message.advice().map(antt_syntax::parts),
            message.advice_may_not_bear(),
        ) {
            (Some(advice), false) => text += &format!("  WRITE: {advice}\n"),
            (Some(advice), true) => text += &format!("  PERHAPS: {advice}\n"),
            (None, _) => {}
        }
    }
    let golden = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join(format!("src/tests/matches_words/{group}.golden.txt"));
    if std::env::var_os("ANTT_BLESS_MATCHES_WORDS").is_some() {
        std::fs::write(&golden, &text).expect("the golden is written");
        return;
    }
    let pinned = std::fs::read_to_string(&golden).unwrap_or_default();
    let differs = (text.lines().zip(pinned.lines())).position(|(new, old)| new != old);
    let at = differs.unwrap_or_else(|| text.lines().count().min(pinned.lines().count()));
    assert!(
        text == pinned,
        "the words differ from {} (ANTT_BLESS_MATCHES_WORDS=1 renews it: read the diff), first at line {}:\n  golden: {}\n  now:    {}",
        golden.display(),
        at + 1,
        pinned.lines().nth(at).unwrap_or("(the end)"),
        text.lines().nth(at).unwrap_or("(the end)"),
    );
}
