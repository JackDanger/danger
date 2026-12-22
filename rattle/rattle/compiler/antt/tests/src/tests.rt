// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use antt::{Error, Fields, File, Interface, Location, Module, Project, Snippet, Term};
use base::{ItemPath, Span};

const NAMES: &str = "
pub from Prim.Native.Nat use ℕ, ◌+◌, ◌≤◌

abbrev pub Claim : Type 1
Claim = Type 0

abbrev pub AtSeven : (ℕ → Claim) → Claim
AtSeven claim = claim 7
";

const PROOF: &str = "
from Example.claims use claim

proof : claim
proof n = record { holds = omega }
";

fn place(file: u32, start: u32, len: u32) -> Location {
    Location::new(file, Span::new(start, len))
}

/// Checks a proof of `(n : ℕ) → AtSeven (λ k. record { holds : text })`. The text is at offset 100
/// of file 0, and the proof is file 2.
#[unconfined]
fn check(cache: &str, text: &str) -> Result<Interface, Vec<Error>> {
    let example = ItemPath::root("Example");
    let names = example.child("names");

    let clause = Term::Snippet(Snippet::new(text, 4, place(0, 100, 20)));
    let fields = Fields::cons("holds", clause, Fields::Empty);
    let at_seven = Term::global(&names, "AtSeven").apply(Term::lambda(
        "k",
        Term::RecordType(Box::new(fields)),
    ));
    let claim = Term::pi("n", Term::global(&names, "ℕ"), at_seven);

    let mut claims = Module::new();
    claims.open(names.clone());
    claims.define("claim", Term::global(&names, "Claim"), claim, None);

    let mut project = Project::new();
    project.add_files(names, vec![File::new("Lib.antt", NAMES, place(1, 0, 0))]);
    project.add_module(example.child("claims"), claims);
    project.add_files(
        example.child("proofs"),
        vec![File::new("Lib.antt", PROOF, place(2, 0, 0))],
    );
    project.check(cache, 2)
}

fn location_of_error(verdict: Result<Interface, Vec<Error>>) -> Location {
    let errors = verdict.err().expect("the check fails");
    match errors.as_slice() {
        [Error::Rejected { location, .. }] => *location,
        _ => panic!("{errors:?}"),
    }
}

#[unconfined]
#[test]
fn a_true_claim_passes() {
    check("true", "n + 7 ≤ n + k").expect("the claim is true");
}

#[unconfined]
fn axioms_after(cache: &str, name: Option<&str>) -> Result<Vec<String>, Vec<Error>>
    ensures none { name ≡ None → IfOk result λ axioms. axioms ≡ [] }
    ensures one { IfSome name λ it. IfOk result λ axioms. axioms ≡ [ it.now ] }
{
    let (mut project, file) = (Project::new(), File::new("Lib.antt", NAMES, place(0, 0, 0)));
    project.add_files(ItemPath::root("Example"), vec![file]);
    if let Some(name) = name {
        project.accept_axiom(name);
    }
    project.check_last(cache, 2)
}

/// The clauses above are the test.
#[unconfined]
#[test]
fn the_last_check_gives_the_axioms_that_it_accepted() {
    let _none = axioms_after("no-axiom", None);
    let _one = axioms_after("one-axiom", Some("Prim.Axiom.lem"));
}

#[unconfined]
#[test]
fn a_false_claim_fails_at_its_tactic() {
    assert_eq!(
        location_of_error(check("false", "n + 8 ≤ n + k")),
        place(2, 73, 5)
    );
}

#[unconfined]
#[test]
fn an_unknown_name_fails_within_its_snippet() {
    assert_eq!(
        location_of_error(check("unknown", "n + m ≤ k")),
        place(0, 104, 1)
    );
}

const SAME: &str = "
from Example.forms use Bounded, value
from Prim.Native.Nat use ℕ

same_value : Path (ℕ × (ℕ × ℕ)) (value 1 2) (2, (1, 18446744073709551616))
same_value = λ _. value 1 2

same_type : Path (Type 1) Bounded (record { A : Type 0; it : A })
same_type = λ _. Bounded
";

#[unconfined]
#[test]
fn binders_are_numbered_as_written() {
    let natives = ItemPath::root("Prim").child("Native").child("Nat");
    let names = ItemPath::root("Example").child("names");

    // `λ a b. let c = a in (b, (c, 2 ^ 64))`
    let large = Term::OrElse(
        Box::new(Term::global(&names, "missing")),
        Box::new(Term::WideNumber(1 << 64)),
    );
    let body = Term::pair(Term::Innermost(1), Term::pair(Term::Local(2), large));
    let value = Term::lambda(
        "a",
        Term::lambda("_", Term::let_in("c", Term::Local(0), body)),
    );
    let fields = Fields::cons(
        "A",
        Term::Universe(0),
        Fields::cons("it", Term::Local(0), Fields::Empty),
    );

    let mut forms = Module::new();
    forms.open(natives);
    forms.define(
        "value",
        Term::Snippet(Snippet::new("ℕ → ℕ → ℕ × (ℕ × ℕ)", 4, place(0, 0, 0))),
        value,
        None,
    );
    forms.define(
        "Bounded",
        Term::Universe(1),
        Term::Telescope(Box::new(fields)),
        None,
    );

    let mut project = Project::new();
    project.add_files(names, Vec::new());
    project.add_module(ItemPath::root("Example").child("forms"), forms);
    project.add_files(
        ItemPath::root("Example").child("same"),
        vec![File::new("Lib.antt", SAME, place(1, 0, 0))],
    );
    assert!(project.check("binders", 1).is_ok());
}

const HIDDEN: &str = "
from Prim.Native.Nat use ℕ

unfoldable pub Hidden : Type 0
Hidden = ℕ
";

/// Checks `seven : Hidden = 7`.
#[unconfined]
fn check_hidden(cache: &str, unfolds: bool) -> Result<Interface, Vec<Error>> {
    let example = ItemPath::root("Example");
    let names = example.child("names");

    let mut numbers = Module::new();
    if unfolds {
        numbers.unfold(names.clone(), "Hidden");
    }
    numbers.define(
        "seven",
        Term::global(&names, "Hidden"),
        Term::Number(7),
        Some(place(0, 40, 5)),
    );

    let mut project = Project::new();
    project.add_files(names, vec![File::new("Lib.antt", HIDDEN, place(1, 0, 0))]);
    project.add_module(example.child("numbers"), numbers);
    project.check(cache, 2)
}

#[unconfined]
#[test]
fn a_body_sees_through_an_item_only_if_its_module_unfolds_it() {
    assert!(check_hidden("unfolded", true).is_ok());

    let errors = check_hidden("folded", false)
        .err()
        .expect("the check fails");
    match errors.as_slice() {
        [Error::Rejected { message, .. }] => assert!(message.contains("Hidden"), "{message}"),
        _ => panic!("{errors:?}"),
    }
}

/// Nests to the left, to the right and in fields.
fn fingerprint_of_deep(last: u64) -> Vec<u64> {
    let mut term = Term::Number(last);
    for _ in 0..200_000u32 {
        let left = term.apply(Term::pair(Term::Local(0), Term::Local(1)));
        let right = Term::pair(Term::record_value(Fields::Empty), left);
        let later = Fields::cons("b", right, Fields::cons("c", Term::Local(2), Fields::Empty));
        term = Term::record_value(Fields::cons("a", Term::Local(3), later));
    }

    let mut module = Module::new();
    module.define("deep", Term::Universe(0), term, None);
    module.fingerprint(&[])
}

#[test]
fn a_deep_term_is_sent_and_dropped() {
    assert_ne!(fingerprint_of_deep(1), fingerprint_of_deep(2));
}
