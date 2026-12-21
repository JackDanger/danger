// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search` proves any goal from a proof of an empty type (spec §4.13, "An empty type"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

data Z : Type 0 where
  pos : ℕ → Z
  neg : ℕ → Z

data Flag : Type 0 where
  on : Flag
  off : Flag

-- an empty type of the file's own
data Never : Type 0 where

axiom P : Type 0
axiom Q : Type 0
axiom Big : Type 3
axiom F : ℕ → Type 0
"#;

/// Of each declaration that is no axiom: its name, its status, its first error's kind.
fn statuses(c: &Checked) -> Vec<(String, Status, Option<EK>)> {
    (c.decls.iter())
        .filter(|d| d.status != Status::Axiom)
        .map(|d| {
            let kind = d.errors.first().map(|e| e.kind.clone());
            (d.name.clone(), d.status, kind)
        })
        .collect()
}

/// Each of these was refused. A proof of a data type with no constructor: a hypothesis, a field, what a hypothesis or a listed lemma proves from what is in reach; the prelude's `⊥`, a type of the
/// file's own, an `abbrev` for one. The goal may stand in any universe.
#[test]
fn any_goal_follows_from_a_proof_of_an_empty_type() {
    let src = format!(
        "{PRE}
from-the-empty-type : ⊥ → P
from-the-empty-type h = search

from-an-empty-type-of-ones-own : Never → P
from-an-empty-type-of-ones-own h = search

in-a-field : (r : Q × ⊥) → P
in-a-field r = search

a-negation-beside-what-it-denies : ¬ Q → Q → P
a-negation-beside-what-it-denies n q = search

two-deep : (Q → P) → ¬ P → Q → F zero
two-deep f n q = search

axiom never-q : Q → Never

by-a-listed-lemma : Q → P
by-a-listed-lemma q = search never-q

in-a-high-universe : ⊥ → Big
in-a-high-universe h = search

abbrev Void : Type 0
Void = ⊥

behind-an-abbreviation : (Q → Void) → Q → P
behind-an-abbreviation n q = search

an-argument-that-the-empty-type-does-not-show : ((x : ℕ) → F x → ⊥) → F zero → P
an-argument-that-the-empty-type-does-not-show n f = search
"
    );
    with(&src, |c| {
        for (name, status, kind) in statuses(c) {
            assert_eq!(status, Status::Admitted, "{name}: {kind:?}");
        }
    });
}

/// Nothing here proves an empty type, and each is refused as it was: a negation with nothing that it denies; equations; an empty type that only a premise which nothing proves leads to; an
/// empty type with a level parameter, which is left alone.
#[test]
fn where_nothing_proves_an_empty_type_nothing_follows() {
    let src = format!(
        "{PRE}
a-negation-alone : ¬ Q → P
a-negation-alone n = search

no-clash : (f g : Flag) → f ≡ on → g ≡ off → P
no-clash f g h₁ h₂ = search

one-constructor : (a b : ℕ) → pos a ≡ pos b → P
one-constructor a b h = search

a-premise-that-nothing-proves : (Q → ⊥) → (P → Q) → F zero
a-premise-that-nothing-proves n f = search

-- (an empty type with a level parameter is left alone, whichever way round: the kernel was handed the lemma's own level)
data Empty {{ℓ}} : Type ℓ where

axiom never-at-a-level {{ℓ}} : Q → Empty {{ℓ}}

at-a-level : Q → P
at-a-level q = search never-at-a-level

at-two-levels : (Q → Empty {{0}}) → Empty {{1}} → P
at-two-levels n e = search

at-two-levels-the-other-way : Empty {{1}} → (Q → Empty {{0}}) → P
at-two-levels-the-other-way e n = search
"
    );
    with(&src, |c| {
        let refused = [
            "a-negation-alone",
            "no-clash",
            "one-constructor",
            "a-premise-that-nothing-proves",
            "at-a-level",
            "at-two-levels",
            "at-two-levels-the-other-way",
        ];
        for (name, status, kind) in statuses(c) {
            match refused.contains(&name.as_str()) {
                true => assert_eq!(
                    (status, kind),
                    (Status::Rejected, Some(EK::NoProofFound)),
                    "{name}"
                ),
                false => assert_eq!(status, Status::Admitted, "{name}"),
            }
        }
    });
}

/// What a search proves keeps its proof, though an empty type is in reach. (The call stands in the body of an `abbrev`, where a note shows the proof that was found.)
#[test]
fn what_was_proved_before_keeps_its_proof() {
    let src = format!(
        "{PRE}
abbrev beside-the-empty-type : ⊥ → Q → Q
beside-the-empty-type h q = search
"
    );
    with(&src, |c| {
        let d = (c.decls.iter().find(|d| d.name == "beside-the-empty-type")).expect("a report");
        assert_eq!(d.status, Status::Admitted);
        let notes: Vec<&str> = d.notes.iter().map(|(_, note)| note.as_str()).collect();
        assert!(
            notes
                .iter()
                .any(|note| note.contains("what others read: `q`")),
            "{notes:?}"
        );
    });
}

/// The look and the search for an empty type have one count of steps, and a refusal says where it was met. Here the premise of the one hypothesis that ends in `⊥` is dear to hold against
/// the one field: two numerals that differ at the far end. No search before this one asks for that premise.
#[test]
fn the_look_for_an_empty_type_breaks_off_in_words() {
    let src = format!(
        "{PRE}
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

-- 2 ^ 21
abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero)))))))))))))))))))))

data Wrap : ℕ → Type 0 where
  wrap : (n : ℕ) → Wrap n

record DearToCompare : Type 0 where
  w : Wrap (suc many)
  again : Wrap (suc (suc many))

dear : (c : DearToCompare) → (Wrap many → ⊥) → P
dear c never = search
"
    );
    with(&src, |c| {
        let d = (c.decls.iter().find(|d| d.name == "dear")).expect("a report");
        let said = crate::message::antt_syntax::message(&d.errors[0].message);
        assert_eq!(
            (d.status, d.errors[0].kind.clone()),
            (Status::Rejected, EK::NoProofFound),
            "{said}"
        );
        assert!(
            said.contains("The look for a proof of an empty type, which comes last, broke off after 1000000 steps: if the goal should follow from a hypothesis that ends in one, apply that by hand"),
            "{said}"
        );
        // (no search before it has met a bound: but not every way was tried, and the refusal's class says so)
        assert!(
            said.contains("was found. Not every way was tried. "),
            "{said}"
        );
    });
}

/// An entry that the proof of the empty type takes is not told as idle: a lemma that takes an argument, a listed record of which a field is taken. One that it does not take is.
#[test]
fn what_the_proof_takes_is_not_told_as_idle() {
    let src = format!(
        "{PRE}
axiom never-q : Q → Never
axiom idle : Q → Q

by-a-lemma : Q → P
by-a-lemma q = search (never-q, idle)

by-a-field : (r : Q × ⊥) → P
by-a-field r = search r

axiom made : (x : ℕ) → F x
axiom never-f : (x : ℕ) → F x → Never

by-a-term-that-feeds-a-lemma : P
by-a-term-that-feeds-a-lemma = search (never-f, made zero)
"
    );
    with(&src, |c| {
        let notes = |n: &str| -> Vec<String> {
            let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no {n}"));
            assert_eq!(d.status, Status::Admitted, "{n}");
            d.notes.iter().map(|(_, note)| note.clone()).collect()
        };
        assert_eq!(notes("by-a-lemma"), ["`search` made no use of `idle`"]);
        assert_eq!(notes("by-a-field"), [""; 0]);
        assert_eq!(notes("by-a-term-that-feeds-a-lemma"), [""; 0]);
    });
}

/// A goal whose parts are shared is written with no tree: each of the twenty `let`s doubles the tree.
#[test]
fn a_shared_goal_is_written_with_no_tree() {
    let lets: String = (0..20)
        .map(|i| format!("  let b{} : T = nd b{i} b{i} in\n", i + 1))
        .collect();
    let src = format!(
        "{PRE}
axiom T : Type 0
axiom nd : T → T → T
axiom Of : T → Type 0

from-the-empty-type : (b0 : T) → ⊥ → Unit {{0}}
from-the-empty-type b0 h =
{lets}  let q : Of b20 = search in
  tt

nothing-absurd : (b0 : T) → on ≡ on → Unit {{0}}
nothing-absurd b0 h =
{lets}  let q : Of b20 = search in
  tt
"
    );
    with(&src, |c| {
        for (name, status) in [
            ("from-the-empty-type", Status::Admitted),
            ("nothing-absurd", Status::Rejected),
        ] {
            let d =
                (c.decls.iter().find(|d| d.name == name)).unwrap_or_else(|| panic!("no {name}"));
            assert_eq!(
                d.status,
                status,
                "{name}: {:?}",
                d.errors.first().map(|e| e.kind.clone())
            );
            assert!(
                d.steps.elaboration < 200_000 && d.steps.kernel < 100_000,
                "{name}: {} steps, and {} of the kernel's",
                d.steps.elaboration,
                d.steps.kernel
            );
        }
    });
}

/// The search for a proof of an empty type goes by the call's own bounds. Where it meets one, and no search before it has, the refusal does not say that every way was tried: with a greater
/// bound there is a proof.
#[test]
fn a_bound_that_the_search_for_an_empty_type_meets_is_told() {
    let src = format!(
        "{PRE}
axiom R : Type 0

too-shallow : (Q → ⊥) → (R → Q) → R → P
too-shallow n f r = search depth 1

deep-enough : (Q → ⊥) → (R → Q) → R → P
deep-enough n f r = search depth 2

too-few : ((x : ℕ) → F x → ⊥) → F zero → P
too-few n f = search fits 1

enough : ((x : ℕ) → F x → ⊥) → F zero → P
enough n f = search fits 1000
"
    );
    with(&src, |c| {
        let of =
            |n: &str| (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no {n}"));
        for (refused, begins, admitted) in [
            (
                "too-shallow",
                "was found. It stopped 1 lemma deep,",
                "deep-enough",
            ),
            ("too-few", "was found. It stopped ", "enough"),
        ] {
            let d = of(refused);
            let said = crate::message::antt_syntax::message(&d.errors[0].message);
            assert_eq!(d.errors[0].kind, EK::NoProofFound, "{refused}: {said}");
            assert!(said.contains(begins), "{refused}: {said}");
            assert_eq!(of(admitted).status, Status::Admitted, "{admitted}");
        }
    });
}

/// The count of steps is looked at before each comparison, at a hypothesis and at a listed term as at a field: sixteen comparisons that are each dear do not run on past it.
#[test]
fn the_count_is_looked_at_between_comparisons() {
    let names: Vec<String> = (0..16).map(|i| format!("w{i}")).collect();
    let types: String = (0..16)
        .map(|i| {
            format!(
                "Wrap ({}many{}) → ",
                "suc (".repeat(i + 1),
                ")".repeat(i + 1)
            )
        })
        .collect();
    let src = format!(
        "{PRE}
abbrev dbl : ℕ → ℕ
dbl zero = zero
dbl (suc n) = suc (suc (dbl n))

-- 2 ^ 18
abbrev many : ℕ
many = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (suc zero))))))))))))))))))

data Wrap : ℕ → Type 0 where
  wrap : (n : ℕ) → Wrap n

hypotheses : {types}(Wrap many → ⊥) → P
hypotheses {all} never = search

listed : {types}(Wrap many → ⊥) → P
listed {all} never = search ({list})
",
        all = names.join(" "),
        list = names.join(", "),
    );
    with(&src, |c| {
        for name in ["hypotheses", "listed"] {
            let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
            let said = crate::message::antt_syntax::message(&d.errors[0].message);
            assert_eq!(d.errors[0].kind, EK::NoProofFound, "{name}: {said}");
            assert!(
                said.contains("broke off after 1000000 steps"),
                "{name}: {said}"
            );
            // (the count, and the one comparison that runs past it)
            let own = super::search::own_steps(d);
            assert!(own < 2_500_000, "{name}: {own} steps");
        }
    });
}
