// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `search L` runs a listed lemma of one premise forward (spec §4.13, "Forward"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

/// (status, first error kind, what the first error found) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n)).unwrap_or_else(|| panic!("no report for {n}"));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≤◌
data ◌≤◌ : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → zero ≤ n
  s≤ : (m n : ℕ) → m ≤ n → suc m ≤ suc n
"#;

const CONJUNCTS: &str = r#"
data Bool : Type 0 where
  true false : Bool

data ⊥ : Type 0 where

record ⊤ : Type 0 where

abbrev T : Bool → Type 0
T true = ⊤
T false = ⊥

infixl 5 ◌&&◌
◌&&◌ : Bool → Bool → Bool
true && b = b
false && b = false

and-l : (a b : Bool) → T (a && b) → T a
unfolding ◌&&◌
and-l true b t = record {}
and-l false b t = t

and-r : (a b : Bool) → T (a && b) → T b
unfolding ◌&&◌
and-r true b t = t
and-r false b t = elim t [ ]

leb : ℕ → ℕ → Bool
leb zero n = true
leb (suc m) zero = false
leb (suc m) (suc n) = leb m n

leb→le : (m n : ℕ) → T (leb m n) → m ≤ n
unfolding leb
leb→le zero n t = z≤ n
leb→le (suc m) zero t = elim t [ ]
leb→le (suc m) (suc n) t = s≤ m n (leb→le m n t)
"#;

/// Whether a refusal of `it`, which `text` declares, tells of a search with what the listed lemmas yield forward; `it`'s verdict; its steps.
fn ran_forward(text: &str) -> (usize, (Status, Option<EK>, String), u64) {
    let src = format!("{PRE}{CONJUNCTS}\n{text}\n");
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).unwrap_or_else(|| {
            panic!(
                "no report: {:?}",
                c.decls
                    .iter()
                    .map(|d| (&d.name, &d.errors))
                    .collect::<Vec<_>>()
            )
        });
        (
            super::search::passes_told(d, "forward"),
            verdict(&c, "it"),
            d.steps.elaboration,
        )
    })
}

/// How many facts the refused `search` of `text` records as yielded.
fn yielded(text: &str) -> Option<u64> {
    let (_, matter) = super::matter_decl::found(&format!("{PRE}{CONJUNCTS}\n{text}\n")).ok()?;
    let passes = matter["found"]["searched"]["passes"].as_array()?;
    passes.iter().find_map(|pass| pass["yielded"].as_u64())
}

/// A listed lemma of one premise that shows its other arguments is run forward from the hypotheses, and from what that yields, in a last search.
/// Backward, `and-l` leaves an argument that the goal does not show at each of three steps.
#[test]
fn a_listed_lemma_of_one_premise_is_run_forward() {
    for text in [
        "it : (a b c d : Bool) → T (a && b && c && d) → T a\nit a b c d t = search (and-l, and-r)",
        "it : (a b c d : Bool) → T (a && b && c && d) → T c\nit a b c d t = search (and-l, and-r)",
        "it : (a b c d : Bool) → T (a && b && c && d) → T b\nit a b c d t = search (and-l, and-r)",
        // (what it yields is a premise of another lemma; and a part of a pair that is built)
        "it : (m p : ℕ) (c d : Bool) → T (c && leb m p && d) → m ≤ p\nit m p c d t = search (and-l, and-r, leb→le)",
        "it : (a b c : Bool) → T (a && b && c) → T c × T a\nit a b c t = search (and-l, and-r)",
    ] {
        let (_, (status, kind, message), _) = ran_forward(text);
        assert_eq!(
            (status, kind),
            (Status::Admitted, None),
            "{text}: {message}"
        );
    }
}

/// The same where `&&` unfolds at the call, as the library's does: the premise `T (a && b)` is then stuck on the lemma's own argument `a`.
#[test]
fn forward_through_a_definition_that_unfolds() {
    for text in [
        "it : (a b : Bool) → T (a && b) → T b\nit a b t = search (and-l, and-r)",
        "it : (a b c d : Bool) → T (a && b && c && d) → T a\nit a b c d t = search (and-l, and-r)",
        "it : (a b c d : Bool) → T (a && b && c && d) → T c\nit a b c d t = search (and-l, and-r)",
    ] {
        let src = format!(
            "{PRE}{}\n{text}\n",
            CONJUNCTS
                .replace("\n◌&&◌ : Bool", "\nabbrev ◌&&◌ : Bool")
                .replace("unfolding ◌&&◌\n", "")
        );
        let (status, kind, message) = antt_terms::with_large_stack(move |_| {
            verdict(&check_file(&src, antt_terms::StackBudget::UNLIMITED), "it")
        });
        assert_eq!(
            (status, kind),
            (Status::Admitted, None),
            "{text}: {message}"
        );
    }
}

/// An argument that a listed term has settled is held to its type too: the premise may show other levels than those at which it was settled. (The kernel refused
/// what `search` had built.)
#[test]
fn what_a_given_has_settled_is_held_to_its_type() {
    let (_, (status, kind, message), _) = ran_forward(
        "record Mag {ℓ} (A : Type ℓ) : Type ℓ where\n  op : A → A → A\n\ndata Pp {ℓ} (B : Type ℓ) : Type ℓ where\n  pp : Pp B\n\n\
         data Qq : Type 0 where\n  qq : Qq\n\nlem {ℓ} : {A : Type ℓ} {B : Type ℓ} → (M : Mag A) → Pp B → Qq\nlem M p = qq\n\n\
         it : (M₀ : Mag ℕ) → Pp (Type 0) → Qq\nit M₀ h = search (lem, M₀)",
    );
    assert_eq!(
        (status, kind),
        (Status::Rejected, Some(EK::NoProofFound)),
        "{message}"
    );
}

/// A lemma that goes round does not fill the count of facts: what is of a type that has come of the same hypothesis already is left out.
#[test]
fn a_lemma_that_goes_round_does_not_fill_the_count() {
    let more = "cm : (a b : Bool) → T (a && b) → T (b && a)\nunfolding ◌&&◌\ncm true true t = t\ncm true false t = t\ncm false true t = t\ncm false false t = t\n\n\
                idl : (a : Bool) → T a → T a\nidl a t = t\n\n";
    let (_, (status, kind, message), _) = ran_forward(&format!(
        "{more}it : (a b c d e f g h : Bool) → T (a && b && c && d && e && f && g && h) → T a\nit a b c d e f g h t = search (and-l, and-r, cm, idl) depth 7"
    ));
    assert_eq!((status, kind), (Status::Admitted, None), "{message}");
    let text = format!("{more}it : (a b : Bool) → T a → T b\nit a b t = search idl");
    assert_eq!(ran_forward(&text).1.0, Status::Rejected);
    assert_eq!(yielded(&text).unwrap_or(0), 0);
}

/// Where the walk stops at a bound beyond which something new lay, the refusal does not say that every way was tried. And a listed term of which the fact that
/// served has come is not told as of no use.
#[test]
fn a_bound_of_the_walk_is_told_and_a_root_is_credited() {
    let four =
        "it : (a b c d : Bool) → T (a && b && c && d) → T a\nit a b c d t = search (and-l, and-r)";
    let (_, (status, _, message), _) = ran_forward(&format!("{four} depth 1"));
    assert_eq!(status, Status::Rejected, "{message}");
    assert!(
        message.contains("It stopped 1 lemma deep")
            && !message.contains("A deeper search would find nothing either"),
        "{message}"
    );
    assert_eq!(
        ran_forward(&format!("{four} depth 2")).1.0,
        Status::Admitted
    );
    for none in ["depth 0", "fits 0"] {
        let (passes, (status, ..), _) = ran_forward(&format!("{four} {none}"));
        assert_eq!((passes, status), (0, Status::Rejected), "{none}");
    }
    let src = format!(
        "{PRE}{CONJUNCTS}\nit : (a b c : Bool) → (ℕ → T (a && b && c)) → T a\nit a b c g = search (and-l, and-r, g zero)\n"
    );
    antt_terms::with_large_stack(move |_| {
        let c = check_file(&src, antt_terms::StackBudget::UNLIMITED);
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
        assert!(
            !d.notes.iter().any(|(_, m)| m.contains("made no use of")),
            "{:?}",
            d.notes
        );
    });
}

/// The pass is the last, and is made only at need: not where an earlier search proves the goal, and not where no listed lemma yields anything.
#[test]
fn the_pass_forward_is_made_last_and_only_at_need() {
    let (_, (status, ..), _) =
        ran_forward("it : (a b : Bool) → T (a && b) → T a\nit a b t = search (and-l, and-r)");
    assert_eq!(status, Status::Admitted);
    let (passes, (status, kind, message), _) =
        ran_forward("it : (a b : Bool) → T a → T (a && b)\nit a b t = search (and-l, and-r)");
    assert_eq!(
        (status, kind),
        (Status::Rejected, Some(EK::NoProofFound)),
        "{message}"
    );
    assert_eq!(passes, 0);
    // (it yields, and to no avail: the refusal records how much was yielded)
    let text = "it : (a b c : Bool) → T (a && b) → T c\nit a b c t = search (and-l, and-r)";
    let (passes, (status, kind, message), _) = ran_forward(text);
    assert_eq!(
        (status, kind),
        (Status::Rejected, Some(EK::NoProofFound)),
        "{message}"
    );
    assert_eq!(passes, 1);
    assert_eq!(yielded(text), Some(2));
}

/// Below the default, `fits` lowers the count of what may be yielded. The count is filled before the goal, which lies two lemmas deep, is reached.
#[test]
fn a_low_fits_lowers_what_may_be_yielded() {
    let names: String = (0..40).map(|i| format!(" h{i}")).collect();
    let facts: String = (0..40)
        .map(|i| format!("T ((a && b{i}) && a) → "))
        .collect();
    let bs: String = (0..40).map(|i| format!(" b{i}")).collect();
    let with = |fits: u32| {
        yielded(&format!(
            "it : (a{bs} : Bool) → {facts}T b0\nit a{bs}{names} = search (and-l, and-r) fits {fits} depth 3"
        ))
    };
    for (fits, so_many) in [(2000, 64), (1000, 64), (500, 32), (50, 6)] {
        assert_eq!(with(fits), Some(so_many), "{fits}");
    }
}

/// Hypotheses that have one value and state different things are each run forward.
#[test]
fn one_value_at_several_types_yields_for_each() {
    let text = "abbrev triv : ⊤
triv = record {}

data V : Type 0 where
  a b c d : V

abbrev edge : V → V → Bool
edge a b = true
edge b c = true
edge c d = true
edge _ _ = false

data Reach : V → V → Type 0 where
  step : (x y : V) → T (edge x y) → Reach x y
  trans : (x y z : V) → Reach x y → Reach y z → Reach x z

it : Reach a d
it = let p : T (edge a b) = triv in let q : T (edge c d) = triv in let r : T (edge b c) = triv in search (step, trans)";
    let (_, (status, _, message), _) = ran_forward(text);
    assert_eq!(status, Status::Admitted, "{message}");
}
