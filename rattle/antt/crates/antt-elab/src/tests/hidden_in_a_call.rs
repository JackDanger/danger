// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `rw` finds no occurrence of an endpoint that the goal holds only in the clauses of a call which is stuck. The refusal names the definition
//! to put into the list, and with it there the rewrite goes through.

use crate::session::{
    CheckOptions, Checked, DeclReport, MemoryModules, Status, check_file_with, check_with,
};

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc k) = k

pick : ℕ → ℕ → ℕ
pick n zero = half n
pick n (suc k) = k

infixl 6 ◌⊕◌
◌⊕◌ : ℕ → ℕ → ℕ
n ⊕ zero = half n
n ⊕ suc k = k

choose {ℓ} : {A : Type ℓ} → (ℕ → A) → ℕ → ℕ → A
choose f n zero = f (half n)
choose f n (suc k) = f k

lem : (q : (k : ℕ) → zero ≡ zero) (n m : ℕ) → zero ≡ zero
lem q n zero = q (half n)
lem q n (suc k) = q k

sel : ℕ → ℕ → ℕ → ℕ
sel n x zero = half n
sel n x (suc k) = x

";

fn check(text: &str) -> Checked {
    let src = format!("{PRE}{text}");
    antt_terms::with_large_stack(move |stack| check_file_with(&src, CheckOptions::on(stack)))
}

fn decl<'c>(c: &'c Checked, name: &str) -> &'c DeclReport {
    (c.decls.iter().find(|d| d.name == name))
        .unwrap_or_else(|| panic!("no {name}: {:?}", c.stopped))
}

fn refusal(d: &DeclReport) -> String {
    let words = d.errors.iter().map(|e| e.words().into_owned());
    words.collect::<Vec<_>>().join("\n")
}

const NAMES_IT: &str = "The endpoint stands inside a call of `pick`, which the search left shut: put `pick` in the list as well, and that call is opened.";

#[test]
fn the_refusal_names_the_call_that_hides_the_endpoint() {
    let sig = "p : (n m : ℕ) → half n ≡ zero → pick n m ≡ pred m\nunfolding pick\n";
    let c = check(&format!("{sig}p n m e = rw e\n"));
    assert_eq!(decl(&c, "p").status, Status::Rejected);
    let said = refusal(decl(&c, "p"));
    assert!(
        said.contains("no occurrence of the path's left endpoint"),
        "{said}"
    );
    assert!(said.contains(NAMES_IT), "{said}");
    // what it says to write is admitted
    let c = check(&format!("{sig}p n m e = rw (e, pick)\n"));
    assert_eq!(
        decl(&c, "p").status,
        Status::Admitted,
        "{}",
        refusal(decl(&c, "p"))
    );
    // an operator, and a definition with a level parameter: named as they are written, and so admitted
    for (sig, name) in [
        (
            "p : (n m : ℕ) → half n ≡ zero → n ⊕ m ≡ pred m\nunfolding ◌⊕◌\np n m e = ",
            "◌⊕◌",
        ),
        (
            "p : (n m : ℕ) → half n ≡ zero → choose (λ x. x) n m ≡ pred m\nunfolding choose\np n m e = ",
            "choose",
        ),
    ] {
        let said = refusal(decl(&check(&format!("{sig}rw e\n")), "p"));
        assert!(
            said.contains(&format!("put `{name}` in the list as well")),
            "{said}"
        );
        let c = check(&format!("{sig}rw (e, {name})\n"));
        let p = decl(&c, "p");
        assert_eq!(p.status, Status::Admitted, "{}", refusal(p));
    }
}

/// Nothing is named where to open the call would not show the endpoint, or where an entry of the list could not open it.
#[test]
fn no_call_is_named_that_would_not_serve() {
    for text in [
        // (the endpoint is nowhere)
        "p : (n m : ℕ) → half m ≡ zero → pick n n ≡ zero\nunfolding pick\np n m e = rw e\n",
        // (`pick` does not unfold here)
        "p : (n m : ℕ) → half n ≡ zero → pick n m ≡ pred m\np n m e = rw e\n",
        // (a variable hides the name)
        "p : (n m : ℕ) → half n ≡ zero → pick n m ≡ pred m\nunfolding pick\np n pick e = rw e\n",
        // (and the goal shows the variable beside the definition)
        "p : (Q : ℕ → ℕ → Type 0) (n m : ℕ) → half n ≡ zero → Q m (pred m) → Q m (pick n m)\nunfolding pick\np Q n pick e q = rw e q\n",
        // (a member of a `mutual` block is kept under a name of antt's own, whose last segment the goal may show as a number)
        "mutual\n  data E : Type 0 where\n    ez : E\n    es : O → E\n  data O : Type 0 where\n    os : E → O\n\nmutual\n  ve : E → ℕ → ℕ\n  ve ez m = half m\n  ve (es o) m = vo o m\n\n  vo : O → ℕ → ℕ\n  vo (os e) m = ve e m\n\np : (x : E) (m : ℕ) → half m ≡ zero → ve x m ≡ suc (suc (suc (suc (suc (suc zero)))))\nunfolding ve\np x m e = rw e\n",
        // (its type ends in a path: as an entry it would be an equation)
        "p : (Q : zero ≡ zero → Type 0) (r : (k : ℕ) → zero ≡ zero) (n m : ℕ) → half n ≡ zero → Q (λ i. zero) → Q (lem r n m)\nunfolding lem\np Q r n m e q = rw e q\n",
        // (the second equation of a list: what the list opens is opened for the first too)
        "p : (P : ℕ → Type 0) (n m a b : ℕ) → a ≡ b → half n ≡ zero → P b → P (sel n a m)\nunfolding sel\np P n m a b e1 e2 t = rw (e1, e2) t\n",
    ] {
        let c = check(text);
        assert_eq!(decl(&c, "p").status, Status::Rejected);
        let said = refusal(decl(&c, "p"));
        assert!(
            said.contains("no occurrence of the path's left endpoint"),
            "{said}"
        );
        assert!(!said.contains("inside a call of"), "{said}");
    }
}

/// A rewrite leaves open what it has opened, and the goal that it leaves is printed under antt's own names: `‹where-bound … wf.@where.go›`. An
/// inner `rw` names none of those, which no text can write. (In a module of a library, where a kernel name has the module's before
/// it; a plain definition is still named there.)
#[test]
fn a_name_that_antt_has_made_is_not_named() {
    let more = "abbrev wf : ℕ → ℕ → ℕ\nwf n m = go m\n  where\n    go : ℕ → ℕ\n    go zero = half n\n    go (suc k) = k\n\n";
    let sig = |of: &str| {
        format!("p : (Q : ℕ → Type 0) → (m a b : ℕ) → a ≡ b → half b ≡ zero → Q zero → Q ({of})\n")
    };
    let in_a_module = |text: String| {
        let src = format!("{PRE}{more}{text}");
        antt_terms::with_large_stack(move |stack| {
            let mut none = MemoryModules(Default::default());
            check_with(&src, "t", &mut none, CheckOptions::on(stack))
        })
    };
    for (text, named) in [
        (
            format!("{}p Q m a b e1 e2 t = rw e1 (rw e2 t)\n", sig("wf a m")),
            None,
        ),
        (
            format!(
                "{}p Q m a b e1 e2 t = unfold pick in rw e1 (rw e2 t)\n",
                sig("pick a m")
            ),
            Some("pick"),
        ),
        (
            format!(
                "{}unfolding pick\np Q m a b e1 e2 t = rw e1 (rw e2 t)\n",
                sig("pick a m")
            ),
            Some("pick"),
        ),
    ] {
        let c = in_a_module(text.clone());
        assert_eq!(decl(&c, "p").status, Status::Rejected, "{text}");
        let said = refusal(decl(&c, "p"));
        assert!(
            said.contains("no occurrence of the path's left endpoint"),
            "{text}{said}"
        );
        match named {
            Some(name) => assert!(
                said.contains(&format!("put `{name}` in the list as well")),
                "{text}{said}"
            ),
            None => assert!(!said.contains("inside a call of"), "{text}{said}"),
        }
    }
}
