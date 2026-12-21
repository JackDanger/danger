// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The `↔` steps of `simp` (spec §4.13, "`↔` steps"), end to end.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{BASE}{src}");
    antt_terms::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// (status, first error kind, first error message) of declaration `n`.
fn verdict(c: &Checked, n: &str) -> (Status, Option<EK>, String) {
    let d = (c.decls.iter().find(|d| d.name == n))
        .unwrap_or_else(|| panic!("no report for {n}: {:?}", c.stopped));
    let first = d.errors.first();
    (
        d.status,
        first.map(|e| e.kind.clone()),
        first.map(|e| e.message.finding()).unwrap_or_default(),
    )
}

/// Each of `names` is admitted.
fn admitted(c: &Checked, names: &[&str]) {
    for n in names {
        let (status, _, said) = verdict(c, n);
        assert_eq!(status, Status::Admitted, "{n}: {said}");
    }
}

/// All that is said of declaration `n`: its errors, then its notes.
fn said_of(c: &Checked, n: &str) -> String {
    let d = c.decls.iter().find(|d| d.name == n).expect("declared");
    let errors = d.errors.iter().map(|e| e.message.to_string());
    let all = errors.chain(d.notes.iter().map(|it| it.1.clone()));
    Vec::from_iter(all).join("\n")
}

const BASE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

infixl 6 ◌+◌
abbrev ◌+◌ : ℕ → ℕ → ℕ
zero + n = n
suc m + n = suc (m + n)

infix 4 ◌≡◌
abbrev ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ
◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev refl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a
refl {a = a} = λ _. a

abbrev ap {ℓ ℓ'} : {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f p = λ i. f (p i)

abbrev +-zero : (n : ℕ) → n + zero ≡ n
+-zero zero = refl
+-zero (suc n) = ap suc (+-zero n)

infix 1 ◌↔◌
abbrev ◌↔◌ {ℓ ℓ'} : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')
A ↔ B = (A → B) × (B → A)

abbrev ↔-refl {ℓ} : {A : Type ℓ} → A ↔ A
↔-refl = (λ a. a, λ a. a)

"#;

#[test]
fn an_iff_is_applied_at_each_kind_of_type_place() {
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a b : ℕ) where
  the-goal : Q a → P a
  the-goal q = simp e q

  the-other-way : P a → Q a
  the-other-way p = simp (← e) p

  a-hypothesis : P a → Q a
  a-hypothesis p = simp e at p

  -- the instance names the bound variable
  a-codomain : ((n : ℕ) → Q n) → (n : ℕ) → P n
  a-codomain h = simp e h

  a-domain : (Q a → R) → P a → R
  a-domain h = simp e h

  both : (Q a → Q b) → P a → P b
  both h = simp e h

  both-forth : (P a → P b) → Q a → Q b
  both-forth h = simp e at h

  a-negation : ¬ Q a → ¬ P a
  a-negation h = simp e h

  fields : Q a × R × Q b → P a × R × P b
  fields h = simp e h

  fields-forth : P a × R × P b → Q a × R × Q b
  fields-forth h = simp e at h

  -- each side of the goal stands at a domain and at a codomain
  a-side : P a ↔ Q a
  a-side = simp e ↔-refl

  under-a-field : (n : ℕ) × Q n → (n : ℕ) × P n
  under-a-field h = simp e h

  under-a-field-forth : (n : ℕ) × R × P n → (n : ℕ) × R × Q n
  under-a-field-forth h = simp e at h

  deep : ((n : ℕ) → (Q n → R) × ((m : ℕ) × ¬ Q m)) → (n : ℕ) → (P n → R) × ((m : ℕ) × ¬ P m)
  deep h = simp e h

  deep-forth : ((n : ℕ) → (P n → R) × ((m : ℕ) × ¬ P m)) → (n : ℕ) → (Q n → R) × ((m : ℕ) × ¬ Q m)
  deep-forth h = simp e at h
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "the-goal",
                "the-other-way",
                "a-hypothesis",
                "a-codomain",
                "a-domain",
                "both",
                "both-forth",
                "a-negation",
                "fields",
                "fields-forth",
                "a-side",
                "under-a-field",
                "under-a-field-forth",
                "deep",
                "deep-forth",
            ],
        );
    });
}

/// No path lies between two types at two levels. The goal that is left stands at another level than the goal.
#[test]
fn the_two_sides_may_stand_at_two_levels() {
    let src = r#"up : (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) → ((n : ℕ) → Q n) → (n : ℕ) → P n
up P Q e h = simp e h

down : (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) → ((n : ℕ) → P n) → (n : ℕ) → Q n
down P Q e h = simp e at h

-- a declared lemma by its bare name: its level parameter is found anew for each instance
data Wrap {ℓ} (A : Type ℓ) : Type ℓ where
  wrap : A → Wrap A

abbrev unwrap {ℓ} : {A : Type ℓ} → Wrap A → A
unwrap (wrap a) = a

wrap-iff {ℓ} : (A : Type ℓ) → Wrap A ↔ A
wrap-iff A = (unwrap, wrap)

declared : (A : Type 0) (B : Type 1) → A × B → Wrap A × Wrap (Wrap B)
declared A B h = simp wrap-iff h
"#;
    with(src, |c| {
        admitted(c, &["up", "down", "wrap-iff", "declared"])
    });
}

#[test]
fn iff_steps_and_path_steps_take_turns() {
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  -- the path first: `P (a + zero)` is `P a` before `e` fits... and `e` fits it as it is too
  path-then-iff : Q a → P (a + zero)
  path-then-iff q = simp (+-zero, e) q

  -- the `↔` first: only what it leaves holds `_ + zero`
  iff-then-path : (f : (n : ℕ) → P n ↔ Q (n + zero)) → Q a → P a
  iff-then-path f q = simp (f, +-zero) q
"#;
    with(src, |c| admitted(c, &["path-then-iff", "iff-then-path"]));
}

/// A side may be a path type: the goal of most proofs is one.
#[test]
fn a_side_may_be_a_path_type() {
    let src = r#"abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

suc-inj-iff : (m n : ℕ) → (suc m ≡ suc n) ↔ (m ≡ n)
suc-inj-iff m n = (λ p. ap pred p, λ p. ap suc p)

one : (m n : ℕ) → m ≡ n → suc m ≡ suc n
one m n h = simp suc-inj-iff h

three : (m n : ℕ) → m ≡ n → suc (suc (suc m)) ≡ suc (suc (suc n))
three m n h = simp suc-inj-iff h

forth : (m n : ℕ) → suc (suc m) ≡ suc (suc n) → m ≡ n
forth m n h = simp suc-inj-iff at h
"#;
    with(src, |c| admitted(c, &["one", "three", "forth"]));
}

#[test]
fn side_conditions_are_proved_as_for_a_path() {
    let src = r#"mod _ (P Q Pos : ℕ → Type 0) (c : (n : ℕ) → Pos n → (P n ↔ Q n)) (a : ℕ) where
  listed : Pos a → Q a → P a
  listed p q = simp (c, p) q

  a-hypothesis : Pos a → Q a → P a
  a-hypothesis p q = simp c q

  -- the variable that the walk has gone under proves it
  bound-in-the-goal : (Pos a → Q a) → Pos a → P a
  bound-in-the-goal h = simp c h

  unproved : Q a → P a
  unproved q = simp c q

  -- the domain is rewritten too, and the proof of the side condition is the variable at the domain AS IT STOOD
  mod _ (Neg : ℕ → Type 0) (d : (n : ℕ) → Pos n ↔ Neg n) where
    back : (Neg a → Q a) → Pos a → P a
    back h = simp (c, d) h

    forth : (Pos a → P a) → Neg a → Q a
    forth h = simp (c, d) at h
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "listed",
                "a-hypothesis",
                "bound-in-the-goal",
                "back",
                "forth",
            ],
        );
        let (status, kind, said) = verdict(c, "unproved");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
        assert!(said.contains("nothing supplies that argument"), "{said}");
    });
}

/// A call that stands for a function type is tried whole before it is opened. Were its parts tried first, `mem-single` would rewrite
/// inside `Sub (single a) t`, which would then be a call no more, and `single-sub` would never fit.
#[test]
fn a_call_is_tried_before_what_it_stands_for() {
    let src = r#"abbrev Sub : (ℕ → Type 0) → (ℕ → Type 0) → Type 0
Sub s t = (x : ℕ) → s x → t x

abbrev single : ℕ → ℕ → Type 0
single a x = x ≡ a

mod _ (E : ℕ → ℕ → Type 0) (mem-single : (a x : ℕ) → single a x ↔ E x a) (single-sub : (a : ℕ) (t : ℕ → Type 0) → Sub (single a) t ↔ t a) where
  whole : (a : ℕ) (t : ℕ → Type 0) → t a → Sub (single a) t
  whole a t h = simp (mem-single, single-sub) h

  -- with no lemma about the call, it is opened
  opened : (a : ℕ) (t : ℕ → Type 0) → ((x : ℕ) → E x a → t x) → Sub (single a) t
  opened a t h = simp mem-single h
"#;
    with(src, |c| admitted(c, &["whole", "opened"]));
}

/// Where something later mentions the variable or the field, a function cannot be carried through.
#[test]
fn what_something_later_depends_on_is_no_place() {
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  a-domain : (D : P a → Type 0) → ((p : P a) → D p) → (p : P a) → D p
  a-domain D h = simp e h

  a-field : (D : P a → Type 0) → (p : P a) × D p → (p : P a) × D p
  a-field D h = simp e h

  -- the last field is one all the same
  the-last : (D : P a → Type 0) → (p : P a) × D p × Q a → (p : P a) × D p × P a
  the-last D h = simp e h

  -- an argument of a family is no type place
  a-family : (F : Type 0 → Type 0) → F (Q a) → F (P a)
  a-family F h = simp e h
"#;
    with(src, |c| {
        for n in ["a-domain", "a-field", "a-family"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {said}"
            );
            assert!(said.contains("is tried at the goal itself"), "{said}");
        }
        admitted(c, &["the-last"]);
    });
}

#[test]
fn what_goes_on_for_ever_is_seen() {
    let src = r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  a-ring : Q a → P a
  a-ring q = simp (e, ← e) q

  grows : (g : (n : ℕ) → P n ↔ (P n × Q n)) → Q a → P a
  grows g q = simp g q

  grows-in-a-later-field : (g : (n : ℕ) → P n ↔ (Q n × P n)) → Q a → P a
  grows-in-a-later-field g q = simp g q

  grows-in-a-domain : (g : (n : ℕ) → P n ↔ (P n → Q n)) → Q a → P a
  grows-in-a-domain g q = simp g q

-- the other side is the side with its variables permuted: applied only where that makes the type smaller
comm : (R : ℕ → ℕ → Type 0) (s : (m n : ℕ) → R m n ↔ R n m) (a b : ℕ) → R a b ↔ R b a
comm R s a b = simp s ↔-refl
"#;
    with(src, |c| {
        let (status, kind, said) = verdict(c, "a-ring");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{said}"
        );
        assert!(said.contains("undo one another"), "{said}");
        for n in ["grows", "grows-in-a-later-field", "grows-in-a-domain"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {said}"
            );
            assert!(said.contains("by a rule of thumb"), "{n}: {said}");
        }
        admitted(c, &["comm"]);
    });
}

/// It is known by its shape, under whatever name, and a pair of functions that are not converse is none.
#[test]
fn an_iff_is_known_by_its_shape() {
    let src = r#"mod _ (P Q S : ℕ → Type 0) (a : ℕ) where
  written-out : (e : (n : ℕ) → (P n → Q n) × (Q n → P n)) → Q a → P a
  written-out e q = simp e q

  not-converse : (e : (n : ℕ) → (P n → Q n) × (S n → P n)) → Q a → P a
  not-converse e q = simp e q

  three-fields : (e : (n : ℕ) → (P n → Q n) × (Q n → P n) × ℕ) → Q a → P a
  three-fields e q = simp e q
"#;
    with(src, |c| {
        admitted(c, &["written-out"]);
        for n in ["not-converse", "three-fields"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteNeedsPath)),
                "{n}: {said}"
            );
        }
    });
}

/// An `↔` lemma still proves a side condition that is an instance of it, as any lemma that ends in no path does; and one that
/// does not unfold here is not refused for that.
#[test]
fn an_iff_lemma_is_a_fact_too() {
    let src = r#"Pz : ℕ → Type 0
Pz n = n ≡ zero

Qz : ℕ → Type 0
Qz n = Pz n × Unit {0}

pq : (n : ℕ) → Pz n ↔ Qz n
unfolding Qz
pq n = (λ p. (p, tt), λ q. q.0)

-- `pq` does not unfold here, and is not listed to be opened
sealed-lemma : (a : ℕ) → Qz a → Pz a
sealed-lemma a q = simp pq q

mod _ (f g : ℕ → ℕ) (c : (n : ℕ) → (Pz n ↔ Qz n) → f n ≡ g n) (a : ℕ) where
  as-a-fact : (W : ℕ → Type 0) → W (g a) → W (f a)
  as-a-fact W h = simp (c, pq) h
"#;
    with(src, |c| {
        admitted(c, &["pq", "sealed-lemma", "as-a-fact"]);
        // (and no note advises to take it out of the list)
        let d = (c.decls.iter().find(|d| d.name == "as-a-fact")).expect("a report");
        assert!(
            !d.notes.iter().any(|(_, m)| m.contains("pq")),
            "{:?}",
            d.notes
        );
    });
}

#[test]
fn the_term_is_made_of_the_lemmas_halves() {
    let src = r#"abbrev t : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Q a → P a
t P Q e a q = simp e q

-- it computes: the map is the lemma's half applied
computes : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) (q : Q a) → t P Q e a q ≡ (e a).1 q
computes P Q e a q = refl
"#;
    with(src, |c| admitted(c, &["t", "computes"]));
}

/// A side that is itself a record type or a function type shows its variables only under that former, which the matcher's
/// first reading does not read: the round with the second reading finds them.
#[test]
fn a_side_that_is_a_former_is_read_by_the_second_reading() {
    let src = r#"and-unit : (A : Type 0) → (A × Unit {0}) ↔ A
and-unit A = (λ p. p.0, λ a. (a, tt))

unit-imp : (A : Type 0) → (Unit {0} → A) ↔ A
unit-imp A = (λ f. f tt, λ a _. a)

clean : (P : ℕ → Type 0) (a : ℕ) → P a → P a × Unit {0}
clean P a p = simp and-unit p

twice : (P : ℕ → Type 0) (a : ℕ) → P a → (P a × Unit {0}) × Unit {0}
twice P a p = simp and-unit p

both : (P : ℕ → Type 0) (a : ℕ) → P a → Unit {0} → P a × Unit {0}
both P a p = simp (and-unit, unit-imp) p
"#;
    with(src, |c| admitted(c, &["clean", "twice", "both"]));
}

#[test]
fn a_set_may_hold_iff_lemmas() {
    let src = r#"data Wrap {ℓ} (A : Type ℓ) : Type ℓ where
  wrap : A → Wrap A

abbrev unwrap {ℓ} : {A : Type ℓ} → Wrap A → A
unwrap (wrap a) = a

wrap-iff {ℓ} : (A : Type ℓ) → Wrap A ↔ A
wrap-iff A = (unwrap, wrap)

ruleset Both = (wrap-iff, +-zero)

by-a-set : (P : ℕ → Type 0) (a : ℕ) → P a → Wrap (P (a + zero))
by-a-set P a p = simp Both p

turned : (P : ℕ → Type 0) (a : ℕ) → Wrap (P a) → P a
turned P a w = simp (← (wrap-iff (P a))) w

closed-iff : Wrap (Wrap ℕ) ↔ ℕ
closed-iff = (λ w. unwrap (unwrap w), λ n. wrap (wrap n))

ruleset Closed = (closed-iff, +-zero)

by-the-closed : ℕ → Wrap (Wrap ℕ)
by-the-closed n = simp Closed n

by-the-other : (P : ℕ → Type 0) (a : ℕ) → P a → P (a + zero)
by-the-other P a p = simp Closed p
"#;
    with(src, |c| {
        admitted(c, &["by-a-set", "turned", "by-the-closed", "by-the-other"]);
        // (a member counts to its set)
        assert_eq!(
            said_of(c, "by-the-closed") + &said_of(c, "by-the-other"),
            ""
        );
    });
}

/// `simp L at h` states its own type after an `↔` step too.
#[test]
fn on_a_hypothesis_it_synthesizes() {
    let src = r#"under-a-let : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → (ℕ → P a) → Q a
under-a-let P Q e a h = let k = simp e at h in k zero
"#;
    with(src, |c| admitted(c, &["under-a-let"]));
}

/// With a bare variable for the side to be found, which everything fits, an `↔` lemma is no equation. The list is not refused for it:
/// the lemma is left what it was before there were `↔` steps.
#[test]
fn with_a_bare_side_it_is_no_equation() {
    let src = r#"abbrev imp-unit : (A : Type 0) → A ↔ (Unit {0} → A)
imp-unit A = (λ a _. a, λ f. f tt)

beside-a-path : (P : ℕ → Type 0) (a : ℕ) → P a → P (a + zero)
beside-a-path P a p = simp (+-zero, imp-unit) p

-- the other way its side is no bare variable
turned : (P : ℕ → Type 0) (a : ℕ) → P a → Unit {0} → P a
turned P a p = simp (← imp-unit) p

alone : (P : ℕ → Type 0) (a : ℕ) → P a → P a
alone P a p = simp imp-unit p
"#;
    with(src, |c| {
        admitted(c, &["beside-a-path", "turned"]);
        let (status, kind, said) = verdict(c, "alone");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{said}"
        );
    });
}

/// A line that follows a round of `↔` steps is coerced along at the level of what that round has left.
#[test]
fn a_line_after_a_step_to_another_level() {
    let src = r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (g : ℕ → ℕ) (a b : ℕ) (q : g a ≡ b) where
  up : ((n : ℕ) → P n ↔ Q (g n)) → Q b → P a
  up e h = simp (e, q) h

  down : ((n : ℕ) → Q n ↔ P (g n)) → P b → Q a
  down e h = simp (e, q) h
"#;
    with(src, |c| admitted(c, &["up", "down"]));
}

/// A lemma that fits its own result only as long as two numerals last is not taken to loop.
#[test]
fn a_lemma_that_peels_two_numerals_comes_to_rest() {
    let numeral = |n| (0..n).fold("zero".to_string(), |t, _| format!("suc ({t})"));
    let src = format!(
        "abbrev One : Type 0\nOne = Unit\n\nabbrev Below : ℕ → ℕ → Type 0\nBelow m zero = ℕ\nBelow zero (suc n) = One\nBelow (suc m) (suc n) = Below m n\n
step : (m n : ℕ) → Below (suc m) (suc n) ↔ (One → Below m n)\nstep m n = ((λ h _. h), (λ h. h tt))\n
ten : ({}One) → Below ({}) ({})\nten q = simp step q\n",
        "One → ".repeat(10),
        numeral(10),
        numeral(11)
    );
    with(&src, |c| admitted(c, &["ten"]));
}

/// No line of types is coerced along, so nothing is asked of the goal's sort. A Π over the interval is no type place.
#[test]
fn nothing_is_asked_of_the_goals_sort() {
    let src = r#"interval : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Q a → (i : 𝕀) → P a
interval P Q e a q = simp e (λ _. q)

with-a-path : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Q a → (i : 𝕀) → P a
with-a-path P Q e a q = simp (e, +-zero) (λ _. q)

-- a pretype with a type place
a-domain : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → (Q a → (i : 𝕀) → ℕ) → P a → (i : 𝕀) → ℕ
a-domain P Q e a h = simp e h
"#;
    with(src, |c| {
        admitted(c, &["a-domain"]);
        let (status, kind, said) = verdict(c, "interval");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
        let (status, kind, said) = verdict(c, "with-a-path");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteIntoPretype)),
            "{said}"
        );
    });
}

/// Congruences for the truncation, `Dec` and a sum, each at levels of its own; and a disjunction that stands for a truncated sum.
const CONGRUENCES: &str = r#"trunc {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
trunc e = (∥∥₁_rec squash₁ (λ x. ∣ e.0 x ∣₁), ∥∥₁_rec squash₁ (λ y. ∣ e.1 y ∣₁))

dec {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (Dec X ↔ Dec Y)
dec e = (elim [ yes x ↦ yes (e.0 x) | no n ↦ no (λ y. n (e.1 y)) ], elim [ yes y ↦ yes (e.1 y) | no n ↦ no (λ x. n (e.0 x)) ])

infixr 2 ◌⊎◌ ◌∨₁◌
data ◌⊎◌ {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

sum {ℓ ℓ' κ κ'} : {X : Type ℓ} {Y : Type ℓ'} {Z : Type κ} {W : Type κ'} → (X ↔ Y) → (Z ↔ W) → ((X ⊎ Z) ↔ (Y ⊎ W))
sum e f = (elim [ inl x ↦ inl (e.0 x) | inr z ↦ inr (f.0 z) ], elim [ inl y ↦ inl (e.1 y) | inr w ↦ inr (f.1 w) ])

abbrev ◌∨₁◌ {ℓ ℓ'} : Type ℓ → Type ℓ' → Type (ℓ ⊔ ℓ')
A ∨₁ B = ∥ A ⊎ B ∥₁

"#;

/// Through a former that is neither `→` nor `×` a function is carried by a congruence of the list: what stands for its `X` is a type
/// place.
#[test]
fn a_listed_congruence_leads_through_another_former() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a b : ℕ) where
  truncated : ∥ Q a ∥₁ → ∥ P a ∥₁
  truncated h = simp (e, trunc) h

  forth : ∥ P a ∥₁ → ∥ Q a ∥₁
  forth h = simp (e, trunc) at h

  -- the instance names the variable that the record type binds
  exists : ∥ ((n : ℕ) × R × Q n) ∥₁ → ∥ ((n : ℕ) × R × P n) ∥₁
  exists h = simp (e, trunc) h

  decided : Dec (Q a) → Dec (P a)
  decided h = simp (e, dec) h

  -- where nothing is rewritten under a hypothesis, its two sides are one
  one-summand : R ⊎ Q a → R ⊎ P a
  one-summand h = simp (e, sum) h

  both-summands : Q a ⊎ Q b → P a ⊎ P b
  both-summands h = simp (e, sum) h

  -- one congruence beneath another, through a call that stands for the two formers
  or : Q a ∨₁ (R ∨₁ Q b) → P a ∨₁ (R ∨₁ P b)
  or h = simp (e, trunc, sum) h

  or-forth : P a ∨₁ (R ∨₁ P b) → Q a ∨₁ (R ∨₁ Q b)
  or-forth h = simp (e, trunc, sum) at h

  -- beneath and above what needs no lemma
  between : ((n : ℕ) → ¬ ∥ (Q n → R) × Dec (Q a) ∥₁) → (n : ℕ) → ¬ ∥ (P n → R) × Dec (P a) ∥₁
  between h = simp (e, trunc, dec) h

  a-side : ∥ P a ∥₁ ↔ ∥ Q a ∥₁
  a-side = simp (e, trunc) ↔-refl

  -- turned round, it is the same congruence
  turned : ∥ Q a ∥₁ → ∥ P a ∥₁
  turned h = simp (e, ← trunc) h

  -- a hypothesis of the context is a congruence too
  local : (F : Type 0 → Type 0) (c : (X Y : Type 0) → (X ↔ Y) → (F X ↔ F Y)) → F (Q a) → F (P a)
  local F c h = simp (e, c) h
"#
    );
    with(&src, |c| {
        admitted(
            c,
            &[
                "truncated",
                "forth",
                "exists",
                "decided",
                "one-summand",
                "both-summands",
                "or",
                "or-forth",
                "between",
                "a-side",
                "turned",
                "local",
            ],
        );
    });
}

/// What a place becomes may stand at another level than the place: the congruence's level for it is read off what it has become.
#[test]
fn a_congruence_is_taken_at_the_level_of_what_is_left() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  up : ∥ Q a ∥₁ → ∥ P a ∥₁
  up h = simp (e, trunc) h

  down : ∥ P a ∥₁ → ∥ Q a ∥₁
  down h = simp (← e, trunc) h

  -- this one has a single level for both sides
  level {ℓ} : {X Y : Type ℓ} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  level = trunc

  at-one-level : ∥ Q a ∥₁ → ∥ P a ∥₁
  at-one-level h = simp (e, level) h
"#
    );
    with(&src, |c| {
        admitted(c, &["up", "down"]);
        let (status, kind, said) = verdict(c, "at-one-level");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
    });
}

/// A congruence rewrites nothing by itself, and leads nowhere where the list has no equation for what stands beneath it. Without it
/// the place is not reached, and the refusal says what is missing.
#[test]
fn a_congruence_alone_rewrites_nothing() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a : ℕ) where
  alone : ∥ P a ∥₁ → ∥ P a ∥₁
  alone h = simp trunc h

  nothing-beneath : ∥ R ∥₁ → ∥ R ∥₁
  nothing-beneath h = simp (e, trunc) h

  not-listed : ∥ Q a ∥₁ → ∥ P a ∥₁
  not-listed h = simp e h

  the-wrong-one : ∥ Q a ∥₁ → ∥ P a ∥₁
  the-wrong-one h = simp (e, dec) h
"#
    );
    with(&src, |c| {
        for n in ["alone", "nothing-beneath", "not-listed", "the-wrong-one"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {said}"
            );
            assert!(
                said.contains("only if the list holds a congruence"),
                "{n}: {said}"
            );
        }
    });
}

/// A hypothesis `X ↔ Y` both of whose sides the side to be found shows leads nowhere: it is a side condition like any other, and the
/// lemma is an equation, as it was before there were congruences.
#[test]
fn a_hypothesis_with_both_sides_shown_is_a_side_condition() {
    let src = r#"mod _ (P Q : ℕ → Type 0) (a : ℕ) (F G : Type 0 → Type 0 → Type 0) where
  both-shown : (c : (X Y : Type 0) → (X ↔ Y) → (F X Y ↔ G X Y)) (pq : P a ↔ Q a) → G (P a) (Q a) → F (P a) (Q a)
  both-shown c pq h = simp (c, pq) h

  not-proved : (c : (X Y : Type 0) → (X ↔ Y) → (F X Y ↔ G X Y)) → G (P a) (Q a) → F (P a) (Q a)
  not-proved c h = simp c h
"#;
    with(src, |c| {
        admitted(c, &["both-shown"]);
        let (status, kind, said) = verdict(c, "not-proved");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
        assert!(
            said.contains("side condition") || said.contains("nothing supplies"),
            "{said}"
        );
    });
}

/// Two hypotheses may share the side that the place does not show. The congruence is applied only if their shown sides become one type.
#[test]
fn two_hypotheses_that_share_a_side() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a b : ℕ) (c : (X Z Y : Type 0) → (X ↔ Y) → (Z ↔ Y) → ((X ⊎ Z) ↔ (Y ⊎ Y))) where
  one-type : Q a ⊎ Q a → P a ⊎ P a
  one-type h = simp (e, c) h

  two-types : Q a ⊎ Q a → P a ⊎ P b
  two-types h = simp (e, c) h
"#
    );
    with(&src, |c| {
        admitted(c, &["one-type"]);
        let (status, kind, said) = verdict(c, "two-types");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
    });
}

/// A side that computes to a bare variable fits every place, and what stands for the variable is the place again: such a lemma leads
/// nowhere.
#[test]
fn a_side_that_computes_to_a_variable_leads_nowhere() {
    let src = r#"abbrev Same : Type 0 → Type 0
Same X = X

mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) (c : (X Y : Type 0) → (X ↔ Y) → (Same X ↔ Same Y)) where
  same : ∥ Q a ∥₁ → ∥ P a ∥₁
  same h = simp (e, c) h
"#;
    with(src, |c| {
        let (status, kind, said) = verdict(c, "same");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
    });
}

/// The congruence's other side may mention the hypothesis, and so the proof of a side condition that was used beneath it. If that
/// is a variable which the goal binds, the variable's domain is no type place.
#[test]
fn what_a_congruence_leaves_may_show_a_bound_variable() {
    let src = r#"mod _ (P Q : Type 0) (R R' : Type 0) (p : P) (s : R → (P ↔ Q)) (t : R ↔ R') (c : (X Y : Type 0) (x : X) → (h : X ↔ Y) → ((x ≡ x) ↔ (h.0 x ≡ h.0 x))) where
  shown : ((v : R) → ((s v).0 p ≡ (s v).0 p)) → (v : R) → (p ≡ p)
  shown h = simp (s, t, c) h
"#;
    with(src, |c| admitted(c, &["shown"]));
}

/// A congruence that does not take what its part has become is passed over, and the next one of the list is tried, wherever it stands.
#[test]
fn the_next_congruence_is_tried() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  low : {X Y : Type 0} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  low = trunc

  after-it : ∥ Q a ∥₁ → ∥ P a ∥₁
  after-it h = simp (e, trunc, low) h

  before-it : ∥ Q a ∥₁ → ∥ P a ∥₁
  before-it h = simp (e, low, trunc) h

  nested : ∥ ∥ ∥ Q a ∥₁ ∥₁ ∥₁ → ∥ ∥ ∥ P a ∥₁ ∥₁ ∥₁
  nested h = simp (e, low, trunc) h
"#
    );
    with(&src, |c| admitted(c, &["after-it", "before-it", "nested"]));
}

/// Several congruences for one former do not walk again what the first has walked in vain. (Four of them over ten levels would make
/// 4¹⁰ walks.)
#[test]
fn what_was_walked_in_vain_is_not_walked_again() {
    let deep = |t: &str| format!("{}{t}{}", "∥ ".repeat(10), " ∥₁".repeat(10));
    let src = format!(
        "{CONGRUENCES}{}",
        r#"t1 {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
t1 = trunc

t2 {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
t2 = trunc

t3 {ℓ ℓ'} : {X : Type ℓ} {Y : Type ℓ'} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
t3 = trunc

by-a-path : (R R' : Type 0) (p : R ≡ R') → DEEP-R' → DEEP-R
by-a-path R R' p h = simp (p, trunc, t1, t2, t3) h
"#
        .replace("DEEP-R'", &deep("R'"))
        .replace("DEEP-R", &deep("R"))
    );
    with(&src, |c| admitted(c, &["by-a-path"]));
}

/// Congruences that stand right beneath one another double nothing: the inner instance is the outer hypothesis's proof. (A chain of
/// seventeen disjuncts is 32 congruences deep. With both functions written out at each, the term would have 2³² parts.)
#[test]
fn congruences_right_beneath_one_another_double_nothing() {
    let chain = |t: &str| format!("{}{t}", "R ∨₁ ".repeat(16));
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (R : Type 0) (a : ℕ) where
  back : CHAIN-Q → CHAIN-P
  back h = simp (e, trunc, sum) h

  forth : CHAIN-P → CHAIN-Q
  forth h = simp (e, trunc, sum) at h

  turned : CHAIN-P → CHAIN-Q
  turned h = simp (← e, ← trunc, ← sum) h
"#
        .replace("CHAIN-Q", &chain("Q a"))
        .replace("CHAIN-P", &chain("P a"))
    );
    with(&src, |c| admitted(c, &["back", "forth", "turned"]));
}

/// A listed congruence that is not applied is named in the refusal, with the reason.
#[test]
fn a_congruence_that_is_not_applied_is_told() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P : ℕ → Type 0) (Q : ℕ → Type 1) (P' : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (e' : (n : ℕ) → P n ↔ P' n) (a : ℕ) where
  one-level {ℓ} : {X Y : Type ℓ} → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  one-level = trunc

  level-moves : ∥ Q a ∥₁ → ∥ P a ∥₁
  level-moves h = simp (e, one-level) h

  decided : {X Y : Type 0} → Dec X → (X ↔ Y) → (∥ X ∥₁ ↔ ∥ Y ∥₁)
  decided _ = trunc

  a-condition : (d : Dec (P a)) → ∥ P' a ∥₁ → ∥ P a ∥₁
  a-condition d h = simp (e', decided, d) h
"#
    );
    with(&src, |c| {
        for (n, words) in [
            (
                "level-moves",
                "applied to what that part becomes is ill typed",
            ),
            ("a-condition", "proves no side condition for a congruence"),
        ] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {said}"
            );
            assert!(said.contains(words), "{n}: {said}");
        }
    });
}

/// The term is the congruence at the two functions, so it computes as the congruence does.
#[test]
fn the_term_is_the_congruence_at_the_two_functions() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"abbrev t : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) → Dec (Q a) → Dec (P a)
unfolding dec
t P Q e a h = simp (e, dec) h

computes : (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) (q : Q a) → t P Q e a (yes q) ≡ yes ((e a).1 q)
unfolding dec
computes P Q e a q = refl
"#
    );
    with(&src, |c| admitted(c, &["t", "computes"]));
}

/// A loop beneath a congruence is seen as it is elsewhere.
#[test]
fn what_goes_on_for_ever_beneath_a_congruence_is_seen() {
    let src = format!(
        "{CONGRUENCES}{}",
        r#"mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (a : ℕ) where
  a-ring : ∥ Q a ∥₁ → ∥ P a ∥₁
  a-ring q = simp (e, ← e, trunc) q

  grows : (g : (n : ℕ) → P n ↔ (P n × Q n)) → ∥ Q a ∥₁ → ∥ P a ∥₁
  grows g q = simp (g, trunc) q

  grows-beneath-itself : (g : (n : ℕ) → P n ↔ ∥ P n ∥₁) → ∥ Q a ∥₁ → ∥ P a ∥₁
  grows-beneath-itself g q = simp (g, trunc) q
"#
    );
    with(&src, |c| {
        let (status, kind, said) = verdict(c, "a-ring");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{said}"
        );
        assert!(said.contains("undo one another"), "{said}");
        for n in ["grows", "grows-beneath-itself"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {said}"
            );
            assert!(said.contains("by a rule of thumb"), "{n}: {said}");
        }
    });
}

/// The laws by which `Unit` leaves a pair or a function type, each at levels of its own: ordinary lemmas.
const UNIT_LAWS: &str = r#"true-and {ℓ ℓ'} : {X : Type ℓ} → (Unit {ℓ'} × X) ↔ X
true-and = (λ p. p.1, λ x. (tt, x))

and-true {ℓ ℓ'} : {X : Type ℓ} → (X × Unit {ℓ'}) ↔ X
and-true = (λ p. p.0, λ x. (x, tt))

imp-true {ℓ ℓ'} : {X : Type ℓ} → (X → Unit {ℓ'}) ↔ Unit {ℓ'}
imp-true = (λ _. tt, λ _ _. tt)

true-imp {ℓ ℓ'} : {X : Type ℓ} → (Unit {ℓ'} → X) ↔ X
true-imp = (λ f. f tt, λ x _. x)

"#;

/// A level parameter of a lemma may stand only under a binder of its side, or in the type of what stands there for an argument. The
/// second reading of the place finds it.
#[test]
fn a_level_is_found_under_a_binder_of_the_side() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"mod _ (P : ℕ → Type 0) (B : Type 1) (a : ℕ) where
  first : P a → Unit {0} × P a
  first h = simp true-and h

  last : P a → P a × Unit {0}
  last h = simp and-true h

  codomain : P a → Unit {0}
  codomain = simp imp-true tt

  domain : P a → Unit {0} → P a
  domain h = simp true-imp h

  under-a-binder : ((n : ℕ) → P n) → (n : ℕ) → Unit {0} × P n
  under-a-binder h = simp true-and h

  twice : Unit {0} → (n : ℕ) → P n → Unit {0}
  twice h = simp imp-true h

  higher : B → Unit {2} × B
  higher h = simp true-and h

  forth : Unit {0} × P a → P a
  forth h = simp true-and at h
"#
    );
    with(&src, |c| {
        admitted(
            c,
            &[
                "first",
                "last",
                "codomain",
                "domain",
                "under-a-binder",
                "twice",
                "higher",
                "forth",
            ],
        );
    });
}

/// A lemma whose levels the second reading has found, and which does not fit after all, is not said to want its levels written.
#[test]
fn a_level_that_was_found_is_not_asked_for() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"no-unit : (R S : Type 0) → S → S × R
no-unit R S h = simp and-true h
"#
    );
    with(&src, |c| {
        let (status, kind, said) = verdict(c, "no-unit");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
        assert!(!said.contains("write its level arguments"), "{said}");
    });
}

/// In a list that holds an `↔` equation, a fact is one too: what it proves is equivalent to `Unit`.
#[test]
fn a_fact_is_an_equation_with_unit() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"mod _ (P U : ℕ → Type 0) (W : ℕ → ℕ → Type 0) (R : Type 0) (a : ℕ) (u : (n : ℕ) → U n) (w : (m n : ℕ) → U m → W m n) where
  a-field : P a → U a × P a
  a-field h = simp (u, true-and) h

  forth : U a × P a → P a
  forth h = simp (u, true-and) at h

  -- the proof names the variable that the goal binds
  under-a-binder : ((n : ℕ) → P n) → (n : ℕ) → P n × U n
  under-a-binder h = simp (u, and-true) h

  a-domain : R → U a → R
  a-domain h = simp (u, true-imp) h

  the-goal : (n : ℕ) → R → U n
  the-goal = simp (u, imp-true) tt

  -- its own premise is a side condition, which the other fact proves
  conditional : P a → W a a × P a
  conditional h = simp (u, w, true-and) h

  -- a hypothesis is not rewritten by the fact that it is itself
  itself : (e : (n : ℕ) → U n ↔ P n) → (n : ℕ) → P n
  itself e = simp (u, e) at u

  -- without a law that takes `Unit` away it stays
  stays : Unit {0} × P a → U a × P a
  stays h = simp (u, true-imp) h

  -- at the level of what the fact proves
  higher : (B : ℕ → Type 2) (b : (n : ℕ) → B n) → Unit {2} × P a → B a × P a
  higher B b h = simp (b, true-imp) h
"#
    );
    with(&src, |c| {
        admitted(
            c,
            &[
                "a-field",
                "forth",
                "under-a-binder",
                "a-domain",
                "the-goal",
                "conditional",
                "itself",
                "stays",
                "higher",
            ],
        );
    });
}

/// Where its no would stand, a call with no last argument closes a goal that holds as it stands, and takes the one element of what is left.
#[test]
fn a_closing_call_takes_at_last_what_holds_as_it_stands() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"mod _ (P U : ℕ → Type 0) (R : Type 0) (f : ℕ → ℕ) (a : ℕ) (u : (n : ℕ) → U n) (e : (n : ℕ) → f (suc n) ≡ n) where
  by-refl : zero + f a ≡ f a
  by-refl = simp e

  at-a-blank : zero + f a ≡ f a
  at-a-blank = simp (e _)

  unit : (n : ℕ) → R → U n
  unit = simp (u, imp-true)

  under-a-binder : (n : ℕ) → U n × U a
  under-a-binder = simp (u, true-imp)

  one : Unit {0} × (R → Unit {0})
  one = simp e

  last-in-a-row : zero + f a ≡ f a
  last-in-a-row = first_of (rw e, simp e)

  followed : zero + f a ≡ f a
  followed = first_of (simp e, assumption)

  with-a-term : zero + f a ≡ f a
  with-a-term = simp e refl

  a-hypothesis : zero + f a ≡ f a → zero + f a ≡ f a
  a-hypothesis h = simp e at h

  apart : f a ≡ a
  apart = simp e

  more-is-left : U a × P a
  more-is-left = simp (u, true-imp)

  by-rw : R ≡ Unit {0} → R
  by-rw q = rw q
"#
    );
    with(&src, |c| {
        let by_refl = "used no entry of its list: `refl` proves this goal as it stands";
        for (n, note) in [
            ("by-refl", by_refl),
            ("at-a-blank", by_refl),
            ("unit", ""),
            ("under-a-binder", "never applied `true-imp`"),
            ("one", "used no entry of its list: this goal has just one"),
            ("last-in-a-row", by_refl),
            ("followed", by_refl),
        ] {
            admitted(c, &[n]);
            let said = said_of(c, n);
            let told = said.contains(note) && said.is_empty() == note.is_empty();
            assert!(told, "{n}: {said}");
        }
        for (n, kind, refl) in [
            ("with-a-term", EK::RewriteNoOccurrence, true),
            ("a-hypothesis", EK::RewriteNoOccurrence, false),
            ("apart", EK::RewriteNoOccurrence, false),
            ("more-is-left", EK::NoProofFound, false),
            ("by-rw", EK::NoProofFound, false),
        ] {
            let said = said_of(c, n);
            assert_eq!(verdict(c, n).1, Some(kind), "{n}: {said}");
            assert_eq!(said.contains("`refl` proves"), refl, "{n}: {said}");
        }
    });
}

/// Where two instances fit, the constant path does not take the place of the refusal.
#[test]
fn a_closing_call_passes_over_no_ambiguity() {
    let src = r#"data S : Type 0 where
  base : S
  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]

record K : Type 0 where
  p : base ≡ base

abbrev turn : (A : Type 0) → ⦃c : K⦄ → (base ≡ base) ↔ (zero ≡ zero)
turn A ⦃c = c⦄ = (λ _. refl, λ _. c.p)

instance abbrev k1 : K
k1 = record { p = λ i. loop i }

abbrev one : base ≡ base
one = simp (turn K)

instance abbrev k2 : K
k2 = record { p = λ i. hcom 0 1 base [ i = 0 ↦ j. loop j | i = 1 ↦ j. base ] }

two : base ≡ base
two = simp (turn K)

is-the-loop : one ≡ (λ i. loop i)
is-the-loop = refl

-- the side names the instance
record M : Type 0 where
  a : S
  l : a ≡ a

abbrev by-the-side : ⦃m : M⦄ → (m.a ≡ m.a) ↔ (zero ≡ zero)
by-the-side ⦃m = m⦄ = (λ _. refl, λ _. m.l)

instance abbrev m1 : M
m1 = record { a = base; l = k1.p }

instance abbrev m2 : M
m2 = record { a = base; l = k2.p }

in-the-match : base ≡ base
in-the-match = simp by-the-side

-- a side condition asks for it
data D : Type 0 where
  d : (base ≡ base) → D

abbrev of-k : ⦃k : K⦄ → D
of-k ⦃k = k⦄ = d k.p

abbrev by-d : D → (base ≡ base) ↔ (zero ≡ zero)
by-d (d q) = (λ _. refl, λ _. q)

below : base ≡ base
below = simp (by-d, of-k)

-- the look-up is not made under a dimension that its type names
record E (n : ℕ) : Type 0 where
  e : ℕ

instance all : {n : ℕ} → E n
all = record { e = zero }

abbrev at : ℕ → S
at n = base

abbrev round : (n : ℕ) ⦃x : E n⦄ → at n ≡ base
round n = λ i. loop i

-- nothing fits, and the path may be a loop
idle : (f : ℕ → S) → ((n : ℕ) → f n ≡ base) → base ≡ base
idle f e = simp e

-- a truncation is no such type
data Q : Type 0 where
  mk : ℕ → Q
  eq : (n : ℕ) (i : 𝕀) → Q [ i = 0 ↦ mk n | i = 1 ↦ mk zero ]
  hub : (S → Q) → Q
  spoke : (s : S) (f : S → Q) (i : 𝕀) → Q [ i = 0 ↦ hub f | i = 1 ↦ f s ]

truncated : (f : ℕ → Q) → ((n : ℕ) → f n ≡ mk n) → mk zero ≡ mk (zero + zero)
truncated f e = simp e

not-made : (p : zero ≡ zero) → Path ((i : 𝕀) → S [ ]) (λ i. at (p i)) (λ i. base)
not-made p = simp round
"#;
    with(src, |c| {
        admitted(c, &["one", "is-the-loop", "truncated"]);
        for n in ["two", "in-the-match", "below", "idle", "not-made"] {
            assert_eq!(verdict(c, n).1, Some(EK::RewriteNoOccurrence), "{n}");
        }
    });
}

/// Nor where a count has ended the rounds of a side condition.
#[test]
fn a_closing_call_takes_no_value_by_a_count() {
    let mut src = String::from(
        "data S : Type 0 where\n  base : S\n  loop : (i : 𝕀) → S [ i = 0 ↦ base | i = 1 ↦ base ]\n\nrecord B : Type 0 where\n  it : S\n\n\
         abbrev b : B\nb = record { it = base }\n\n",
    );
    for (name, rounds) in [("near", 7), ("far", 8)] {
        let at = format!("{}a{}", "(s ".repeat(rounds), ")".repeat(rounds));
        src += &format!(
            "{name} : (f g s : ℕ → ℕ) (a : ℕ) → ((x : ℕ) → f x ≡ g (f (s x))) → g zero ≡ zero → f {at} ≡ zero\n    \
             → (f a ≡ zero → (b ≡ b) ↔ (zero ≡ zero)) → b ≡ b\n\
             {name} f g s a step gone stop by = simp (by, stop, step, gone)\n\n"
        );
    }
    with(&src, |c| {
        admitted(c, &["near"]);
        assert_eq!(verdict(c, "far").1, Some(EK::RewriteNoOccurrence));
    });
}

/// It builds no record with a field that is private to another module, however deep.
#[test]
fn a_closing_call_writes_no_private_field() {
    let other = "pub record Shut : Type 0 where\n  it : Unit {0}\n\npub record Seen : Type 0 where\n  pub it : Unit {0}\n";
    let mut src = format!("from lib.Other use Shut, Seen\n{BASE}");
    for it in ["Shut", "Seen"] {
        src += &format!(
            "mod _ (P : Type 0) (e : P ↔ {it}) where\n  idle{it} : {it}\n  idle{it} = simp e\n\n  left{it} : P\n  left{it} = simp e\n\n  deep{it} : Unit {{0}} × (ℕ → {it})\n  deep{it} = simp e\n\n"
        );
    }
    antt_terms::with_large_stack(move |stack| {
        use crate::session::{CheckOptions, MemoryModules, check_with};
        let mut files = MemoryModules([("lib.Other".into(), other.into())].into_iter().collect());
        let c = check_with(&src, "lib.App", &mut files, CheckOptions::on(stack));
        admitted(&c, &["idleSeen", "leftSeen", "deepSeen"]);
        for n in ["idleShut", "leftShut", "deepShut"] {
            assert_eq!(verdict(&c, n).0, Status::Rejected, "{n}");
        }
    });
}

/// An `↔` entry whose side is a bare variable is no equation, so a fact beside it alone is none either, and the list is refused as it
/// was.
#[test]
fn a_fact_beside_no_equation_is_none() {
    let src = r#"mod _ (U : ℕ → Type 0) (a : ℕ) (u : (n : ℕ) → U n) (same : (X : Type 0) → X ↔ X) where
  bare : Unit {0} → U a
  bare h = simp (same, u) h
"#;
    with(src, |c| {
        let (status, kind, said) = verdict(c, "bare");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteUndetermined)),
            "{said}"
        );
        assert!(said.contains("is a bare variable"), "{said}");
    });
}

/// `rw` names the `↔` entry that it cannot rewrite by, and does not ask to unfold it.
#[test]
fn rw_names_the_iff_that_it_cannot_use() {
    let src = r#"shut : (P : ℕ → Type 0) (n : ℕ) → P n ↔ P (zero + n)
shut P n = ↔-refl

mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (f : ℕ → ℕ) (a b : ℕ) (p : a ≡ b) where
  alone : Q a → P a
  alone q = rw e q

  alone-by-name : Q a → P a
  alone-by-name q = rw shut q

  no-equation : Q a → P a
  no-equation q = rw (shut, e) q

  before-a-term : Q b → P a
  before-a-term q = rw (p, shut) q

  at-a-term : P a → Q b
  at-a-term h = rw (shut, p) at h

  applied : P a → Q b
  applied h = rw (e b, p) at h

  no-occurrence : P b → Q b
  no-occurrence h = rw (shut, p) at h

  not-closed : P a
  not-closed = rw (p, e)

  idle : P b → P a
  idle h = rw (p, e b) h

  serves : (l : (n : ℕ) → (P n ↔ Q n) → f n ≡ n) → f a ≡ a
  serves l = rw (l, e)

  serves-applied : (l : (n : ℕ) → (P n ↔ Q n) → f n ≡ n) → f a ≡ a
  serves-applied l = rw (l, e a)
"#;
    with(src, |c| {
        for (n, entry) in [
            ("alone", "e"),
            ("alone-by-name", "shut"),
            ("no-equation", "shut"),
            ("before-a-term", "shut"),
            ("at-a-term", "shut"),
            ("applied", "e b"),
            ("no-occurrence", "shut"),
            ("not-closed", "e"),
            ("idle", "e b"),
        ] {
            let (said, told) = (said_of(c, n), format!("`{entry}` states an `↔`"));
            assert_eq!(said.matches(&told).count(), 1, "{n}: {said}");
            assert!(!said.contains("unfolding"), "{n}: {said}");
            let stands = verdict(c, n).0 == Status::Admitted;
            assert_eq!(stands, n == "idle", "{n}: {said}");
        }
        for n in ["serves", "serves-applied"] {
            admitted(c, &[n]);
            assert_eq!(said_of(c, n), "", "{n}");
        }
    });
}

/// A note tells of a declared function that does not unfold where the form stands, and of a lemma that does nothing.
#[test]
fn a_function_that_cannot_be_opened_is_noted() {
    let src = r#"dbl : ℕ → ℕ
dbl n = n + n

idle : (n : ℕ) → n ≡ n → ℕ × (n ≡ n)
idle n p = (n, p)

mod _ (P Q : ℕ → Type 0) (a : ℕ) (e : (n : ℕ) → P n ↔ Q n) where
  shut : ℕ × Q (dbl a) → ℕ × P (dbl a)
  shut h = simp (dbl, e) h

  does-nothing : Q a → P a
  does-nothing h = simp (idle, e) h
"#;
    with(src, |c| {
        for n in ["shut", "does-nothing"] {
            admitted(c, &[n]);
            let d = c.decls.iter().find(|d| d.name == n).expect("declared");
            let told = |(_, note): &(_, String)| note.contains("does not unfold here");
            assert!(d.notes.iter().any(told), "{n}: {:?}", d.notes);
        }
    });
}

/// Nor is a declared lemma rewritten by the fact that it is itself, whole or applied.
#[test]
fn a_declared_lemma_is_not_rewritten_by_itself() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"Q : ℕ → Type 0
Q n = n ≡ n

qq : (n : ℕ) → Q n
unfolding Q
qq n = refl

whole : (n : ℕ) → Unit {0}
whole = simp (qq, true-and) at qq

a-call : Unit {0}
a-call = simp (qq, true-and) at (qq zero)
"#
    );
    with(&src, |c| {
        for n in ["whole", "a-call"] {
            let (status, _, said) = verdict(c, n);
            assert_eq!(status, Status::Rejected, "{n}: {said}");
            assert!(said.contains("does not unfold here"), "{n}: {said}");
        }
    });
}

/// The halves of an `↔` are places, and a fact that applies an argument under a binder is no rule: the primer's ways round pass.
#[test]
fn the_ways_round_the_halves_and_an_applied_argument() {
    let src = r#"curry : {A B C : Type 0} → (A × B → C) ↔ (A → B → C)
curry = (λ f x y. f (x, y), λ f h. f h.0 h.1)

itself : {A : Type 0} → (A ↔ A) ↔ Unit {0}
itself = (λ _. tt, λ _. (λ a. a, λ a. a))

data Some (A : Type 0) : Type 0 where
  some : A → Some A

hit : (f : ℕ → ℕ) (a : ℕ) → Some ((x : ℕ) × f x ≡ f a)
hit f a = some (a, refl)

mod _ (P A B C : Type 0) (e : P ↔ A × B) (f : ℕ → ℕ) (a : ℕ) where
  curried : P ↔ A × B
  curried = simp (e, curry) (λ x. x, λ x. x)

  with-the-lemma : P ↔ A × B
  with-the-lemma = simp (e, curry, itself)

  in-a-pair : A × (B × C → P) ↔ A × (B → C → P)
  in-a-pair = simp (itself, curry)

  by-search : A × (B × C → P) ↔ A × (B → C → P)
  by-search = simp (itself, curry) search

  bare : Some ((x : ℕ) × f x ≡ f a)
  bare = simp (hit, curry) tt

  written : Some ((x : ℕ) × f x ≡ f a)
  written = simp (hit f, curry) tt
"#;
    with(src, |c| {
        admitted(c, &["with-the-lemma", "by-search", "written"]);
        for n in ["curried", "in-a-pair", "bare"] {
            let (status, _, said) = verdict(c, n);
            assert_eq!(status, Status::Rejected, "{n}: {said}");
        }
    });
}

/// A level that nothing can show is asked for, though another place, read under its binders, is no instance of the lemma. And the refusal
/// says where an `↔` lemma is tried.
#[test]
fn a_level_that_nothing_shows_is_asked_for() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"phantom {ℓ ℓ''} : {X : Type ℓ} → (Unit {0} × X) ↔ X
phantom = true-and

asked : (R S P : Type 0) → (R × S → P) → R × S → Unit {0} × P
asked R S P h = simp phantom h
"#
    );
    with(&src, |c| {
        let (status, kind, said) = verdict(c, "asked");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
        assert!(said.contains("write its level arguments"), "{said}");
        assert!(said.contains("read as a pair"), "{said}");
    });
}

/// What is no such equation: a fact in a list with no `↔` equation as it is written; a definition that is listed to be opened; a
/// negation; a family of types; a lemma that ends in one of its own variables.
#[test]
fn what_is_no_equation_with_unit() {
    let src = format!(
        "{UNIT_LAWS}{}",
        r#"abbrev twice : ℕ → ℕ
twice n = n + n

mod _ (P U : ℕ → Type 0) (R : Type 0) (a : ℕ) (u : (n : ℕ) → U n) (e : (n : ℕ) → P n ↔ U n) where
  -- the rounds by paths are all that there are
  no-iff : U (a + zero) → U a
  no-iff h = simp (+-zero, u) at h

  -- `ℕ` stays, though `twice` ends in it
  opened : (ℕ → P (a + a)) → ℕ → U (twice a)
  opened h = simp (twice, ← e) h

  negation : (n : ¬ R) → (⊥ → P a) → ⊥ → U a
  negation n h = simp (n, ← e) h

  -- a plain function is no lemma: `S` stays
  plain : (S : Type 0) (f : R → S) → (S → P a) → S → U a
  plain S f h = simp (f, ← e) h

  variable : (ex : (A : Type 0) → ⊥ → A) → (R → P a) → R → U a
  variable ex h = simp (ex, ← e) h
"#
    );
    with(&src, |c| {
        admitted(c, &["no-iff", "opened", "negation", "plain", "variable"])
    });
}

/// A record type of three fields or more is flat, and has no pair in it for a law about pairs to fit. Each tail of it is tried as the
/// pair of its first field and the rest, and what that becomes takes the tail's place.
#[test]
fn a_law_about_pairs_fits_a_tail_of_a_flat_record_type() {
    let src = format!(
        "{CONGRUENCES}{UNIT_LAWS}{}",
        r#"mod _ (P U : ℕ → Type 0) (R S : Type 0) (a : ℕ) (u : (n : ℕ) → U n) where
  first : R × P a → Unit {0} × R × P a
  first h = simp true-and h

  middle : R × P a → R × Unit {0} × P a
  middle h = simp true-and h

  last : R × P a → R × P a × Unit {0}
  last h = simp and-true h

  -- what the tail becomes is a record type, whose fields take the tail's place
  of-four : R × S × P a → R × Unit {0} × S × P a
  of-four h = simp true-and h

  -- under a field that the tail mentions
  dependent : (n : ℕ) × P n → (n : ℕ) × Unit {0} × P n
  dependent h = simp true-and h

  dependent-of-four : (n : ℕ) × R × P n → (n : ℕ) × R × Unit {0} × P n
  dependent-of-four h = simp true-and h

  dependent-spliced : (n : ℕ) × R × P n → (n : ℕ) × Unit {0} × R × P n
  dependent-spliced h = simp true-and h

  first-forth : Unit {0} × R × P a → R × P a
  first-forth h = simp true-and at h

  middle-forth : R × Unit {0} × P a → R × P a
  middle-forth h = simp true-and at h

  of-four-forth : R × Unit {0} × S × P a → R × S × P a
  of-four-forth h = simp true-and at h

  dependent-forth : (n : ℕ) × Unit {0} × P n → (n : ℕ) × P n
  dependent-forth h = simp true-and at h

  dependent-spliced-forth : (n : ℕ) × Unit {0} × R × P n → (n : ℕ) × R × P n
  dependent-spliced-forth h = simp true-and at h

  -- a last field that is a record type in the text stays one field
  nested : R × (S × P a) → R × Unit {0} × (S × P a)
  nested h = simp true-and h

  nested-forth : (n : ℕ) × Unit {0} × (S × P n) → (n : ℕ) × (S × P n)
  nested-forth h = simp true-and at h

  several : R × P a → Unit {0} × R × Unit {0} × P a × Unit {0}
  several h = simp (true-and, and-true) h

  -- "there is an n with U n and P n", where a fact proves U n
  exists : ∥ ((n : ℕ) × P n) ∥₁ → ∥ ((n : ℕ) × U n × P n) ∥₁
  exists h = simp (u, true-and, trunc) h

abbrev carried : (R S : Type 0) → R × Unit {0} × S → R × S
unfolding true-and
carried R S h = simp true-and at h

computes : (R S : Type 0) (r : R) (s : S) → carried R S (r, tt, s) ≡ (r, s)
unfolding true-and
computes R S r s = refl
"#
    );
    with(&src, |c| {
        admitted(
            c,
            &[
                "first",
                "middle",
                "last",
                "of-four",
                "dependent",
                "dependent-of-four",
                "dependent-spliced",
                "first-forth",
                "middle-forth",
                "of-four-forth",
                "dependent-forth",
                "dependent-spliced-forth",
                "nested",
                "nested-forth",
                "several",
                "exists",
                "carried",
                "computes",
            ],
        );
    });
}

/// A lemma's variable that stands applied to variables which the lemma's own side binds, no two alike, is found by the second reading:
/// where `p x` stands under `(x : A) → …`, `p` is what stands there in the place, under `λ x`.
#[test]
fn a_variable_applied_to_bound_variables_is_found() {
    let src = r#"mod _ (A S : Type 0) (P Q : A → Type 0) (R : A → A → Type 0) (B : A → Type 1) (g : A → A) (T : (A → A) → A) (W : A → Type 0)
    (all-and : (p q : A → Type 0) → ((x : A) → p x × q x) ↔ (((x : A) → p x) × ((x : A) → q x)))
    (ex-eq : (f : A → A) (p : A → Type 0) → ((b : A) × ((a : A) × (f a ≡ b)) × p b) ↔ ((a : A) × p (f a)))
    (turn : (r : A → A → Type 0) → ((x y : A) → r y x) ↔ S)
    (twice : (p : A → Type 0) → ((x : A) → p x × p x) ↔ ((x : A) → p x))
    (by-a-path : (f : A → A) → T (λ x. g (f x)) ≡ g (T f)) where
  plain : ((x : A) → P x) × ((x : A) → Q x) → (x : A) → P x × Q x
  plain h = simp all-and h

  forth : ((x : A) → P x × Q x) → ((x : A) → P x) × ((x : A) → Q x)
  forth h = simp all-and at h

  -- what stands there need not be a call at the variable
  compound : ((x : A) → P (g x)) × ((x : A) → R x x) → (x : A) → P (g x) × R x x
  compound h = simp all-and h

  -- nor mention it
  constant : ((x : A) → S) × ((x : A) → Q x) → (x : A) → S × Q x
  constant h = simp all-and h

  -- under two binders, of which each variable is applied to one
  nested : (a : A) × P (g a) → (b : A) × ((a : A) × (g a ≡ b)) × P b
  nested h = simp ex-eq h

  -- in another order than they are bound in
  turned : S → (x y : A) → R y x
  turned h = simp turn h

  -- met again, it must stand for the same
  again : ((x : A) → P x) → (x : A) → P x × P x
  again h = simp twice h

  -- in a round by paths
  a-path : W (g (g (T (λ x. x)))) → W (T (λ x. g (g x)))
  a-path h = simp by-a-path h

  not-the-same : ((x : A) → P x) → (x : A) → P x × Q x
  not-the-same h = simp twice h
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "plain", "forth", "compound", "constant", "nested", "turned", "again", "a-path",
            ],
        );
        let (status, kind, said) = verdict(c, "not-the-same");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
    });
}

/// Met again where another type stands, the variable is given up: nothing is compared at a type that it does not have. And it may stand
/// alone besides, before or after.
#[test]
fn an_applied_variable_met_again() {
    let src = r#"mod _ (A S : Type 0) (P : A → Type 0) (Q : (X Y : Type 0) → X → Y → Type 0) (h : A → A × A)
    (law : (X : Type 0) (p : A → X) → ((x : A) → Q X X (p x) (p x)) ↔ S)
    (alone-last : (p : A → Type 0) → (((x : A) → p x) × (p ≡ p)) ↔ S)
    (alone-first : (p : A → Type 0) → ((p ≡ p) × ((x : A) → p x)) ↔ S) where
  one-type : S → (x : A) → Q (A × A) (A × A) (h x) (h x)
  one-type s = simp law s

  two-types : S → (x : A) → Q (A → A) (A × A) (λ y. y) (h x)
  two-types s = simp law s

  last : S → ((x : A) → P x) × (P ≡ P)
  last s = simp alone-last s

  first : S → (P ≡ P) × ((x : A) → P x)
  first s = simp alone-first s
"#;
    with(src, |c| {
        admitted(c, &["one-type", "last", "first"]);
        let (status, kind, said) = verdict(c, "two-types");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence)),
            "{said}"
        );
    });
}

/// Its level is read off the type of what stands there.
#[test]
fn the_level_of_an_applied_variable_is_found() {
    let src = r#"all-and {ℓ ℓ' κ} : {A : Type ℓ} {p : A → Type ℓ'} {q : A → Type κ} → ((x : A) → p x × q x) ↔ (((x : A) → p x) × ((x : A) → q x))
all-and = (λ h. (λ x. (h x).0, λ x. (h x).1), λ h x. (h.0 x, h.1 x))

levels : (A : Type 0) (P : A → Type 0) (B : A → Type 1) → ((x : A) → P x) × ((x : A) → B x) → (x : A) → P x × B x
levels A P B h = simp all-and h
"#;
    with(src, |c| admitted(c, &["levels"]));
}

/// Outside that fragment a variable applied is no pattern, as before: applied twice to one variable, to something that is no bound
/// variable, or where what stands there mentions a bound variable that it is not applied to.
#[test]
fn outside_the_pattern_fragment_nothing_is_found() {
    let src = r#"mod _ (A S : Type 0) (P : A → Type 0) (R : A → A → Type 0) (g : A → A) (a : A)
    (diagonal : (r : A → A → Type 0) → ((x : A) → r x x) ↔ S)
    (at-a-call : (p : A → Type 0) → ((x : A) → p (g x)) ↔ S)
    (at-a-constant : (p : A → Type 0) → ((x : A) → p a) ↔ S)
    (escapes : (p : A → Type 0) → ((x y : A) → p x) ↔ S) where
  repeated : S → (x : A) → R x x
  repeated h = simp diagonal h

  a-call : S → (x : A) → P (g x)
  a-call h = simp at-a-call h

  a-constant : S → (x : A) → P a
  a-constant h = simp at-a-constant h

  escaping : S → (x y : A) → R x y
  escaping h = simp escapes h
"#;
    with(src, |c| {
        for n in ["repeated", "a-call", "a-constant", "escaping"] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteNoOccurrence)),
                "{n}: {said}"
            );
        }
    });
}

/// An equation whose other side holds an instance of the side that it rewrites fits its own result, whatever its arguments are. Applied so
/// eight rounds running, it is refused by name, and not at the step limit: at another term in each round, under a binder of what
/// it has put, and at the place itself.
#[test]
fn an_equation_that_nests_its_own_side_is_refused_early() {
    let src = r#"mod _ (P : ℕ → Type 0) (R S : Type 0) (h s : ℕ → ℕ) (a : ℕ) where
  another-term : (e : (n k : ℕ) → h (n + k) ≡ h (s n + k)) → h (a + a) ≡ h (a + a)
  another-term e = simp e refl

  the-next : (e : (n : ℕ) → P n ↔ P (suc n)) → R → P a
  the-next e r = simp e r

  in-a-codomain : (e : (n : ℕ) → P n ↔ (R → P n)) → R → P a
  in-a-codomain e r = simp e r

  under-a-binder : (e : (n : ℕ) → P n ↔ ((m : ℕ) → P n)) → R → P a
  under-a-binder e r = simp e r
"#;
    with(src, |c| {
        for n in [
            "another-term",
            "the-next",
            "in-a-codomain",
            "under-a-binder",
        ] {
            let (status, kind, said) = verdict(c, n);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::RewriteUndetermined)),
                "{n}: {said}"
            );
            assert!(
                said.contains("fits its own result again")
                    || said.contains("contains that same term"),
                "{n}: {said}"
            );
        }
    });
}

/// An equation that is applied to its own result only as long as the goal's own terms let it comes to rest, and is not refused: a
/// recursion over a list that is written out; a law that splits a function into a pair, over pairs in pairs; an equation that unfolds
/// a recursion, down from a numeral or up to a bound, whose own side comes back under a call that computes; and one with a side condition
/// that ceases to hold.
#[test]
fn an_equation_that_uses_the_goal_up_is_not_refused() {
    let src = r#"abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

abbrev natcase : ℕ → ℕ → ℕ → ℕ
natcase zero z s = z
natcase (suc n) z s = s

mod _ (it f g : ℕ → ℕ) (IsPos : ℕ → Type 0) (pos : (n : ℕ) → IsPos (suc n)) (it-def : (n : ℕ) → it n ≡ natcase n zero (suc (it (pred n)))) (step : (n : ℕ) → IsPos n → f n ≡ g (f (pred n))) where
  unfolded : it (suc (suc (suc (suc zero)))) ≡ suc (suc (suc (suc zero)))
  unfolded = simp it-def refl

  guarded : f (suc (suc (suc (suc zero)))) ≡ g (g (g (g (f zero))))
  guarded = simp (step, pos) refl

abbrev below4 : ℕ → ℕ → ℕ → ℕ
below4 i z s = natcase i s (natcase (pred i) s (natcase (pred (pred i)) s (natcase (pred (pred (pred i))) s z)))

infixr 5 ◌∷◌
data List : Type 0 where
  [] : List
  ◌∷◌ : ℕ → List → List

abbrev take : ℕ → List → List
take zero xs = []
take (suc n) [] = []
take (suc n) (x ∷ xs) = x ∷ take n xs

-- what is around the places uses the layers up
a-stream : (S : ℕ → List) (from : (n : ℕ) → S n ≡ n ∷ S (suc n)) → take (suc (suc (suc (suc (suc zero))))) (S zero) ≡ zero ∷ (suc zero ∷ (suc (suc zero) ∷ (suc (suc (suc zero)) ∷ (suc (suc (suc (suc zero))) ∷ []))))
a-stream S from = simp from refl

counts-up : (up : ℕ → ℕ) (up-def : (i : ℕ) → up i ≡ below4 i zero (suc (up (suc i)))) → up zero ≡ suc (suc (suc (suc zero)))
counts-up up up-def = simp up-def refl

mod _ (L A : Type 0) (nil : L) (cons : ℕ → L → L) (len : L → ℕ) (a : ℕ) (P Q : A → Type 0)
    (at-nil : len nil ≡ zero) (at-cons : (x : ℕ) (xs : L) → len (cons x xs) ≡ suc (len xs))
    (all-and : (p q : A → Type 0) → ((x : A) → p x × q x) ↔ (((x : A) → p x) × ((x : A) → q x))) where
  six : len (cons a (cons a (cons a (cons a (cons a (cons a nil)))))) ≡ suc (suc (suc (suc (suc (suc zero)))))
  six = simp (at-cons, at-nil) refl

  pairs-in-pairs : (((((x : A) → P x) × ((x : A) → Q x)) × ((x : A) → P x)) × ((x : A) → Q x)) × ((x : A) → P x) → (x : A) → (((P x × Q x) × P x) × Q x) × P x
  pairs-in-pairs h = simp all-and h
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "unfolded",
                "guarded",
                "a-stream",
                "counts-up",
                "six",
                "pairs-in-pairs",
            ],
        )
    });
}

/// A constructor that is listed is a rule like a lemma with its type: for a side condition of `simp`, and for `search`.
#[test]
fn a_listed_constructor_is_a_rule() {
    let src = r#"abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

data IsPos : ℕ → Type 0 where
  pos : (n : ℕ) → IsPos (suc n)

data Even : ℕ → Type 0 where
  even-zero : Even zero
  even-step : (n : ℕ) → Even n → Even (suc (suc n))

mod _ (f g : ℕ → ℕ) (step : (n : ℕ) → IsPos n → f n ≡ g (f (pred n))) where
  a-side-condition : f (suc (suc zero)) ≡ g (g (f zero))
  a-side-condition = simp (step, pos) refl

by-search : IsPos (suc (suc zero))
by-search = search pos

with-a-premise : Even (suc (suc (suc (suc zero))))
with-a-premise = search (even-step, even-zero)
"#;
    with(src, |c| {
        admitted(c, &["a-side-condition", "by-search", "with-a-premise"])
    });
}

/// A listed constructor of a data type with parameters and level parameters is a rule too. It is taken as a lemma over those, and they
/// are found anew for each instance, as a declared lemma's arguments and levels are.
#[test]
fn a_listed_constructor_is_a_lemma_at_its_types_parameters() {
    let src = r#"infixr 2 ◌⊎◌
data ◌⊎◌ {ℓ ℓ'} (A : Type ℓ) (B : Type ℓ') : Type (ℓ ⊔ ℓ') where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

infixr 5 ◌∷◌
data List {ℓ} (A : Type ℓ) : Type ℓ where
  [] : List A
  ◌∷◌ : A → List A → List A

data All {ℓ} {A : Type ℓ} (P : A → Type 0) : List A → Type ℓ where
  all-nil : All P []
  all-cons : (x : A) (xs : List A) → P x → All P xs → All P (x ∷ xs)

data Even : ℕ → Type 0 where
  even-zero : Even zero
  even-step : (n : ℕ) → Even n → Even (suc (suc n))

mod _ (R S : Type 0) (T : Type 1) (r : R) (t : T) (f g : ℕ → ℕ) (step : (n : ℕ) → S ⊎ Even n → f n ≡ g n) where
  left : R ⊎ S
  left = search inl

  at-another-level : S ⊎ T
  at-another-level = search inr

  at-two-instances : (S ⊎ R) ⊎ T
  at-two-instances = search (inl, inr)

  no-field : All Even []
  no-field = search all-nil

  over-a-list : All Even (zero ∷ [])
  over-a-list = search (all-cons, all-nil, even-zero)

  a-side-condition : f zero ≡ g zero
  a-side-condition = simp (step, inr, even-zero) refl

mod _ (X : Type 0) where
  data Box : Type 0 where
    box : X → Box

  in-its-block : X → Box
  in-its-block x = search box

outside-its-block : ℕ → Box ℕ
outside-its-block n = search box

data Red : Type 0 where
  mk : ℕ → Red

data Blue : Type 0 where
  mk : ℕ → Blue

a-shared-name : ℕ → Red × Blue
a-shared-name n = (search mk, search mk)

data One : Type 0 where
  mk : One

-- one of those that share the name takes no argument
a-shared-name-with-no-argument : One
a-shared-name-with-no-argument = search mk

-- it is a given too: it fills an argument of exactly its type
a-given : (f : ℕ → ℕ) (k : ((n : ℕ) → Even n → Even (suc (suc n))) → ℕ) (e : (h : (n : ℕ) → Even n → Even (suc (suc n))) → f zero ≡ k h) → f zero ≡ k even-step
a-given f k e = simp (e, even-step) refl

abbrev found-whole : ℕ → ℕ
found-whole = search suc

it-is-suc : found-whole zero ≡ suc zero
it-is-suc = refl
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "left",
                "at-another-level",
                "at-two-instances",
                "no-field",
                "over-a-list",
                "a-side-condition",
                "in-its-block",
                "outside-its-block",
                "a-shared-name",
                "a-shared-name-with-no-argument",
                "a-given",
                "it-is-suc",
            ],
        )
    });
}

/// A listed path constructor of one dimension is a lemma too: it proves the path that it is.
#[test]
fn a_listed_path_constructor_is_a_lemma() {
    let src = r#"data Q {ℓ} (A : Type ℓ) : Type ℓ where
  pt : A → Q A
  glue : (x y : Q A) → x ≡ y

data Circle : Type 0 where
  base : Circle
  loop : base ≡ base

sq {ℓ} : {A : Type ℓ} (x y : Q A) → x ≡ y
sq x y = λ i. glue x y i

mod _ (A : Type 0) (B : Type 1) (a b : Q A) (c d : Q B) (f g : ℕ → ℕ) where
  its-own : a ≡ b
  its-own = search glue

  at-another-level : c ≡ d
  at-another-level = search glue

  of-the-prelude : (x y : ∥ A ∥₁) → x ≡ y
  of-the-prelude x y = search squash₁

  with-no-argument : base ≡ base
  with-no-argument = search loop

  a-premise : (step : a ≡ b → f zero ≡ g zero) → f zero ≡ g zero
  a-premise step = search glue

mod _ (X : Type 0) where
  data Glued : Type 0 where
    in' : X → Glued
    same : (x y : Glued) → x ≡ y

  in-its-block : (x y : Glued) → x ≡ y
  in-its-block x y = search same

outside-its-block : (x y : Glued ℕ) → x ≡ y
outside-its-block x y = search same

data Halves : Type 0 where
  half : ℕ → Halves
  same-half : (n : ℕ) → half (n + n) ≡ half n

data Seg {ℓ} : Type ℓ where
  one-end : Seg
  other-end : Seg
  seg : one-end ≡ other-end

-- an equation of `simp`, either way round, and at a level that is to be found though it takes no argument
rewrites : (h : Halves → ℕ) (n : ℕ) → h (half (n + n)) ≡ h (half n)
rewrites h n = simp same-half refl

turned-round : (h : Seg {0} → ℕ) → h other-end ≡ h one-end
turned-round h = simp (← seg) refl

at-a-level : (h : Seg {1} → ℕ) → h one-end ≡ h other-end
at-a-level h = simp seg refl

-- to `simp` it is what a declared lemma of its type is
lp : base ≡ base
lp = λ i. loop i

glue-in-simp : (a b : Q ℕ) (h : Q ℕ → ℕ) → h a ≡ h b
glue-in-simp a b h = simp glue refl

sq-in-simp : (a b : Q ℕ) (h : Q ℕ → ℕ) → h a ≡ h b
sq-in-simp a b h = simp sq refl

loop-in-simp : (h : Circle → ℕ) → h base ≡ h base
loop-in-simp h = simp loop refl

lp-in-simp : (h : Circle → ℕ) → h base ≡ h base
lp-in-simp h = simp lp refl
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "its-own",
                "at-another-level",
                "of-the-prelude",
                "with-no-argument",
                "a-premise",
                "in-its-block",
                "outside-its-block",
                "rewrites",
                "turned-round",
                "at-a-level",
            ],
        );
        for (constructor, lemma) in [
            ("glue-in-simp", "sq-in-simp"),
            ("loop-in-simp", "lp-in-simp"),
        ] {
            let ((status, kind, said), (its_status, its_kind, it_said)) =
                (verdict(c, constructor), verdict(c, lemma));
            assert_eq!((status, kind), (its_status, its_kind), "{said}\n{it_said}");
        }
    });
}

/// Where the last argument of `simp` or `rw` is refused, a note shows what the form has left of the goal: the
/// refusal speaks of that goal, and the writer has seen it nowhere. Where the argument is taken there is no such note.
#[test]
fn a_refusal_of_the_last_argument_comes_with_the_goal_that_is_left() {
    let src = r#"data IP : ℕ → Type 0 where
  ip : (n : ℕ) → IP (suc n)

mod _ (P Q : ℕ → Type 0) (e : (n : ℕ) → P n ↔ Q n) (f : ℕ → ℕ) where
  made-unit : (m : ℕ) → Q m → IP (suc m) × P m
  made-unit m q = simp (e, ip) (ip m, q)

  as-it-is-left : (m : ℕ) → Q m → IP (suc m) × P m
  as-it-is-left m q = simp (e, ip) (tt, q)

  by-rw : (m : ℕ) → f (m + zero) ≡ f (suc m)
  by-rw m = rw +-zero refl

  said-once : (m : ℕ) → f (m + zero) + f (m + zero) + f (m + zero) ≡ f (suc m) + f (suc m) + f (suc m)
  said-once m = rw +-zero refl

  a-nest : (m : ℕ) → Q m → IP (suc (m + zero)) × P (m + zero)
  a-nest m q = rw +-zero (simp (e, ip) (ip m, q))

  the-inner-form-is-refused-itself : (m : ℕ) → Q m → IP (suc (m + zero)) × P (m + zero)
  the-inner-form-is-refused-itself m q = rw +-zero (rw +-zero (simp (e, ip) (tt, q)))

  a-short-type : (m : ℕ) → Q zero → Q (m + zero)
  a-short-type m q = rw +-zero q

  one-refusal-in-the-inner-form-and-one-beside-it : (m : ℕ) → Q m → (IP (suc m) × P m) × Q (m + zero)
  one-refusal-in-the-inner-form-and-one-beside-it m q = rw +-zero (simp (e, ip) (ip m, q), ip m)
"#;
    with(src, |c| {
        let notes = |n: &str| {
            let d = c.decls.iter().find(|d| d.name == n).expect("a report");
            (d.notes.iter().map(|(_, m)| m.clone())).collect::<Vec<String>>()
        };
        let (status, kind, said) = verdict(c, "made-unit");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::ConstructorOfWrongType)),
            "{said}"
        );
        let left = "`simp` rewrote the goal; its last argument is checked against what is left: `Unit {0} × Q m`";
        assert!(
            notes("made-unit").iter().any(|m| m == left),
            "{:?}",
            notes("made-unit")
        );
        admitted(c, &["as-it-is-left"]);
        assert!(
            !notes("as-it-is-left")
                .iter()
                .any(|m| m.contains("what is left")),
            "{:?}",
            notes("as-it-is-left")
        );
        assert_eq!(verdict(c, "by-rw").0, Status::Rejected);
        let left = "`rw` rewrote the goal; its last argument is checked against what is left: `f m ≡ f (suc m)`";
        assert!(
            notes("by-rw").iter().any(|m| m == left),
            "{:?}",
            notes("by-rw")
        );
        // No type twice: the error itself shows this one whole, as the one expected, and it is longer than the words for it.
        assert_eq!(verdict(c, "said-once").0, Status::Rejected);
        let what_is_left = "`Path ℕ (f m + f m + f m) (f (suc m) + f (suc m) + f (suc m))`";
        assert!(
            verdict(c, "said-once").2.contains(what_is_left),
            "{}",
            verdict(c, "said-once").2
        );
        let left = "`rw` rewrote the goal; its last argument is checked against what is left: the type that the error shows as expected";
        assert!(
            notes("said-once").iter().any(|m| m == left),
            "{:?}",
            notes("said-once")
        );
        // A refusal in a nest of such forms gets the innermost's note alone.
        assert_eq!(verdict(c, "a-nest").0, Status::Rejected);
        let of_the_kind: Vec<String> = (notes("a-nest").into_iter())
            .filter(|m| m.contains("what is left"))
            .collect();
        assert_eq!(
            of_the_kind,
            [
                "`simp` rewrote the goal; its last argument is checked against what is left: `Unit {0} × Q m`"
            ],
        );
        // Where the inner form is refused itself (the first `rw` has left it nothing to rewrite), it has checked no last argument and noted nothing: the form around it shows the goal in
        // which the inner one found no occurrence.
        let (status, kind, _) = verdict(c, "the-inner-form-is-refused-itself");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::RewriteNoOccurrence))
        );
        let of_the_kind: Vec<String> = (notes("the-inner-form-is-refused-itself").into_iter())
            .filter(|m| m.contains("what is left"))
            .collect();
        assert_eq!(
            of_the_kind,
            [
                "`rw` rewrote the goal; its last argument is checked against what is left: `IP (suc m) × P m`"
            ],
        );
        // A type that is shorter than the words for it is printed.
        assert_eq!(verdict(c, "a-short-type").0, Status::Rejected);
        assert!(
            (notes("a-short-type").iter()).any(|m| m.ends_with("what is left: `Q m`")),
            "{:?}",
            notes("a-short-type")
        );
        // Two refusals in one pair. The first lies in the inner form's last argument, and has that form's note. The second lies in the outer form's alone: so the outer form notes too.
        assert_eq!(
            verdict(c, "one-refusal-in-the-inner-form-and-one-beside-it").0,
            Status::Rejected
        );
        let of_the_kind = (notes("one-refusal-in-the-inner-form-and-one-beside-it").iter())
            .filter(|m| m.contains("what is left"))
            .count();
        assert_eq!(
            of_the_kind,
            2,
            "{:?}",
            notes("one-refusal-in-the-inner-form-and-one-beside-it")
        );
    });
}

/// The proof that a note of `search`'s prints keeps a hypothesis as the variable that one writes. A hypothesis
/// that a `let` or a pattern bound evaluates to its value, and the proof read back shows that value: a term in the kernel's syntax, a
/// variable that a later binder hides, a component of a variable that the text does not name. It is kept under every head, a listed constructor's
/// and a listed term's too. Each printed proof is then written in the call's place, as the note advises, and is
/// admitted.
#[test]
fn the_proof_that_search_prints_keeps_a_hypothesis_as_its_variable() {
    let pre = r#"data T : ℕ → Type 0 where
  tz : T zero
  ts : (n : ℕ) → T n → T (suc n)

data L (A : Type 0) : Type 0 where
  nil : L A

step : (n : ℕ) → T n → T (suc n)
step n t = ts n t

"#;
    // (a signature, the clause up to the call, the call, and the proof as it is to be printed)
    let cases = [
        // a `let` whose value is a `rw … at`
        (
            "by-rw : (a b : ℕ) → a ≡ b → T a → T b",
            "by-rw a b e t = let u : T b = rw e at t in ",
            "search",
            "u",
        ),
        // a `let` whose value names a variable that a later binder hides
        (
            "hidden : (a : ℕ) → T a → ℕ → T a",
            "hidden a p k = let u : T a = p in let p : ℕ = k in ",
            "search",
            "u",
        ),
        // a tuple pattern of a λ
        (
            "of-a-pair : T zero × ℕ → ℕ",
            "of-a-pair = λ (x, y). ",
            "search",
            "y",
        ),
        // such a hypothesis written in the list
        (
            "listed : (a b : ℕ) → a ≡ b → T a → T b",
            "listed a b e t = let u : T b = rw e at t in ",
            "search u",
            "u",
        ),
        // under a rule: the premise's proof is written so too
        (
            "applied : (n : ℕ) (f : T n → T (suc n)) → T n → T (suc n)",
            "applied n f t = let u : T n = t in ",
            "search",
            "f u",
        ),
        // a rule that a `let` bound to a λ
        (
            "by-a-let : (n : ℕ) → T n → T (suc n)",
            "by-a-let n t = let f : T n → T (suc n) = ts n in let u : T n = t in ",
            "search",
            "f u",
        ),
        // a `let` that gives a function another name
        (
            "renamed : (n : ℕ) (g : T n → T (suc n)) → T n → T (suc n)",
            "renamed n g t = let f : T n → T (suc n) = g in ",
            "search",
            "f t",
        ),
        // under a declared lemma
        (
            "by-a-lemma : (n : ℕ) → T n → T (suc n)",
            "by-a-lemma n t = let u : T n = t in ",
            "search step",
            "step n u",
        ),
        // two hypotheses of two types and one value
        (
            "one-value : (g : L ℕ → L (T zero) → T zero) → T zero",
            "one-value g = let u : L ℕ = nil in let w : L (T zero) = nil in ",
            "search",
            "g u w",
        ),
        // under a λ that the search itself makes
        (
            "entered : (n : ℕ) → T n → ℕ → T n",
            "entered n t = let u : T n = t in ",
            "search",
            "λ x. u",
        ),
        // under a listed constructor
        (
            "under-a-constructor : T (suc zero)",
            "under-a-constructor = let u : T zero = tz in ",
            "search ts",
            "ts 0 u",
        ),
        // a proof in which no hypothesis stands is shown as it reads back
        (
            "of-constructors : T (suc zero)",
            "of-constructors = ",
            "search (ts, tz)",
            "ts 0 tz",
        ),
        // under a listed constructor, the three kinds of value that cannot be written: the kernel's syntax,
        (
            "c-by-rw : (a b : ℕ) → a ≡ b → T a → T (suc b)",
            "c-by-rw a b e t = let u : T b = rw e at t in ",
            "search ts",
            "ts b u",
        ),
        // a variable that a later binder hides,
        (
            "c-hidden : (n : ℕ) → T n → ℕ → T (suc n)",
            "c-hidden n p k = let u : T n = p in let p : ℕ = k in ",
            "search ts",
            "ts n u",
        ),
        // a component of a variable that the text does not name
        (
            "c-of-a-pair : (n : ℕ) → T n × ℕ → T (suc n)",
            "c-of-a-pair n = λ (x, y). ",
            "search ts",
            "ts n x",
        ),
        // under a listed constructor and a λ that the search itself makes
        (
            "c-entered : (n : ℕ) → T n → ℕ → ℕ → T (suc n)",
            "c-entered n p k = let u : T n = p in let p : ℕ = k in ",
            "search ts",
            "λ x. ts n u",
        ),
        // under a listed term that is no variable and no definition
        (
            "under-a-term : (r : ((m : ℕ) → T m → T (suc m)) × ℕ) (n : ℕ) → T n → ℕ → T (suc n)",
            "under-a-term r n p k = let u : T n = p in let p : ℕ = k in ",
            "search r.0",
            "r.0 n u",
        ),
    ];
    let text = |call: &dyn Fn(usize) -> String| {
        let mut src = pre.to_string();
        for (k, (signature, clause, ..)) in cases.iter().enumerate() {
            src += &format!("abbrev {signature}\n{clause}{}\n\n", call(k));
        }
        src
    };
    let names: Vec<&str> = (cases.iter())
        .map(|(signature, ..)| signature.split(' ').next().expect("a name"))
        .collect();
    let printed = {
        let names = names.clone();
        with(&text(&|k| cases[k].2.to_string()), move |c| {
            admitted(c, &names);
            (names.iter())
                .map(|n| {
                    let d = c.decls.iter().find(|d| d.name == *n).expect("a report");
                    // (an entry that served, as a rule or as a given, is not said to be idle)
                    assert!(
                        !d.notes.iter().any(|(_, m)| m.contains("made no use of")),
                        "{n}: {:?}",
                        d.notes
                    );
                    let note = (d.notes.iter().map(|(_, m)| m))
                        .find(|m| m.contains("part of what others read"))
                        .unwrap_or_else(|| panic!("{n}: {:?}", d.notes));
                    assert!(
                        note.contains("write that term in place of the call of `search`"),
                        "{n}: {note}"
                    );
                    let from = note.find(": `").expect("the proof begins") + 3;
                    let to = note[from..].find('`').expect("the proof ends");
                    note[from..from + to].to_string()
                })
                .collect::<Vec<String>>()
        })
    };
    let wanted: Vec<&str> = cases.iter().map(|(.., proof)| *proof).collect();
    assert_eq!(printed, wanted);
    with(&text(&|k| format!("({})", printed[k])), move |c| {
        admitted(c, &names)
    });
}

/// A proof that its reader cannot write in the call's place is shown, and the note does not tell them to write it. Here an argument names what the text
/// cannot, and nothing tells it: the rule's result is no data type, a type that mentions it stands before the one that would tell it, or the rule is a hypothesis.
/// Beside them, a proof that can be written is offered as ever. And a proof that is cut short, here a hypothesis whose name is longer than what a note shows.
#[test]
fn a_proof_that_cannot_be_written_is_shown_and_not_offered() {
    let long = "x".repeat(4_100);
    let src = r#"data T : ℕ → Type 0 where
  tz : T zero

  ts : (n : ℕ) → T n → T (suc n)

abbrev again : ℕ → T zero → T zero
again zero t = search
again (suc k) t = search (again k t)

abbrev Same : ℕ → ℕ → Type 0
Same zero n = T zero
Same (suc m) n = Same m n

same : (n : ℕ) → Same zero n
same n = tz

abbrev computes : (n : ℕ) → ℕ → Same zero n
computes n k = let n : ℕ = k in search same

between : (n : ℕ) → (Same n n → T zero) → T n → T (suc n)
between n f t = ts n t

abbrev too-late : {n : ℕ} → (Same n n → T zero) → T n → T (suc n)
too-late f t = search between

abbrev a-hypothesis : {n : ℕ} → ((m : ℕ) → T m → T (suc m)) → T n → T (suc n)
a-hypothesis h t = search
"#;
    let src = format!("{src}\nabbrev cut-short : T zero → T zero\ncut-short {long} = search\n");
    with(&src, |c| {
        admitted(
            c,
            &["again", "computes", "too-late", "a-hypothesis", "cut-short"],
        );
        let notes = |name: &str| -> Vec<&String> {
            let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
            (d.notes.iter().map(|(_, m)| m))
                .filter(|m| m.contains("part of what others read"))
                .collect()
        };
        let [cut] = notes("cut-short")[..] else {
            panic!("{:?}", notes("cut-short"))
        };
        assert!(
            cut.contains("… [100 more characters]`. ")
                && cut.contains("write a term in place of the call of `search` (the one that is shown is cut short). ")
                && !cut.contains("write that term"),
            "{}",
            &cut[cut.len() - 700..]
        );
        for (name, shown) in [
            ("computes", "same n'"),
            ("too-late", "between n f t"),
            ("a-hypothesis", "h n t"),
        ] {
            let [note] = notes(name)[..] else {
                panic!("{name}: {:?}", notes(name))
            };
            assert!(
                note.contains(&format!("part of what others read: `{shown}`."))
                    && note.contains("write a term in place of the call of `search` (antt does not know that the one shown can be written here")
                    && !note.contains("write that term"),
                "{name}: {note}"
            );
        }
        let [first, second] = notes("again")[..] else {
            panic!("{:?}", notes("again"))
        };
        assert!(
            first.contains("part of what others read: `t`.")
                && first.contains("To choose the proof yourself, write that term in place of the call of `search`. "),
            "{first}"
        );
        // (a recursive call that is written in the list)
        assert!(
            second.contains("part of what others read: `again k t`.")
                && second.contains("write that term in place of the call of `search`. "),
            "{second}"
        );
    });
}

/// An argument that cannot be written where the call stands is shown as `_`, if the rule's declared type tells it: by a later argument, or by the goal.
/// Each proof is offered, and is admitted in the call's place.
#[test]
fn an_argument_that_cannot_be_written_and_is_told_is_a_blank() {
    let pre = r#"data T : ℕ → Type 0 where
  tz : T zero
  ts : (n : ℕ) → T n → T (suc n)

step : (n : ℕ) → T n → T (suc n)
step n t = ts n t

abbrev two : ℕ
two = suc (suc zero)

data Sum (A B : Type 0) : Type 0 where
  inl : A → Sum A B
  inr : B → Sum A B

data W : Sum ℕ (T zero) → Type 0 where
  wk : (s : Sum ℕ (T zero)) → W s

data E : Type 0 where
  mk : (n : ℕ) → T n → E

keep : (A : Type 0) → A → Sum A A
keep A a = inl a

implicitly : {n : ℕ} → T n → T (suc n)
implicitly {n} t = ts n t

"#;
    // (a signature, the clause before the call and after it, the call, and the proof as it is shown)
    for (signature, before, after, call, shown) in [
        (
            "(q : ℕ × ℕ) → T q.0 → T (suc q.0)",
            "= λ (x, y) t. ",
            "",
            "search ts",
            "ts _ t",
        ),
        (
            "T two → ℕ → T (suc two)",
            "t two = ",
            "",
            "search ts",
            "ts _ t",
        ),
        // (told by the goal alone. `a` and `b` have one value at two types, and the proof names neither.)
        (
            "(p : ℕ) → ℕ → W (inl p)",
            "p k = let a : Sum ℕ (T zero) = inl p in let b : Sum ℕ ℕ = inl p in let p : ℕ = k in ",
            "",
            "search wk",
            "wk _",
        ),
        (
            "(n : ℕ) → T n → E",
            "n t = elim n [ zero ↦ ",
            " | suc m ↦ mk zero tz ]",
            "search mk",
            "mk _ t",
        ),
        (
            "{A : Type 0} → A → Sum A A",
            "a = ",
            "",
            "search keep",
            "keep _ a",
        ),
        (
            "{n : ℕ} → T n → T (suc (suc n))",
            "t = ",
            "",
            "search step",
            "step _ (step _ t)",
        ),
        (
            "{n : ℕ} → T n → T (suc (suc n))",
            "t = ",
            "",
            "search ts",
            "ts _ (ts _ t)",
        ),
        (
            "{n : ℕ} → ℕ → W (inl n)",
            "= ",
            "",
            "search wk",
            "λ x. wk _",
        ),
    ] {
        let text = |body: &str| format!("{pre}abbrev it : {signature}\nit {before}{body}{after}\n");
        with(&text(call), move |c| {
            admitted(c, &["it"]);
            let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
            let said = |words: &str| d.notes.iter().any(|(_, note)| note.contains(words));
            assert!(
                said(&format!("part of what others read: `{shown}`."))
                    && said(
                        "write that term in place of the call of `search` (`_` is an argument that cannot be written here, and that antt finds by itself). "
                    ),
                "{:?}",
                d.notes
            );
        });
        with(&text(&format!("({shown})")), |c| admitted(c, &["it"]));
    }
    // (a blank that the print leaves out is not explained)
    let left_out =
        "abbrev it : (q : ℕ × ℕ) → T q.0 → T (suc q.0)\nit = λ (x, y) t. search implicitly\n";
    with(&format!("{pre}{left_out}"), |c| {
        let d = (c.decls.iter().find(|d| d.name == "it")).expect("a report");
        let said = |words: &str| d.notes.iter().any(|(_, note)| note.contains(words));
        assert!(
            said("others read: `implicitly t`.")
                && said("write that term in place of the call of `search`. "),
            "{:?}",
            d.notes
        );
    });
}

/// A term that is written in the list, and that stands in the proof, is shown as it is written there, if what it reads back to cannot be written:
/// a recursive call is the clause compiler's induction hypothesis, and a `rw … at` is a coercion in the kernel's syntax. What
/// can be written is shown as it reads back, which says more: of a `search` inside an entry it shows the proof. A text under a binder of the proof's
/// own is shown and not offered: a tactic in it may find something else there. Each proof that is offered is then written in the call's
/// place, and is admitted.
#[test]
fn a_listed_term_in_the_proof_is_shown_as_it_is_written() {
    let pre = r#"data T : ℕ → Type 0 where
  tz : T zero
  ts : (n : ℕ) → T n → T (suc n)

data S : Type 0 where
  n0 : S
  s0 : S
  m0 : ℕ → n0 ≡ s0

data R : ℕ → ℕ → Type 0 where
  r0 : (a : ℕ) → R a a

same : (a b : ℕ) → R a b → R a b
same a b r = r

sample : (n : ℕ) → T n
sample zero = tz
sample (suc n) = ts n (sample n)

"#;
    // (a name, its declaration with `CALL` for the call, the call, the proof as it is to be shown, and whether it is offered)
    let cases = [
        // a recursive call: the whole proof,
        (
            "whole",
            "abbrev whole : ℕ → T zero → T zero\nwhole zero t = t\nwhole (suc k) t = CALL\n",
            "search (whole k t)",
            "whole k t",
            true,
        ),
        // and a premise's
        (
            "under-a-rule",
            "abbrev under-a-rule : (n : ℕ) → T n\nunder-a-rule zero = tz\nunder-a-rule (suc k) = CALL\n",
            "search (ts, under-a-rule k)",
            "ts k (under-a-rule k)",
            true,
        ),
        (
            "by-rw",
            "abbrev by-rw : (a b : ℕ) → a ≡ b → T a → T (suc b)\nby-rw a b e t = CALL\n",
            "search (ts, rw e at t)",
            "ts b (rw e at t)",
            true,
        ),
        // a premise that settles an unknown of its rule
        (
            "settles-an-unknown",
            "abbrev settles-an-unknown : (tr : (a b c : ℕ) → R a b → R b c → R a c) (a b c : ℕ) → R a b → R b c → ℕ → R a c\nsettles-an-unknown tr a b c p q k = let u : R a b = p in let p : ℕ = k in CALL\n",
            "search (same a b u)",
            "tr a b c (same a b u) q",
            true,
        ),
        // What can be written is shown as it reads back: a projection; a `let`'s variable applied, which is its value applied;
        (
            "a-projection",
            "abbrev a-projection : (n : ℕ) (r : T n × ℕ) → T (suc n)\na-projection n r = CALL\n",
            "search (ts, r.0)",
            "ts n r.0",
            true,
        ),
        (
            "as-it-reads-back",
            "abbrev as-it-reads-back : (n : ℕ) (f : ℕ → T n) (k : ℕ) → T (suc n)\nas-it-reads-back n f k = let g : ℕ → T n = f in CALL\n",
            "search (ts, g k)",
            "ts n (f k)",
            true,
        ),
        // an entry in which a `search` stands, which is the proof that that one found: as a premise's proof,
        (
            "a-search-inside",
            "abbrev a-search-inside : (n : ℕ) → T n → T (suc n)\na-search-inside n t = CALL\n",
            "search (ts, let h : T n = search in h)",
            "ts n t",
            true,
        ),
        // as the whole proof,
        (
            "a-search-is-all",
            "abbrev a-search-is-all : (n : ℕ) → T n → T n\na-search-is-all n t = CALL\n",
            "search (let h : T n = search in h)",
            "t",
            true,
        ),
        // and as the whole body of a goal that was entered
        (
            "a-search-is-the-body",
            "abbrev a-search-is-the-body : (n : ℕ) → T n → ℕ → T n\na-search-is-the-body n t = CALL\n",
            "search (let h : T n = search in h)",
            "λ x. t",
            true,
        ),
        // under a λ that the search makes, what reads back stands at its depth
        (
            "entered",
            "abbrev entered : (n : ℕ) (f : ℕ → T n) (x : ℕ) → (f : ℕ) → T (suc n)\nentered n f x = CALL\n",
            "search (ts, f x)",
            "λ f'. ts n (f x)",
            true,
        ),
        // A text there is not offered. The λ's name keeps off its words,
        (
            "a-text-entered",
            "abbrev a-text-entered : (n : ℕ) → (a-text-entered : ℕ) → T n\na-text-entered zero = λ _. tz\na-text-entered (suc k) = CALL\n",
            "search (ts, a-text-entered k zero)",
            "λ a-text-entered'. ts k (a-text-entered k zero)",
            false,
        ),
        // an escaped one too
        (
            "escaped",
            "abbrev escaped : (n : ℕ) → (escaped : ℕ) → T n\nescaped zero = λ _. tz\nescaped (suc k) = CALL\n",
            "search (ts, «escaped» k zero)",
            "λ escaped'. ts k («escaped» k zero)",
            false,
        ),
        // Written under `λ t`, the inner `search` would take `t`, and the search took `g`
        (
            "a-tactic-entered",
            "abbrev a-tactic-entered : (n : ℕ) → (t : T n) → T (suc n)\na-tactic-entered zero = λ _. ts zero tz\na-tactic-entered (suc k) = let g : T (suc k) = a-tactic-entered k (sample k) in CALL\n",
            "search (ts, let h : T (suc k) = search in h)",
            "λ t. ts (suc k) g",
            true,
        ),
        // A listed path constructor's head is a λ over its field and then over its dimension, so it carries the field's proof under a binder.
        // What reads back is moved as it goes,
        (
            "carried-under-a-binder",
            "abbrev carried-under-a-binder : (f : ℕ → ℕ) (k : ℕ) → n0 ≡ s0\ncarried-under-a-binder f k = CALL\n",
            "search (m0, f k)",
            "λ i. m0 (f k) i",
            true,
        ),
        // and a text stays as it is
        (
            "a-text-carried",
            "abbrev a-text-carried : (f : ℕ → ℕ) (a : ℕ) → ℕ → n0 ≡ s0\na-text-carried f a k = let u : ℕ = a in let a : ℕ = k in CALL\n",
            "search (m0, f u)",
            "λ i. m0 (f u) i",
            false,
        ),
        // an entry that a message would cut short is shown whole
        (
            "long",
            "abbrev long : (a-long-name-for-an-argument another-long-name-for-one : ℕ) → ℕ → T zero → T zero\nlong a-long-name-for-an-argument another-long-name-for-one zero t = t\nlong a-long-name-for-an-argument another-long-name-for-one (suc k) t = CALL\n",
            "search (long a-long-name-for-an-argument another-long-name-for-one k t)",
            "long a-long-name-for-an-argument another-long-name-for-one k t",
            true,
        ),
    ];
    let text = |call: &dyn Fn(usize) -> String| {
        let mut src = pre.to_string();
        for (k, (_, declaration, ..)) in cases.iter().enumerate() {
            src += &declaration.replace("CALL", &call(k));
            src.push('\n');
        }
        src
    };
    let names: Vec<&str> = cases.iter().map(|(name, ..)| *name).collect();
    let shown = {
        let names = names.clone();
        with(&text(&|k| cases[k].2.to_string()), move |c| {
            admitted(c, &names);
            (names.iter())
                .map(|n| {
                    let d = c.decls.iter().find(|d| d.name == *n).expect("a report");
                    // (a `search` inside an entry has a note of its own, before that of the call)
                    let note = (d.notes.iter().map(|(_, m)| m))
                        .rfind(|m| m.contains("part of what others read"))
                        .unwrap_or_else(|| panic!("{n}: {:?}", d.notes));
                    let offered = note.contains("write that term in place of the call of `search`");
                    let from = note.find(": `").expect("the proof begins") + 3;
                    let to = note[from..].find('`').expect("the proof ends");
                    (note[from..from + to].to_string(), offered)
                })
                .collect::<Vec<(String, bool)>>()
        })
    };
    let wanted: Vec<(String, bool)> = (cases.iter())
        .map(|(.., proof, offered)| (proof.to_string(), *offered))
        .collect();
    assert_eq!(shown, wanted);
    let written = |k: usize| match shown[k].1 {
        true => format!("({})", shown[k].0),
        false => cases[k].2.to_string(),
    };
    with(&text(&written), move |c| admitted(c, &names));
}

/// A variable that is spelled like the file's library is printed as it is written, so a proof that holds it is offered
/// like any other. (A proof that holds a variable printed by another name is not offered. No text is known
/// in which a variable that can be written is printed by another name.)
#[test]
fn a_proof_with_a_variable_that_is_spelled_like_the_library_is_offered() {
    let src = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data T : ℕ → Type 0 where
  tz : T zero
  ts : (n : ℕ) → T n → T (suc n)

abbrev primed : (lib : ℕ) → T lib → T (suc lib)
primed lib t = search ts

abbrev as-written : (n : ℕ) → T n → T (suc n)
as-written n t = search ts
"#;
    let [primed, as_written] = antt_terms::with_large_stack(move |stack| {
        use crate::session::{CheckOptions, MemoryModules, check_with};
        let mut none = MemoryModules(Default::default());
        let c = check_with(src, "lib.App", &mut none, CheckOptions::on(stack));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        ["primed", "as-written"].map(|name| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            assert_eq!(d.status, Status::Admitted, "{name}: {:?}", d.errors);
            let note =
                (d.notes.iter().map(|(_, m)| m)).find(|m| m.contains("part of what others read"));
            note.unwrap_or_else(|| panic!("{name}: {:?}", d.notes))
                .clone()
        })
    });
    assert!(
        primed.contains("part of what others read: `ts lib t`.")
            && primed.contains("write that term in place of the call of `search`"),
        "{primed}"
    );
    assert!(
        as_written.contains("part of what others read: `ts n t`.")
            && as_written.contains("write that term in place of the call of `search`"),
        "{as_written}"
    );
}

/// A field that is private to another module cannot be written, wherever it stands in the proof.
#[test]
fn a_proof_with_a_private_field_is_not_offered() {
    let other = "pub record R (A : Type 0) : Type 0 where\n  shut : A\n  pub seen : A\n\n\
                 abbrev pub At : (A : Type 0) → (A → Type 0) → R A → Type 0\nAt A P r = P r.shut\n\n\
                 abbrev pub On : (A : Type 0) → (R A → Type 0) → A → Type 0\nOn A S a = S (record { shut = a; seen = a })\n";
    let src = "from lib.Other use R, At, On\n
mod _ (A : Type 0) (P : A → Type 0) (S : R A → Type 0) (p : (a : A) → P a) (s : (r : R A) → S r) (f : A → R A) (a : A) where
  abbrev projected : At A P (f a)
  projected = search

  abbrev built : On A S a
  built = search

  abbrev public : P (f a).seen
  public = search
";
    let offered = antt_terms::with_large_stack(move |stack| {
        use crate::session::{CheckOptions, MemoryModules, check_with};
        let files = [("lib.Other".to_string(), other.to_string())];
        let mut files = MemoryModules(files.into_iter().collect());
        let c = check_with(src, "lib.App", &mut files, CheckOptions::on(stack));
        ["projected", "built", "public"].map(|name| {
            let d = c.decls.iter().find(|d| d.name == name).expect("a report");
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            d.notes.iter().any(|it| it.1.contains("write that term"))
        })
    });
    assert_eq!(offered, [false, false, true]);
}

/// A lemma that a set brings from another module is shown by its whole path, which can be written.
#[test]
fn a_proof_that_names_a_lemma_by_its_whole_path_is_offered() {
    let rules = "pub data T (A : Type 0) : Type 0 where\n  t : T A\n\npub any : (A : Type 0) → T A\nany A = t\n\npub ruleset all = (any)\n";
    let note = move |proof: &'static str| {
        antt_terms::with_large_stack(move |stack| {
            use crate::session::{CheckOptions, MemoryModules, check_with};
            let src = format!(
                "from lib.Rules use T, all\n\nabbrev it : (A : Type 0) → T (A × A)\nit A = {proof}\n"
            );
            let files = [("lib.Rules".to_string(), rules.to_string())];
            let mut files = MemoryModules(files.into_iter().collect());
            let c = check_with(&src, "lib.App", &mut files, CheckOptions::on(stack));
            let d = c.decls.iter().find(|d| d.name == "it").expect("a report");
            assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
            d.notes.iter().map(|it| it.1.clone()).collect::<String>()
        })
    };
    let said = note("search all");
    assert!(
        said.contains("read: `lib.Rules.any (A × A)`.") && said.contains("write that term"),
        "{said}"
    );
    note("lib.Rules.any (A × A)");
}

/// So is a proof that holds a path type, a path applied to a dimension, or an `elim`.
#[test]
fn a_proof_with_paths_or_an_elim_is_offered() {
    let head = "data Empty : Type 0 where\n\ndata Box (A : Type 0) : Type 0 where\n  box : A → Box A\n\naxiom T : Type 0 → Type 0\naxiom t : (A : Type 0) → T A\n";
    let text = |proofs: [&str; 3]| {
        let [a, b, c] = proofs;
        format!(
            "{head}\nabbrev a : (A : Type 0) (x : A) → T (Path A x x)\na A x = {a}\n
abbrev b : (A : Type 0) (x y : A) → Path A x y → Path (Box A) (box x) (box y)\nb A x y p = {b}\n
abbrev c : (A : Type 0) → Empty → A\nc A e = {c}\n"
        )
    };
    let shown = ["t (Path A x x)", "λ i. box (p i)", "elim e as (λ x. A) [ ]"];
    with(&text(["search t", "search", "search"]), move |c| {
        for (name, shown) in ["a", "b", "c"].into_iter().zip(shown) {
            let d = (c.decls.iter().find(|d| d.name == name)).expect("a report");
            let offered = |note: &String| {
                note.contains(&format!("read: `{shown}`.")) && note.contains("write that term")
            };
            assert!(d.notes.iter().any(|it| offered(&it.1)), "{:?}", d.notes);
        }
    });
    with(&text(shown), |c| admitted(c, &["a", "b", "c"]));
}

/// A function that a `let` bound to a λ, written in the list, serves as the hypothesis that it is, which comes before the list's facts.
/// The entry has been of use all the same.
#[test]
fn a_listed_function_that_a_let_bound_is_not_said_to_be_idle() {
    let src = r#"data T : ℕ → Type 0 where
  tz : T zero
  ts : (n : ℕ) → T n → T (suc n)

listed : (n : ℕ) → T n → T (suc n)
listed n t = let f : T n → T (suc n) = λ x. ts n x in search f
"#;
    with(src, |c| {
        admitted(c, &["listed"]);
        let d = c
            .decls
            .iter()
            .find(|d| d.name == "listed")
            .expect("a report");
        assert!(d.notes.is_empty(), "{:?}", d.notes);
    });
}

/// A goal lists its context in the order in which the compiled term binds it, and `search` goes by the text's: of two
/// hypotheses that fit alike it takes the one that is bound last in the text. Its note says so. (Here the two orders are one.)
#[test]
fn search_goes_by_the_texts_order_and_says_so() {
    let src = r#"data T : ℕ → Type 0 where
  tz : T zero

data One (A : Type 0) : Type 0 where
  one : A → One A

lists : (a b : ℕ) → T a → One (T a) → T a
lists a b q (one p) = ?

abbrev takes : (a b : ℕ) → T a → One (T a) → T a
takes a b q (one p) = search
"#;
    with(src, |c| {
        let d = |n: &str| c.decls.iter().find(|d| d.name == n).expect("a report");
        let listed: Vec<&str> = (d("lists").goals[0].context.iter())
            .map(|e| e.name.as_str())
            .collect();
        assert_eq!(listed, ["a", "b", "q", "p"]);
        admitted(c, &["takes"]);
        let notes = &d("takes").notes;
        assert!(
            notes.iter().any(|(_, m)| m.contains("part of what others read: `p`.")
                && m.ends_with(
                    "`search` tries a listed term, then `refl`, then, of hypotheses that fit alike, the one that is bound last in the text, which need not be the last that a goal lists. Where all that finds nothing, it tries the fields of a hypothesis that is a record"
                )),
            "{notes:?}"
        );
    });
}

/// A path constructor of one dimension that is short of its fields or of its dimension states its own type, as a function of its
/// signature does. So it can stand where a type is synthesized: in a `let` with no type, and applied in a list
/// of `rw`, `simp` or `search`. Checked against a type that is not yet determined, one of a plain data type says its own type, as every
/// plain constructor does; any other goes by that type once it is determined. One of two dimensions states none.
#[test]
fn a_path_constructor_short_of_its_dimension_states_its_type() {
    let src = r#"data H : Type 0 where
  a0 : ℕ → H
  b0 : ℕ → H
  ab : (n : ℕ) → a0 n ≡ b0 n

data Q {ℓ} (A : Type ℓ) : Type ℓ where
  pt : A → Q A
  glue : (x y : Q A) → x ≡ y

data Circle : Type 0 where
  base : Circle
  loop : base ≡ base

data Sheet : Type 0 where
  corner : Sheet
  fold : (i j : 𝕀) → Sheet [ i = 0 ↦ corner | i = 1 ↦ corner | j = 0 ↦ corner | j = 1 ↦ corner ]

in-a-let : (n : ℕ) → a0 n ≡ b0 n
in-a-let n = let p = ab n in p

bare : (n : ℕ) → a0 n ≡ b0 n
bare n = let f = ab in f n

with-no-field : base ≡ base
with-no-field = let l = loop in l

then-at-a-dimension : (n : ℕ) → 𝕀 → H
then-at-a-dimension n i = let p = ab n in p i

with-a-parameter : (a b : Q ℕ) → a ≡ b
with-a-parameter a b = let p = glue a b in p

short-of-a-field : (a b : Q ℕ) → a ≡ b
short-of-a-field a b = let g = glue a in g b

in-rw : (n : ℕ) (h : H → ℕ) → h (a0 n) ≡ h (b0 n)
in-rw n h = rw (ab n) refl

bare-in-rw : (n : ℕ) (h : H → ℕ) → h (a0 n) ≡ h (b0 n)
bare-in-rw n h = rw ab refl

with-a-parameter-in-rw : (a b : Q ℕ) (h : Q ℕ → ℕ) → h a ≡ h b
with-a-parameter-in-rw a b h = rw (glue a b) refl

in-simp : (n : ℕ) (h : H → ℕ) → h (a0 n) ≡ h (b0 n)
in-simp n h = simp (ab n) refl

in-search : (n : ℕ) (P : H → Type 0) (f : a0 n ≡ b0 n → P (a0 n)) → P (a0 n)
in-search n P f = search (ab n)

same : {A : Type 0} → A → A
same x = x

against-a-type-not-yet-determined : (n : ℕ) → a0 n ≡ b0 n
against-a-type-not-yet-determined n = same (ab n)

the-same-with-no-field : base ≡ base
the-same-with-no-field = same loop

with-a-parameter-it-waits-for-that-type : (a b : Q ℕ) → a ≡ b
with-a-parameter-it-waits-for-that-type a b = same (glue a b)

and-is-refused-if-nothing-determines-it : (a b : Q ℕ) → a ≡ b
and-is-refused-if-nothing-determines-it a b = let p = same (glue a b) in glue a b

at-a-variable-of-the-context : (A : Type 0) (a b : Q A) → a ≡ b
at-a-variable-of-the-context A a b = let p = glue a b in p

bare-with-a-parameter-in-rw : (a b : Q ℕ) (h : Q ℕ → ℕ) → h a ≡ h b
bare-with-a-parameter-in-rw a b h = rw glue refl

glue' : {A : Type 0} (x y : Q A) → x ≡ y
glue' x y = glue x y

a-function-of-that-signature-in-rw : (a b : Q ℕ) (h : Q ℕ → ℕ) → h a ≡ h b
a-function-of-that-signature-in-rw a b h = rw glue' refl

data Vq (A : Type 0) : ℕ → Type 0 where
  vnil : Vq A zero
  vcons : {n : ℕ} → A → Vq A n → Vq A (suc n)
  vswap : {n : ℕ} (a b : A) (v : Vq A n) → (i : 𝕀) → Vq A (suc (suc n)) [ i = 0 ↦ vcons {n = suc n} a (vcons {n = n} b v) | i = 1 ↦ vcons {n = suc n} b (vcons {n = n} a v) ]

of-an-indexed-family-with-an-implicit-field : (n : ℕ) (a b : ℕ) (v : Vq ℕ n) → vcons a (vcons b v) ≡ vcons b (vcons a v)
of-an-indexed-family-with-an-implicit-field n a b v = let p = vswap a b v in p

the-implicit-field-written : (n : ℕ) (a b : ℕ) (v : Vq ℕ n) → vcons a (vcons b v) ≡ vcons b (vcons a v)
the-implicit-field-written n a b v = let p = vswap {n = n} a b in p v

mod _ (B : Type 0) where
  data Glued : Type 0 where
    at : B → Glued
    glued : (x y : B) → at x ≡ at y

  inside-its-block : (x y : B) → at x ≡ at y
  inside-its-block x y = let p = glued x y in p

outside-its-block : (x y : ℕ) → ◌≡◌ {A = Glued ℕ} (at x) (at y)
outside-its-block x y = let p = glued x y in p

of-two-dimensions : 𝕀 → 𝕀 → Sheet
of-two-dimensions i j = let s = fold in s i j

two-dimensions-against-a-type-not-yet-determined : 𝕀 → 𝕀 → Sheet
two-dimensions-against-a-type-not-yet-determined i j = same fold i j

data Sq : Type 0 where
  sa : Sq
  sb : Sq
  sp : sa ≡ sb
  sq : sa ≡ sb
  ss : (i j : 𝕀) → Sq [ i = 0 ↦ sp j | i = 1 ↦ sq j | j = 0 ↦ sa | j = 1 ↦ sb ]

two-dimensions-listed : sp ≡ sq
two-dimensions-listed = search ss

two-dimensions-in-rw : (P : sa ≡ sb → Type 0) → P sq → P sp
two-dimensions-in-rw P t = rw ss t

between-two-sides : sp ≡ sq
between-two-sides = λ i j. ss i j

as-the-refusal-advises : sp ≡ sq
as-the-refusal-advises = search between-two-sides

as-it-advises-in-rw : (P : sa ≡ sb → Type 0) → P sq → P sp
as-it-advises-in-rw P t = rw between-two-sides t

as-it-advises-in-simp : (P : sa ≡ sb → Type 0) → P sq → P sp
as-it-advises-in-simp P t = simp between-two-sides t
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "in-a-let",
                "bare",
                "with-no-field",
                "then-at-a-dimension",
                "with-a-parameter",
                "short-of-a-field",
                "in-rw",
                "bare-in-rw",
                "with-a-parameter-in-rw",
                "in-simp",
                "in-search",
                "against-a-type-not-yet-determined",
                "the-same-with-no-field",
                "with-a-parameter-it-waits-for-that-type",
                "at-a-variable-of-the-context",
                "of-an-indexed-family-with-an-implicit-field",
                "the-implicit-field-written",
                "inside-its-block",
                "outside-its-block",
                "as-the-refusal-advises",
                "as-it-advises-in-rw",
                "as-it-advises-in-simp",
            ],
        );
        // (`rw` wants the path's type determined before it searches: bare, the parameter is not, as a function's implicit argument is not)
        let (status, kind, said) = verdict(c, "bare-with-a-parameter-in-rw");
        let function = verdict(c, "a-function-of-that-signature-in-rw");
        assert_eq!(
            (status, kind),
            (function.0, function.1),
            "{said} | {}",
            function.2
        );
        assert_eq!(status, Status::Rejected, "{said}");
        for name in [
            "and-is-refused-if-nothing-determines-it",
            "of-two-dimensions",
            "two-dimensions-listed",
            "two-dimensions-in-rw",
        ] {
            let (status, kind, said) = verdict(c, name);
            assert_eq!(
                (status, kind),
                (Status::Rejected, Some(EK::CannotInfer)),
                "{name}: {said}"
            );
        }
        // (the constructor waits for its type, which the application asks for first)
        let (status, kind, said) = verdict(c, "two-dimensions-against-a-type-not-yet-determined");
        assert_eq!(
            (status, kind),
            (Status::Rejected, Some(EK::ExpectedFunctionType)),
            "{said}"
        );
        // a square is not called a line, and the refusal says what to list
        let (_, _, said) = verdict(c, "two-dimensions-listed");
        assert!(
            said.contains("`ss` short of its fields or dimensions is a cube of 2 dimensions"),
            "{said}"
        );
        let listed =
            (c.decls.iter().find(|d| d.name == "two-dimensions-listed")).expect("its report");
        let whole = listed.errors[0].words();
        assert!(whole.contains("and list the lemma"), "{whole}");
    });
}

/// A type in which a round has found nothing to rewrite is not walked again where the same value is met again in the same context:
/// a tower of types costs its height and not its leaves, whether its height is written out or by names. Under
/// another binder the same text is another place.
#[test]
fn a_type_that_holds_nothing_is_walked_once() {
    let src = r#"data Pt : ℕ → Type 0 where
  pt : (n : ℕ) → Pt n

data Qt : ℕ → Type 0 where
  qt : (n : ℕ) → Qt n

data Rt : Type 0 where
  rt : Rt

pq : (n : ℕ) → Pt n ↔ Qt n
pq n = (λ _. qt n, λ _. pt n)

abbrev Tower : ℕ → Type 0
Tower zero = Rt
Tower (suc n) = Tower n × Tower n

abbrev eight : ℕ
eight = suc (suc (suc (suc (suc (suc (suc (suc zero)))))))

abbrev high : ℕ
high = eight + (eight + eight)

beside-a-tower : Tower high × Pt zero → Tower high × Qt zero
beside-a-tower x = simp pq at x

abbrev flat : ℕ
flat = suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc (suc zero)))))))))))))))))))))))

beside-a-flat-tower : Tower flat × Pt zero → Tower flat × Qt zero
beside-a-flat-tower x = simp pq at x

-- One text in two contexts. The fields are walked last first. In the second field nothing proves `Pos n`, so `Box n` holds nothing there;
-- in the first the same text, under binders of its own, is rewritten.
data Pos : ℕ → Type 0 where
  pos : (n : ℕ) → Pos (suc n)

pq-if : (n : ℕ) → Pos n → Pt n ↔ Qt n
pq-if n _ = (λ _. qt n, λ _. pt n)

abbrev Box : ℕ → Type 0
Box n = Pt n

two-contexts : (((n : ℕ) → Pos n → Box n) × ((n : ℕ) → Rt → Box n)) → (((n : ℕ) → Pos n → Qt n) × ((n : ℕ) → Rt → Pt n))
two-contexts x = simp pq-if at x

-- ONE value, `A`, under two binders: under `Rt` nothing proves `Pos n`, so `Pt n` holds nothing there; under `H` the binder proves it.
abbrev Both : Type 0 → Type 0 → Type 0
Both H A = (H → A) × (Rt → A)

one-value-two-binders : (n : ℕ) → Both (Pos n) (Pt n) → (Pos n → Qt n) × (Rt → Pt n)
one-value-two-binders n x = simp pq-if at x
"#;
    with(src, |c| {
        admitted(
            c,
            &[
                "beside-a-tower",
                "beside-a-flat-tower",
                "two-contexts",
                "one-value-two-binders",
            ],
        );
        for n in ["beside-a-tower", "beside-a-flat-tower"] {
            let d = (c.decls.iter().find(|d| d.name == n)).expect("a report");
            assert!(
                d.steps.elaboration < 5_000,
                "{n}: {} steps",
                d.steps.elaboration
            );
        }
    });
}

/// The rule "no type twice" holds only where the error shows the type whole. `antt check` takes the middle out of a long quoted span (`report::is_quoted_whole`), so a goal that
/// long is still printed in the note: else it would stand whole nowhere. Of one that the note would cut too, it shows the beginning.
#[test]
fn a_goal_that_the_error_does_not_show_whole_is_printed_in_the_note() {
    let deep = (0..40).fold("x".to_string(), |inner, _| {
        format!("(a-name-of-some-thirty-letters-or-so {inner})")
    });
    let src = format!(
        "axiom a-name-of-some-thirty-letters-or-so : ℕ → ℕ
axiom T : ℕ → Type 0
axiom U : Type 0

long : (x : ℕ) → U → T ({deep} + zero)
long x u = rw +-zero u

longer : (x : ℕ) → U → T (({deep} + {deep}) + ({deep} + zero))
longer x u = rw +-zero u
"
    );
    with(&src, move |c| {
        assert_eq!(verdict(c, "long").0, Status::Rejected);
        let d = c.decls.iter().find(|d| d.name == "long").expect("a report");
        let whole = format!("what is left: `T {deep}`");
        assert!(!crate::report::is_quoted_whole(&format!("T {deep}")));
        assert!(
            d.notes.iter().any(|(_, m)| m.ends_with(&whole)),
            "{:?}",
            d.notes
        );
        let d = (c.decls.iter().find(|d| d.name == "longer")).expect("a report");
        let cut = |m: &String| m.len() < 500 && m.ends_with("shows it as a goal, computed)");
        assert!(d.notes.iter().any(|(_, m)| cut(m)), "{:?}", d.notes);
    });
}

/// A check that is put off drops its try, and the try's notes with it; the refusal that is kept of the try is told at the end. It then counts as having no note, and
/// the form around it gives one. Here `z`'s type is open when `z.0` is first read. (Guards against no note at all when the mark is left on the refusal.)
#[test]
fn a_refusal_that_is_kept_of_a_dropped_try_gets_its_note_from_the_form_around() {
    let src = "axiom T : ℕ → Type 0
axiom f1 : ℕ → ℕ
axiom f2 : ℕ → ℕ
axiom e1 : (n : ℕ) → f1 n ≡ n
axiom e2 : (n : ℕ) → f2 n ≡ n
axiom ap8 : {A : Type 0} → (A → T (f1 zero)) → T zero

dropped : T (f2 zero)
dropped = rw e2 (ap8 (λ z. rw e1 z.0))
";
    with(src, |c| {
        assert_eq!(verdict(c, "dropped").0, Status::Rejected);
        let d = (c.decls.iter().find(|d| d.name == "dropped")).expect("a report");
        let of_the_kind: Vec<&String> = (d.notes.iter().map(|(_, m)| m))
            .filter(|m| m.contains("what is left"))
            .collect();
        assert_eq!(of_the_kind.len(), 1, "{:?}", d.notes);
    });
}

/// An equation whose side differs from a part of the goal under a binder is not said to fit. One that fits there is.
#[test]
fn an_equation_that_differs_under_a_binder_is_not_said_to_fit() {
    let src = "axiom P : ℕ → Type 0\naxiom H : ℕ → ℕ → Type 0\naxiom Never : ℕ → ℕ → Type 0\n\
        axiom fold : (a : ℕ) → P a ↔ H zero a\naxiom not : (e a : ℕ) → (H e a → ⊥) ↔ Never e a\n\n\
        axiom pair : (e a : ℕ) → P e → (H e a → H e (suc a)) ↔ Never e a\n\n\
        u : P zero → P (suc zero)\nu = simp (fold, pair) tt\n\n\
        t : P zero → P (suc zero)\nt = simp (fold, not) tt\n";
    with(src, |c| {
        let t = c.decls.last().expect("t");
        let said = format!("{:?}", t.notes);
        assert!(said.contains("never applied `not`"), "{said}");
        assert!(!said.contains("fits a part"), "{said}");
        let u = c.decls.iter().find(|d| d.name == "u").expect("u");
        let said = format!("{:?}", u.notes);
        assert!(said.contains("`pair` fits a part"), "{said}");
    });
}

/// A term that is put back under a dimension, and also under a call that takes a variable apart, is refused as a loop.
#[test]
fn a_term_that_is_put_back_under_two_kinds_of_binder_is_seen() {
    let src = "data C : Type 0 where
  base : C
  loop : base ≡ base

abbrev f : ℕ → ℕ → ℕ
f zero l = l + zero
f (suc n) l = l + zero

t : (T : Type 0 → Type 0 → Type 0) (S : ℕ) (g : ℕ → ℕ) (e : S ≡ g S) (P : ℕ → Type 0) (u : C → ℕ → Type 0) → T ((y : ℕ) → P (f y S)) ((i : 𝕀) → u (loop i) S [ ])
t T S g e P u = simp e ?
";
    with(src, |c| {
        let said = said_of(c, "t");
        assert!(said.contains("3 rounds in a row"), "{said}");
    });
}

/// A given at another level than the place's does not settle a congruence there.
#[test]
fn a_congruence_takes_the_given_of_the_level_of_the_place() {
    let src = "record R {ℓ} : Type ℓ where
  pub it : Unit {ℓ}

axiom F {ℓ} : Type ℓ → Type ℓ
axiom cg {ℓ} : (r : R {ℓ}) (X Y : Type ℓ) → (X ↔ Y) → (F {ℓ} X ↔ F {ℓ} Y)

t : (P Q : Type 1) (e : P ↔ Q) (g : R {0}) (h : R {1}) → F Q → F P
t P Q e g h q = simp (e, cg, g, h) q
";
    with(src, |c| admitted(c, &["t"]));
}

/// An equation that permutes its variables under a face alone is no permutation, whichever place is met first.
#[test]
fn a_face_makes_no_permutation() {
    let src = "mod _ (k : ℕ → ℕ → ℕ → ℕ) (i : 𝕀) (p q : zero ≡ zero) (e : (x y : ℕ) → k (p i) x y ≡ k (q i) y x) (T : ℕ → ℕ → Type 0) (a b : ℕ) where
  first : T (k (q i) b a) (hcom 0 1 (k zero a b) [ i = 0 ↦ j. k zero a b ]) → T (k (p i) a b) (hcom 0 1 (k zero a b) [ i = 0 ↦ j. k zero a b ])
  first t = simp e t

  last : T (hcom 0 1 (k zero a b) [ i = 0 ↦ j. k zero a b ]) (k (q i) b a) → T (hcom 0 1 (k zero a b) [ i = 0 ↦ j. k zero a b ]) (k (p i) a b)
  last t = simp e t
";
    with(src, |c| admitted(c, &["first", "last"]));
}

/// In a record in which a field is named, each field is a hypothesis for those after it, also one that the same round rewrites.
#[test]
fn the_fields_of_a_dependent_record_are_hypotheses() {
    let src =
        "mod _ (A C D : Type 0) (P Q : A → Type 0) (e : C → (n : A) → P n ↔ Q n) (cd : C ↔ D) where
  kept : C × (n : A) × Q n → C × (n : A) × P n
  kept h = simp e h

  both : D × (n : A) × Q n → C × (n : A) × P n
  both h = simp (e, cd) h

  there : C × (n : A) × P n → D × (n : A) × Q n
  there h = simp (e, cd) at h
";
    with(src, |c| admitted(c, &["kept", "both", "there"]));
}
