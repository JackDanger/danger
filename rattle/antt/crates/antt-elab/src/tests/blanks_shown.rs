// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A metavariable is shown without the variables that no text can name at the place, so that what a goal shows can be pasted
//! back: antt reads `?0 k` as a blank if `k` is in scope.

use crate::session::{Checked, Status, check_file};

const PRELUDE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)

pick : {A : Type 0} (n : ℕ) → Vec A n → ℕ
pick n v = n

";

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = format!("{PRELUDE}{src}");
    super::with_large_stack(move |_| f(&check_file(&src, antt_terms::StackBudget::UNLIMITED)))
}

/// The type of `name`'s second goal, and the names of its context's lines, a `!` before each that is not in scope.
fn second_goal(c: &Checked, name: &str) -> (String, String) {
    goal(c, name, 1)
}

/// The same of its `k`-th goal, counted from 0.
fn goal(c: &Checked, name: &str, k: usize) -> (String, String) {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    let g = &d.goals[k];
    let lines = (g.context.iter())
        .map(|e| format!("{}{}", if e.in_scope { "" } else { "!" }, e.name))
        .collect::<Vec<_>>();
    (
        g.goal.as_ref().expect("a type").glued.clone(),
        lines.join(" "),
    )
}

/// An implicit argument that the clause names stays among the arguments. One that it does not name is left out of them, and keeps its line.
#[test]
fn an_implicit_that_the_clause_does_not_name_is_left_out() {
    let src = "\
named : {A : Type 0} (k : ℕ) → Vec A k → ℕ
named {A = A} k v = pick ?a ?b

unnamed : {A : Type 0} (k : ℕ) → Vec A k → ℕ
unnamed k v = pick ?a ?b
";
    with(src, |c| {
        assert_eq!(
            second_goal(c, "named"),
            ("Vec (?2 A k v) (?0 A k v)".into(), "A k v".into())
        );
        assert_eq!(
            second_goal(c, "unnamed"),
            ("Vec (?2 k v) (?0 k v)".into(), "!A k v".into())
        );
    });
}

/// So do a variable that a nearer binder of its spelling hides, an argument that a pattern has replaced, and an induction hypothesis that no
/// pattern names.
#[test]
fn what_is_hidden_or_replaced_is_left_out() {
    let src = "\
shadowed : (k : ℕ) → Vec ℕ k → ℕ
shadowed k v = let g : ℕ → ℕ = λ k. pick ?a ?b in g zero

matched : (k : ℕ) → Vec ℕ k → ℕ
matched zero v = zero
matched (suc k) v = pick ?a ?b
";
    with(src, |c| {
        assert_eq!(
            second_goal(c, "shadowed"),
            ("Vec (?2 v k) (?0 v k)".into(), "!k' v k".into())
        );
        assert_eq!(
            second_goal(c, "matched"),
            ("Vec (?2 k v) (?0 k v)".into(), "k v".into())
        );
    });
}

/// What such a goal shows is read back at its hole: the printed type is written as the type of a `let` around the term that stood there.
#[test]
fn what_the_goal_shows_is_read_back() {
    let src = "\
unnamed : {A : Type 0} (k : ℕ) → Vec A k → ℕ
unnamed k v = pick k (let h : Vec (?0 k v) (?1 k v) = v in h)
";
    with(src, |c| {
        let d = c
            .decls
            .iter()
            .find(|d| d.name == "unnamed")
            .expect("unnamed");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    });
}

const MORE: &str = "\
data Px : ℕ → Type 0 where
  px : (n : ℕ) → Px n

data Eq : ℕ → ℕ → Type 0 where
  refl : (n : ℕ) → Eq n n

";

/// A metavariable's solution may name what the printer left out of its arguments. Here the blank in the hole's type is solved after the hole is
/// met, to the induction hypothesis that no pattern names, and to a field that the pattern leaves as `_`. The record that is filled in
/// at the declaration's end shows the recursive call for the hypothesis, and has a name and a line for the field.
#[test]
fn what_was_left_out_has_its_name_and_its_line_if_a_solution_names_it() {
    let src = format!(
        "{MORE}\
pair : {{a : ℕ}} → Px a → Eq a a → ℕ
pair p e = zero

f : ℕ → ℕ
f zero = zero
f (suc n) = pair ? (refl (f n))

data W : Type 0 where
  tip : W
  sup : (ℕ → W) → W

h : W → ℕ → ℕ
h tip m = zero
h (sup n) m = let p : (ℕ → ℕ) → ℕ = λ k. h (n (k m)) m in pair ? (refl (p (λ z. z)))

data Tn : ℕ → Type 0 where
  tn : {{n : ℕ}} → Px n → Tn n

g : (n : ℕ) → Tn n
g zero = tn (px zero)
g (suc _) = tn ?
"
    );
    with(&src, |c| {
        assert_eq!(goal(c, "f", 0), ("Px (f n)".into(), "n".into()));
        assert_eq!(goal(c, "h", 0), ("Px (h (n m) m)".into(), "n m p".into()));
        let (ty, lines) = goal(c, "g", 0);
        assert!(!ty.contains('‹') && !lines.contains('‹'), "{ty} | {lines}");
    });
}

/// A line of the context that holds a blank solved later is filled in, though another blank of the record stays open and was applied to
/// variables that have no line any more.
#[test]
fn a_line_is_filled_in_beside_a_blank_that_stays_open() {
    let src = format!(
        "{MORE}\
on2 : {{A : Type 0}} {{n : ℕ}} → (A → Px n) → A → ℕ
on2 g a = zero

frozen : ℕ → ℕ → ℕ
frozen zero m = zero
frozen (suc n) m = on2 (λ x. ?) m
"
    );
    with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "frozen").expect("frozen");
        let x = (d.goals[0].context.iter())
            .find(|e| e.name == "x")
            .expect("x");
        assert_eq!(x.ty.as_ref().expect("a type").glued, "ℕ");
        assert_eq!(goal(c, "frozen", 0), ("Px (?1 n m)".into(), "n m x".into()));
    });
}

/// The second print, by the saved names, leaves out what the first left out: `?0` is solved after the hole and `?1` stays open.
#[test]
fn the_print_at_the_declarations_end_leaves_the_same_out() {
    let src = format!(
        "{MORE}\
data Pr : ℕ → ℕ → Type 0 where
  pr : (a b : ℕ) → Pr a b

two : {{a b : ℕ}} → Pr a b → Px a → ℕ
two r p = zero

u : {{A : Type 0}} (k : ℕ) → A → Px k → ℕ
u k a p = two ? p
"
    );
    with(&src, |c| assert_eq!(goal(c, "u", 0).0, "Pr k (?1 k a p)"));
}

/// A message does not explain a name that it does not show.
#[test]
fn a_message_explains_no_variable_that_was_left_out() {
    let src = "\
data T : Type 0 where
  leaf : T
  node : T → T
  sq : (t : T) (i : 𝕀) → T [ i = 0 ↦ node t | i = 1 ↦ t ]

abbrev g : T → ℕ
g leaf = zero
g (node t) = suc _
g (sq t i) = zero
";
    with(src, |c| {
        let d = c.decls.iter().find(|d| d.name == "g").expect("g");
        let said = d.errors[0].message.to_string();
        assert!(
            said.contains("where `suc (?0 t)` is wanted")
                && said.contains(" — here `?0` is the `_` written at "),
            "{said}"
        );
        assert!(
            !said.contains("is the induction hypothesis of a field"),
            "{said}"
        );
    });
}

/// A `let` that has come to a blank under λs names that blank in a goal, which then pastes.
#[test]
fn a_let_that_is_a_blank_under_lambdas_names_it() {
    let text = |ty: &str| {
        format!(
            "sq : (b : 𝕀 → ℕ) → ((i j : 𝕀) → ℕ [ i = 0 ↦ b j | j = 0 ↦ b 0 ]) → ℕ\nsq b s = zero\n\n\
             t : ℕ → ℕ\nt k = sq _ (let b : 𝕀 → ℕ = _ in let hh : {ty} = ?q in hh)\n"
        )
    };
    let written = "(i j : 𝕀) → ℕ [ i = 0 ↦ b j | j = 0 ↦ b 0 ]";
    with(&text(written), move |c| {
        assert_eq!(goal(c, "t", 0), (written.into(), "k b".into()))
    });
    // (not where another variable has its name)
    let hidden = "sq : (b : ℕ → ℕ) → ((n : ℕ) → Vec ℕ (b n)) → ℕ\nsq b s = zero\n\n\
        t : ℕ → ℕ\nt k = sq _ (let b : ℕ → ℕ = _ in let hh : (n : ℕ) → Vec ℕ (b n) = λ b. ?q in hh)\n";
    with(hidden, |c| assert_eq!(goal(c, "t", 0).0, "Vec ℕ (?1 k b)"));
}
