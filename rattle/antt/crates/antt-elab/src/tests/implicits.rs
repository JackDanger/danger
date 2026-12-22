// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How an implicit argument is printed for a reader of the surface language: written `{x = t}`, or left out
//! where a printed argument determines it exactly; and a head's level arguments likewise. So two terms that
//! read alike in one context are definitionally equal, but for what an introduction form has from the type that is expected of it.
//! That what is printed reads back to the term that was printed is tested over whole libraries in
//! `crates/antt/tests/printed_types_read_back.rs`.

use crate::elab::error::ElabErrorKind as EK;
use crate::session::{Checked, Status, check_file};

fn with<R: Send + 'static>(src: &str, f: impl FnOnce(&Checked) -> R + Send + 'static) -> R {
    let src = src.to_string();
    super::with_large_stack(move |_| {
        crate::elab::read_again::BY_THE_RULE.set(true);
        f(&check_file(&src, antt_terms::StackBudget::UNLIMITED))
    })
}

/// The first goal of `name`: its context, and its type as stated (without the normal form after it).
fn goal(c: &Checked, name: &str) -> (String, String) {
    let d = c.decls.iter().find(|d| d.name == name).expect(name);
    assert!(d.errors.is_empty(), "{name}: {:?}", d.errors);
    let ty = d.goals[0].goal_text();
    let stated = ty.split("  (unfolded").next().expect("a first part");
    (d.goals[0].context_text(), stated.trim_end().to_string())
}

const PRE: &str = "\
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  [] : List A
  cons : A → List A → List A

Same : {A : Type 0} → A → A → Type 0
Same x y = ℕ

none : {A : Type 0} → List A
none = []

Both : {A B : Type 0} → A → (ℕ → B) → Type 0
Both a f = ℕ

At : (P : ℕ → Type 0) {a : ℕ} (x : P a) → Type 0
At P x = ℕ
";

/// The rule, case by case. Each printed type is then put back as the body of a declaration, and is admitted.
#[test]
fn an_implicit_argument_is_left_out_where_a_printed_argument_determines_it() {
    let cases = [
        // two variables: their types tell `A`
        ("(x y : ℕ) → Same x y", "x y", "Same x y"),
        // an application of a variable tells too, whatever stands beside it
        ("(f : ℕ → ℕ) → Same (f zero) zero", "f", "Same (f 0) 0"),
        // numbers, λs, tuples and a constructor whose fields leave a parameter open are checked against a type, and tell none
        ("Same zero zero", "", "Same {A = ℕ} 0 0"),
        (
            "Same (cons zero []) []",
            "",
            "Same {A = List ℕ} (cons 0 []) []",
        ),
        (
            "Same {A = ℕ → ℕ} (λ n. n) (λ n. n)",
            "",
            "Same {A = ℕ → ℕ} (λ n. n) (λ n. n)",
        ),
        ("(f : ℕ → ℕ) → Same f (λ n. n)", "f", "Same f (λ n. n)"),
        // a later argument tells too, if what comes before it can wait
        (
            "(x : ℕ) → Same [] (cons zero (cons x []))",
            "x",
            "Same [] (cons 0 (cons x []))",
        ),
        // so can a λ, unless it holds an `elim` or an update, and a tuple whose type has to compute first
        (
            "(Q : ℕ → Type 0) (S : Type 0) (l : List ℕ) → Fold {A = ℕ} {B = Type 0} (λ y h. Q y × h) S l",
            "Q S l",
            "Fold (λ y h. Q y × h) S l",
        ),
        (
            "(S : Type 0 × ℕ) (l : List ℕ) → Fold {A = ℕ} {B = Type 0 × ℕ} (λ y h. elim y [ zero ↦ h | suc k ↦ (h.0, k) ]) S l",
            "S l",
            "Fold {A = ℕ} {B = Type 0 × ℕ} (λ y h. elim y as (λ x. Type 0 × ℕ) [ zero ↦ h | suc k ↦ (h.0, k) ]) S l",
        ),
        (
            "(n : ℕ) (l : List R) → Any {A = R} (λ w. Same (record w { a = n }) w) l",
            "n l",
            "Any {A = R} (λ w. Same (record w {a = n}) w) l",
        ),
        (
            "(t : Tag zero) (x : ℕ) → Of {n = zero} (x, x) t",
            "t x",
            "Of (x, x) t",
        ),
        // of two that could wait for each other one is written
        (
            "(x : Sig ℕ (λ _. Tag 1)) → Each {n = 1} {m = 1} x x",
            "x",
            "Each {n = 1} x x",
        ),
        // what the result type alone determines is always written; and such a call tells the `A` of the call around it
        (
            "Same (none {A = ℕ}) none",
            "",
            "Same (none {A = ℕ}) (none {A = ℕ})",
        ),
        // each position for itself: `a` tells `A`, and the λ does not tell `B`
        ("(a : ℕ) → Both a (λ n. n)", "a", "Both {B = ℕ} a (λ n. n)"),
        ("(a : ℕ) (f : ℕ → ℕ) → Both a f", "a f", "Both a f"),
        // an implicit position after an explicit one; `P a` determines `a` for the check, but not exactly: a `P` can forget it
        (
            "(P : ℕ → Type 0) (x : P zero) → At P x",
            "P x",
            "At P {a = 0} x",
        ),
    ];
    let pre = format!(
        "{PRE}
Fold : {{A : Type 0}} {{B : Type 1}} → (A → B → B) → B → List A → Type 0
Fold f z l = ℕ

Any : {{A : Type 0}} → (A → Type 0) → List A → Type 0
Any P l = ℕ

record R : Type 0 where
  a : ℕ
  b : ℕ
  c : ℕ

data Tag (n : ℕ) : Type 0 where
  tag : Tag n

abbrev El : ℕ → Type 0
El zero = ℕ × ℕ
El (suc n) = ℕ

Of : {{n : ℕ}} → El n → Tag n → Type 0
Of x t = ℕ

data Sig (A : Type 0) (B : A → Type 0) : Type 0 where

Each : {{n m : ℕ}} → Sig (El m) (λ _. Tag n) → Sig (El n) (λ _. Tag m) → Type 0
Each x y = ℕ
"
    );
    let mut src = pre.clone();
    for (k, (ty, pats, _)) in cases.iter().enumerate() {
        src.push_str(&format!("\ng{k} : {ty} → ℕ\ng{k} {pats} u = ?\n"));
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| {
                let (context, _) = goal(c, &format!("g{k}"));
                let mut lines = context.lines().map(str::trim);
                let line = lines.find_map(|line| line.strip_prefix("u : "));
                line.expect("u's line").to_string()
            })
            .collect::<Vec<String>>()
    });
    let want: Vec<&str> = cases.iter().map(|(_, _, printed)| *printed).collect();
    assert_eq!(shown, want);
    let mut again = pre;
    for (k, ((ty, pats, _), printed)) in cases.iter().zip(&shown).enumerate() {
        let binders = ty.rsplit_once(" → ").map_or("", |(binders, _)| binders);
        let arrow = if binders.is_empty() { "" } else { " → " };
        again.push_str(&format!(
            "\nabbrev back{k} : {binders}{arrow}Type 0\nback{k} {pats} = {printed}\n"
        ));
    }
    let refused = with(&again, |c| {
        (c.decls.iter())
            .filter(|d| d.status != Status::Admitted)
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .collect::<Vec<String>>()
    });
    assert!(refused.is_empty(), "{again}\n{refused:?}");
}

/// Signatures that make two different terms read alike under a rule that asks only
/// that the first explicit argument whose declared type MENTIONS the implicit be a variable. In each, that type drops the
/// implicit at the use. Now each of the two terms shows it.
#[test]
fn what_no_printed_argument_determines_exactly_is_written() {
    let decls = "
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

data Vec : ℕ → Type 0 where
  vnil : Vec zero
  vcons : {n : ℕ} → ℕ → Vec n → Vec (suc n)

record Pt : Type 1 where
  car : Type 0
  pnt : car

data TR (R : Pt) : Type 0 where
  tr : TR R

infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

at : (P : ℕ → Type 0) {a : ℕ} (x : P a) → ℕ
at P x = zero

abbrev K : Type 0 → Type 0
K A = ℕ

H : {A : Type 0} (x : K A) (y : List A) → Type 0
H x y = ℕ

abbrev F : ℕ → Type 0
F = elim [ zero ↦ ℕ | suc m ↦ ℕ ]

H2 : {n : ℕ} (x : F n) (y : Tg n) → Type 0
H2 x y = ℕ

H3 : {R : Pt} (x : R.car) (y : TR R) → Type 0
H3 x y = ℕ

abbrev half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)

H5 : {n : ℕ} (x : Vec (half n)) (y : Tg n) → Type 0
H5 x y = ℕ

abbrev Ap : (ℕ → Type 0) → ℕ → Type 0
Ap G n = G n

H12 : {a : ℕ} (x : Ap (λ _. ℕ) a) (y : Tg a) → Type 0
H12 x y = ℕ

H13 : {a b : ℕ} (x : Ap (λ _. ℕ) b) (y : Tg a) (z : Tg b) → Type 0
H13 x y z = ℕ

abbrev KN : ℕ → Type 0
KN n = ℕ

mod _ {n : ℕ} (x : KN n) where
  item : Tg n → Type 0
  item y = ℕ

H8 : {a : ℕ} (p : (i : 𝕀) → ℕ [ i = 0 ↦ half a ]) (y : Tg a) → Type 0
H8 p y = ℕ

abbrev plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)

abbrev Fam : ℕ → Type 0
Fam zero = ℕ
Fam (suc m) = ℕ → ℕ

H10 : {n : ℕ} (x : Vec (plus n n)) (f : Fam n) (y : Vec n) → Type 0
H10 x f y = ℕ

H7 : {A : Type 0} (x : K A) (f : A) (y : List A) → Type 0
H7 x f y = ℕ

data Pt2 (A : Type 0) (a : A) : Type 0 where
  pt2 : Pt2 A a

K2 : {A : Type 0} {z : A} (xs : List A) (p : Pt2 A z) → Type 0
K2 xs p = ℕ
";
    let cases = [
        // the two halves of ONE goal
        (
            "(k : ℕ) → at (λ _. ℕ) {a = zero} k ≡ at (λ _. ℕ) {a = suc zero} k",
            "k",
            "at (λ x. ℕ) {a = 0} k ≡ at (λ x. ℕ) {a = 1} k",
        ),
        (
            "(k : ℕ) → At (λ _. ℕ) {a = zero} k × At (λ _. ℕ) {a = suc zero} k",
            "k",
            "At (λ x. ℕ) {a = 0} k × At (λ x. ℕ) {a = 1} k",
        ),
        // an alias that drops its argument; the position that determines `A` holds a constructor
        (
            "(k : ℕ) → H {A = ℕ} k [] × H {A = ℕ → ℕ} k []",
            "k",
            "H {A = ℕ} k [] × H {A = ℕ → ℕ} k []",
        ),
        // (and with a variable there, which tells it)
        ("(k : ℕ) (ys : List ℕ) → H k ys", "k ys", "H k ys"),
        // a type by cases that computes at the use
        (
            "(k : ℕ) → H2 {n = zero} k tg × H2 {n = suc zero} k tg",
            "k",
            "H2 {n = 0} k tg × H2 {n = 1} k tg",
        ),
        // a projection
        (
            "(k : ℕ) → H3 {R = record { car = ℕ; pnt = zero }} k tr × H3 {R = record { car = ℕ; pnt = suc zero }} k tr",
            "k",
            "H3 {R = record {car = ℕ; pnt = 0}} k tr × H3 {R = record {car = ℕ; pnt = 1}} k tr",
        ),
        // a function by cases, stuck at the declaration
        (
            "(v : Vec zero) → H5 {n = zero} v tg × H5 {n = suc zero} v tg",
            "v",
            "H5 {n = 0} v tg × H5 {n = 1} v tg",
        ),
        // under a constant λ
        (
            "(k : ℕ) → H12 {a = zero} k tg × H12 {a = suc zero} k tg",
            "k",
            "H12 {a = 0} k tg × H12 {a = 1} k tg",
        ),
        (
            "(k : ℕ) → H13 {a = zero} {b = zero} k tg tg × H13 {a = zero} {b = suc zero} k tg tg",
            "k",
            "H13 {a = 0} {b = 0} k tg tg × H13 {a = 0} {b = 1} k tg tg",
        ),
        // a `mod _` block's parameter
        (
            "(k : ℕ) → item {n = zero} k tg × item {n = suc zero} k tg",
            "k",
            "item {n = 0} k tg × item {n = 1} k tg",
        ),
        // a path's end under a function by cases
        (
            "(p : (i : 𝕀) → ℕ [ i = 0 ↦ zero ]) → H8 {a = zero} p tg × H8 {a = suc zero} p tg",
            "p",
            "H8 {a = 0} p tg × H8 {a = 1} p tg",
        ),
        // `y` determines `n`, and what comes before it waits
        (
            "(x : Vec (suc (suc zero))) (y : Vec (suc zero)) → H10 {n = suc zero} x (λ m. m) y",
            "x y",
            "H10 x (λ m. m) y",
        ),
        (
            "(k : ℕ) (ys : List (ℕ → ℕ)) → H7 {A = ℕ → ℕ} k (λ n. n) ys",
            "k ys",
            "H7 k (λ n. n) ys",
        ),
        // `xs` determines `A`; `z`, which a constructor does not tell, is written, and waits
        (
            "(xs : List (ℕ → ℕ)) → K2 {A = ℕ → ℕ} {z = λ n. n} xs pt2",
            "xs",
            "K2 {z = λ n. n} xs pt2",
        ),
        // (and where `z` is left out too, so is `A`)
        (
            "(xs : List ℕ) (z : ℕ) (p : Pt2 ℕ z) → K2 xs p",
            "xs z p",
            "K2 xs p",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (ty, pats, _)) in cases.iter().enumerate() {
        src.push_str(&format!("\ng{k} : {ty}\ng{k} {pats} = ?\n"));
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<String>>()
    });
    let want: Vec<&str> = cases.iter().map(|(_, _, printed)| *printed).collect();
    assert_eq!(shown, want);
}

/// A refusal's two sides, and a goal beside a hypothesis, that differ in such an argument alone.
#[test]
fn two_terms_seen_side_by_side_never_read_alike() {
    let src = format!(
        "{PRE}
bad : (k : ℕ) → At (λ _. ℕ) {{a = zero}} k → At (λ _. ℕ) {{a = suc zero}} k
bad k u = u

holed : (k : ℕ) → Same k k → At (λ _. ℕ) {{a = zero}} k → At (λ _. ℕ) {{a = suc zero}} k
holed k s u = ?
"
    );
    with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "bad").expect("bad");
        let e = &d.errors[0];
        assert_eq!(e.kind, EK::TypeMismatch);
        let (zero, one) = ("At (λ x. ℕ) {a = 0} k", "At (λ x. ℕ) {a = 1} k");
        let said = e.message.finding();
        assert!(
            said.contains(&format!("`{zero}`")) && said.contains(&format!("`{one}`")),
            "{said}"
        );
        assert!(!said.contains("are identical"), "{said}");
        assert_eq!(
            (e.expected().as_deref(), e.actual().as_deref()),
            (Some(one), Some(zero))
        );
        // (a line that is not in question is printed by the rule all the same)
        let (context, ty) = goal(c, "holed");
        assert!(
            context.contains("s : Same k k") && context.contains(&format!("u : {zero}")),
            "{context}"
        );
        assert_eq!(ty, one);
    });
}

/// The positions are those of the head's whole telescope: inside the head's own `mod _` block, where the block's parameters are not
/// written; beside level arguments; and in an application that goes on past the telescope.
#[test]
fn the_positions_are_counted_alike_inside_a_block_beside_levels_and_past_the_telescope() {
    let src = format!(
        "{PRE}
mod _ (B : Type 0) where
  keep : {{A : Type 0}} → A → B → A
  keep a b = a

  inside : (a : ℕ) (b : B) → Same (keep a b) (keep zero b) → ℕ
  inside a b u = ?

outside : (a b : ℕ) → Same (keep ℕ a b) a → ℕ
outside a b u = ?

idl {{ℓ}} : {{A : Type ℓ}} → A → A
idl x = x

Wrapl {{ℓ}} : {{A : Type ℓ}} → A → Type 0
Wrapl x = ℕ

levels {{ℓ}} : (A : Type ℓ) (x : A) → Same (idl zero) zero → Wrapl (idl x) → ℕ
levels A x u v = ?

abbrev Arrow : Type 0
Arrow = ℕ → ℕ

on : {{A : Type 0}} → A → Arrow
on x = λ n. n

past : (a : ℕ) → Same (on a zero) (on zero a) → ℕ
past a u = ?
"
    );
    with(&src, |c| {
        let line = |name: &str, of: &str| {
            let (context, _) = goal(c, name);
            let line = context.lines().find(|l| l.trim().starts_with(of));
            line.unwrap_or_else(|| panic!("{name}: {context}"))
                .trim()
                .to_string()
        };
        assert_eq!(line("inside", "u :"), "u : Same (keep a b) (keep 0 b)");
        assert_eq!(line("outside", "u :"), "u : Same (keep ℕ a b) a");
        assert_eq!(
            line("levels", "u :"),
            // (`idl 0` has its type from its place, which `Same`'s `A` fixes)
            "u : Same {A = ℕ} (idl 0) 0"
        );
        assert_eq!(line("levels", "v :"), "v : Wrapl (idl x)");
        assert_eq!(line("past", "u :"), "u : Same (on a 0) (on {A = ℕ} 0 a)");
    });
}

/// A term that is shown because it did NOT pass its check has every implicit argument written. That `y`'s type fixes `n` is a fact
/// about well-typed terms: here `rw`'s motive is `λ x. G1 {n = x} y` with `y : Tg a`, and by the rule it would read `λ x. G1 y`, which
/// is a well-typed family.
#[test]
fn a_term_that_failed_its_check_is_printed_with_every_implicit_argument() {
    let src = format!(
        "{PRE}
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

infix 4 ◌≡◌
abbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
◌≡◌ {{A = A}} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

G1 : {{n : ℕ}} (y : Tg n) → Type 0
G1 y = ℕ

r1 : (a b : ℕ) (e : a ≡ b) (y : Tg a) → G1 y
r1 a b e y = rw e ?
"
    );
    with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "r1").expect("r1");
        assert_eq!(
            d.errors[0].kind,
            EK::RewriteMotiveIllTyped,
            "{:?}",
            d.errors
        );
        let said = d.errors[0].message.finding();
        assert!(said.ends_with(": `G1 {n = x} y`"), "{said}");
    });
}

/// A variable that the reader cannot write tells nothing: its name is the display's own. (By the rule without that clause, and before
/// the two variables had two names, the message read "as printed, the two types are identical: expected type `G1 x`,
/// but this has type `G1 x`". `search` takes no unnamed binder as a hypothesis,
/// so here a blank is solved by each.)
#[test]
fn a_variable_that_the_reader_cannot_write_tells_nothing() {
    let src = format!(
        "{PRE}
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

G1 : {{n : ℕ}} (y : Tg n) → Type 0
G1 y = ℕ

data W (n : ℕ) (y : Tg n) : Type 0 where
  w : W n y

data P (n : ℕ) : Type 0 where
  mk : (x : Tg n) → W n x → P n

n2 : P zero → P (suc zero) → ℕ
n2 (mk _ p) (mk _ q) = let t : Tg zero = _ in let a : W zero t = p in let s : Tg (suc zero) = _ in let b : W (suc zero) s = q in let u : G1 t = ? in let v : G1 s = u in zero
"
    );
    with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "n2").expect("n2");
        let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
        let said = e.message.finding();
        assert!(!said.contains("are identical"), "{said}");
        assert!(
            said.contains("expected type `G1 {n = 1} x'`, but this has type `G1 {n = 0} x`"),
            "{said}"
        );
    });
    // `rw` says so if the goal's TEXT shows what it looked for. (The two were printed apart, and the goal's own
    // binder took the name that the other text gave to an unnamed induction hypothesis: "Looked for `g1 h` in the goal
    // `(h : Tg (sz r)) → G2 0 (g1 h)`", under "The goal as printed shows that endpoint". A hypothesis is now shown as the call, so
    // here the binder with no name is a field that the pattern leaves as `_`.)
    let src = format!(
        "{PRE}
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

infix 4 ◌≡◌
abbrev ◌≡◌ : {{A : Type 0}} → A → A → Type 0
◌≡◌ {{A = A}} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

g1 : {{n : ℕ}} (y : Tg n) → ℕ
g1 y = zero

G2 : (k m : ℕ) → Type 0
G2 k m = ℕ

data W (n : ℕ) (y : Tg n) : Type 0 where
  w : W n y

data P (n : ℕ) : Type 0 where
  mk : (hl : Tg n) → W n hl → P n

f9 : (m : ℕ) → P m → Tg m
f9 m (mk _ p) = let t : Tg m = _ in let a : W m t = p in let e : g1 t ≡ zero = ? in let u : (hl : Tg (suc m)) → G2 zero (g1 hl) = rw e ? in tg
"
    );
    with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "f9").expect("f9");
        let e =
            (d.errors.iter().find(|e| e.kind == EK::RewriteNoOccurrence)).expect("no occurrence");
        let said = e.message.finding();
        assert!(!said.contains("as printed shows"), "{said}");
        assert!(
            said.contains("`g1 {n = m} hl`")
                && said.contains("`(hl' : Tg (suc m)) → G2 0 (g1 hl')`"),
            "{said}"
        );
    });
}

/// In a GOAL's RECORD such a variable does tell, if the record lists it with its type: the line stands right
/// above, all the record's texts go by one assignment of names, and no two lines share a name. So a goal reads alike whether or not the
/// clause binds the signature's implicit arguments. (It read `p : ◌≡◌ {A = A} x y` ⊢ `◌≡◌ {A = A} y x`, and a path at a dimension
/// `q @ i ⟨x, y⟩`.) A message stays as it was: it has no lines above it.
#[test]
fn in_a_goals_record_a_variable_that_the_record_lists_tells_its_type() {
    let decls = "
infix 4 ◌≡◌
abbrev ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]
";
    let sym = "sym : {A : Type 0} {x y : A} → x ≡ y → y ≡ x";
    let at = "at : {A : Type 0} {x y : A} (q : x ≡ y) (i : 𝕀) → q i ≡ q i";
    let unbound = format!("{PRE}{decls}\n{sym}\nsym p = ?\n\n{at}\nat _ i = ?\n");
    let bound = format!(
        "{PRE}{decls}\n{sym}\nsym {{A = A}} {{x = x}} {{y = y}} p = ?\n\n{at}\nat {{A = A}} {{x = x}} {{y = y}} q i = ?\n"
    );
    let shown = |src: &str| with(src, |c| ["sym", "at"].map(|name| goal(c, name)));
    let [(sym_lines, sym_goal), (at_lines, at_goal)] = shown(&unbound);
    assert_eq!(sym_goal, "y ≡ x");
    assert!(sym_lines.contains("x : A  (not in scope)"), "{sym_lines}");
    assert!(sym_lines.contains("p : x ≡ y"), "{sym_lines}");
    assert_eq!(at_goal, "q i ≡ q i");
    assert!(at_lines.contains("q : x ≡ y  (not in scope)"), "{at_lines}");
    // with the names bound the same texts, less the notes
    let plain = |lines: &str| lines.replace("  (not in scope)", "");
    let [(sym_bound, sym_goal_bound), (at_bound, at_goal_bound)] = shown(&bound);
    assert_eq!((plain(&sym_lines), sym_goal), (sym_bound, sym_goal_bound));
    assert_eq!((plain(&at_lines), at_goal), (at_bound, at_goal_bound));
    // where a text of the record is cut short, the part that tells may be what was cut: nothing is listed then (as in
    // `a : Foo x`, `b : Foo y` under two lines that were cut before `n` and `m`)
    let big = "ℕ → ".repeat(2_500) + "ℕ";
    let cut = format!(
        "{PRE}\ndata Vc (A : Type 0) (n : ℕ) : Type 0 where\n  vc : Vc A n\n\nFoo : {{n : ℕ}} → Vc ({big}) n → Type 0\nFoo v = ℕ\n\n\
         t : {{n m : ℕ}} (x : Vc ({big}) n) (y : Vc ({big}) m) → Foo x → Foo y → ℕ\nt _ _ a b = ?\n"
    );
    let lines = with(&cut, |c| goal(c, "t").0);
    assert!(
        lines.contains("a : Foo {n = n} x") && lines.contains("b : Foo {n = m} y"),
        "{}",
        lines
            .lines()
            .filter(|l| l.len() < 200)
            .collect::<Vec<_>>()
            .join("\n")
    );
    // (The check can say no: with lines that `antt check` shows whole, the two lines do tell, and `n` and `m` are left out. A host that shows less of a text whole
    // cuts those lines before `n` and `m`, and then `a` and `b` read alike: `report::TextRoom` says so.)
    let middling = "ℕ → ".repeat(800) + "ℕ";
    assert!((crate::report::SHOWN_CAP..crate::report::WHOLE_IN_TEXT).contains(&middling.len()));
    let lines = with(&cut.replace(&big, &middling), |c| goal(c, "t").0);
    assert!(
        lines.contains("a : Foo x") && lines.contains("b : Foo y"),
        "{}",
        lines
            .lines()
            .filter(|l| l.len() < 200)
            .collect::<Vec<_>>()
            .join("\n")
    );
    // so where a line is cut only once it is filled in, when the declaration ends (as in `⊢ G a` under a cut line)
    let late = format!(
        "{PRE}\ndata Box (A : Type 0) (n : ℕ) : Type 0 where\n  box : Box A n\n\nG : {{n : ℕ}} {{A : Type 0}} → Box A n → Type 0\nG b = ℕ\n\n\
         apd : {{A : Type 0}} {{B : A → Type 0}} → ((a : A) → B a) → (a : A) → B a\napd f a = f a\n\n\
         bigv : (n : ℕ) → Box ({big}) n\nbigv n = box\n\nt2 : (n : ℕ) → G (bigv n)\nt2 n = apd {{B = λ w. G w}} (λ _. ?) (bigv n)\n"
    );
    let shown = with(&late, |c| goal(c, "t2").1);
    assert!(
        shown.starts_with("G {n = n} {A = ℕ → "),
        "{}",
        &shown[..shown.len().min(80)]
    );
    // a probe's verdict writes everything, as before
    let probe = format!("{PRE}{decls}\n{sym}\nsym p = {{! p !}}\n");
    with(&probe, |c| {
        let d = c.decls.iter().find(|d| d.name == "sym").expect("sym");
        let said = (d.goals[0].probe.as_ref()).and_then(|p| p.error.clone());
        let said = said.expect("it does not fit");
        assert!(
            said.contains("expected type `◌≡◌ {A = A} y x`, but this has type `◌≡◌ {A = A} x y`"),
            "{said}"
        );
    });
}

/// `{-` opens a block comment and `-}` closes one, `{!` and `!}` a probe, and a name may begin or end with `-` or `!`: a space keeps the
/// brace from it. Pasted back, `{-n = 0}` and `{!n = 0}` stopped the whole file, and `{-a = x-}` would have been read as nothing at all.
#[test]
fn a_brace_is_kept_from_a_name_that_begins_or_ends_with_a_dash() {
    let decls = "
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

nm : { -n : ℕ} (y : Tg -n) → Type 0
nm y = ℕ

np : { !n : ℕ} (y : Tg !n) → Type 0
np y = ℕ
";
    let src = format!(
        "{PRE}{decls}
g0 : nm {{ -n = zero }} tg → ℕ
g0 u = ?

g1 : (x- : ℕ) → At (λ _. ℕ) {{a = x- }} x- → ℕ
g1 x- u = ?

g2 : (x! : ℕ) → np {{ !n = x! }} tg → ℕ
g2 x! u = ?
"
    );
    let shown = with(&src, |c| {
        ["g0", "g1", "g2"].map(|name| {
            let (context, _) = goal(c, name);
            let mut lines = context.lines().map(str::trim);
            let line = lines.find_map(|line| line.strip_prefix("u : "));
            line.expect("u's line").to_string()
        })
    });
    assert_eq!(
        shown,
        [
            "nm { -n = 0} tg",
            "At (λ x. ℕ) {a = x- } x-",
            "np { !n = x! } tg"
        ]
    );
    let again = format!(
        "{PRE}{decls}
abbrev back0 : Type 0
back0 = {}

abbrev back1 : (x- : ℕ) → Type 0
back1 x- = {}

abbrev back2 : (x! : ℕ) → Type 0
back2 x! = {}
",
        shown[0], shown[1], shown[2]
    );
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// The same for a record value's first and last field, and for a list of levels. Unspaced, `record {-f = x-; g- = x-}` reads back as one
/// comment, and `Up {-ℓ} ℕ` as one that nothing closes. (`Up`'s level is written: only its result names it.)
#[test]
fn a_brace_is_kept_from_a_label_or_a_level_that_begins_or_ends_with_a_dash() {
    let decls = "
record R- : Type 0 where
  -f : ℕ
  g- : ℕ

data TRm (r : R-) : Type 0 where
  trm : TRm r

data Up { -ℓ } (A : Type 0) : Type -ℓ where
  up : A → Up A
";
    let src = format!(
        "{PRE}{decls}
g0 : (x- : ℕ) → TRm (record {{ -f = x-; g- = x- }})
g0 x- = ?

g1 {{ -ℓ }} : ℕ → Up {{ -ℓ }} ℕ
g1 n = ?

g2 {{ ℓ- }} : ℕ → Up {{ ℓ- }} ℕ
g2 n = ?
"
    );
    let shown = with(&src, |c| {
        [goal(c, "g0").1, goal(c, "g1").1, goal(c, "g2").1]
    });
    assert_eq!(
        shown,
        [
            "TRm record { -f = x-; g- = x- }",
            "Up { -ℓ} ℕ",
            "Up {ℓ- } ℕ"
        ]
    );
    let again = format!(
        "{PRE}{decls}
abbrev back0 : (x- : ℕ) → Type 0
back0 x- = {}

abbrev back1 {{ -ℓ }} : Type -ℓ
back1 = {}

abbrev back2 {{ ℓ- }} : Type ℓ-
back2 = {}
",
        shown[0], shown[1], shown[2]
    );
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// The same for what antt TELLS THE USER TO WRITE: the edit that decides an implicit argument or a constructor's field which was left
/// undetermined (the report's `"edit"`, and "to decide it, write: …"), and the binding that a clause lacks. Each is taken as it is
/// printed, its slot filled, and put back: all is admitted. Unspaced, `len {-A = ℕ} []` stopped the whole file.
#[test]
fn a_brace_is_kept_from_such_a_name_in_what_antt_tells_the_user_to_write() {
    for (a, group) in [
        ("-A", "{ -A = ▢}"),
        ("!A", "{ !A = ▢}"),
        ("A-", "{A- = ▢}"),
        ("A", "{A = ▢}"),
    ] {
        let decls = format!(
            "
len : {{ {a} : Type 0 }} → List {a} → ℕ
len xs = zero

data Box : Type 1 where
  box : {{ {a} : Type 0 }} → List {a} → Box
"
        );
        let open = format!("{PRE}{decls}\nu : ℕ\nu = len []\n\nb : Box\nb = box []\n");
        let edits = with(&open, |c| {
            ["u", "b"].map(|name| {
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                let all: Vec<String> = (d.obligations.iter())
                    .flat_map(|o| o.decided_by.iter().map(|e| e.edit.clone()))
                    .collect();
                assert_eq!(all.len(), 1, "{name}: {:?}", d.obligations);
                all[0].clone()
            })
        });
        assert_eq!(
            edits,
            [format!("len {group}"), format!("box {group}")],
            "{a}"
        );
        let [len, boxed] = edits.map(|e| e.replace('▢', "ℕ"));
        let again = format!("{PRE}{decls}\nu : ℕ\nu = {len} []\n\nb : Box\nb = {boxed} []\n");
        with(&again, move |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in &c.decls {
                assert_eq!(
                    d.status,
                    Status::Admitted,
                    "{}: {:?} {:?}",
                    d.name,
                    d.errors,
                    d.obligations
                );
            }
        });
    }
    // a name that the signature binds and the clause does not: the binding ends with the name too
    for (a, group) in [
        ("-n", "{ -n = -n}"),
        ("n-", "{n- = n- }"),
        ("!n!", "{ !n! = !n! }"),
        ("n", "{n = n}"),
    ] {
        let src = format!(
            "{PRE}\ndata Tg (n : ℕ) : Type 0 where\n  tg : Tg n\n\nf : {{ {a} : ℕ }} → Tg {a} → ℕ\nf x = {a}\n"
        );
        let said = with(&src, |c| {
            let d = c.decls.iter().find(|d| d.name == "f").expect("f");
            d.errors[0].message.finding()
        });
        let wanted = format!("bind it on the left of the clause, `f {group} … = …`");
        assert!(said.contains(&wanted), "{a}: {said}");
        let again = format!(
            "{PRE}\ndata Tg (n : ℕ) : Type 0 where\n  tg : Tg n\n\nf : {{ {a} : ℕ }} → Tg {a} → ℕ\nf {group} x = {a}\n"
        );
        with(&again, move |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in &c.decls {
                assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            }
        });
    }
}

/// And for the advice of two refusals: "give it as …", where something needs a type that an implicit argument has not determined yet, and
/// "write … at that …", where the only value for one would use a variable that is not in scope for it. The group is taken as it is
/// printed, its `…` filled, and written after the head: all is admitted.
#[test]
fn a_brace_is_kept_from_such_a_name_in_the_advice_of_a_refusal() {
    let admitted = |src: String| {
        with(&src, move |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in &c.decls {
                assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            }
        })
    };
    let first_error = |src: &str, name: &'static str| {
        with(src, move |c| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            d.errors[0].words().into_owned()
        })
    };
    for (a, group) in [("-A", "{ -A = …}"), ("!A", "{ !A = …}"), ("A", "{A = …}")] {
        let app =
            format!("abbrev app : {{ {a} B : Type 0 }} → ({a} → B) → {a} → B\napp f x = f x\n");
        let body = "(λ x. elim x as (λ _. ℕ) [ zero ↦ zero | suc n ↦ zero ])";
        let said = first_error(
            &format!("{PRE}\n{app}\nabbrev w : ℕ\nw = app {body} _\n"),
            "w",
        );
        assert!(
            said.contains(&format!("; give it as `app {group}`")),
            "{a}: {said}"
        );
        let given = group.replace('…', "ℕ");
        admitted(format!(
            "{PRE}\n{app}\nabbrev w : ℕ\nw = app {given} {body} zero\n"
        ));
    }
    for (n, group) in [("-n", "{ -n = …}"), ("!n", "{ !n = …}"), ("n", "{n = …}")] {
        let decls = format!(
            "
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

k : {{ {n} : ℕ }} → ((x : ℕ) → Tg {n}) → ℕ
k f = zero

each : (x : ℕ) → Tg x
each x = tg

data Fam : Type 0 where
  fam : {{ {n} : ℕ }} → ((x : ℕ) → Tg {n}) → Fam
"
        );
        let said = first_error(&format!("{PRE}{decls}\nu : ℕ\nu = k (λ x. each x)\n"), "u");
        assert!(
            said.contains(&format!("write `{group}` at that `k`")),
            "{n}: {said}"
        );
        let given = group.replace('…', "zero");
        admitted(format!("{PRE}{decls}\nu : ℕ\nu = k {given} (λ x. tg)\n"));
        // (the same of a constructor's implicit field)
        let said = first_error(
            &format!("{PRE}{decls}\nv : Fam\nv = fam (λ x. each x)\n"),
            "v",
        );
        assert!(
            said.contains(&format!("write `{group}` at that `fam`")),
            "{n}: {said}"
        );
        admitted(format!(
            "{PRE}{decls}\nv : Fam\nv = fam {given} (λ x. tg)\n"
        ));
    }
}

/// One more piece of advice: how an implicit argument is given that only the result type determines. Written as it is printed, it is admitted.
#[test]
fn a_brace_is_kept_from_such_a_name_in_more_pieces_of_advice() {
    let admitted = |src: String| {
        with(&src, move |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in &c.decls {
                assert_eq!(
                    d.status,
                    Status::Admitted,
                    "{}: {:?} {:?}",
                    d.name,
                    d.errors,
                    d.obligations
                );
            }
        })
    };
    // the note on an implicit argument that only the result type determines
    for (a, group) in [("-a", "{ -a = …}"), ("a", "{a = …}")] {
        let decls = format!(
            "
abbrev Path : (A : Type 0) → A → A → Type 0
Path A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev rfl : {{ {a} : ℕ }} → Path ℕ {a} {a}
rfl = λ {{ {a} }} i. {a}

abbrev const : {{A B : Type 0}} → A → B → A
const a b = a
"
        );
        let notes = with(
            &format!("{PRE}{decls}\nabbrev l : ℕ\nl = const zero rfl\n"),
            |c| {
                let d = c.decls.iter().find(|d| d.name == "l").expect("l");
                let notes: Vec<String> = d
                    .obligations
                    .iter()
                    .filter_map(|o| o.note.clone())
                    .collect();
                notes.join("\n")
            },
        );
        assert!(
            notes.contains(&format!("give it as `{group}`")),
            "{a}: {notes}"
        );
        let given = group.replace('…', "zero");
        admitted(format!(
            "{PRE}{decls}\nabbrev l : ℕ\nl = const zero (rfl {given})\n"
        ));
    }
}

/// Nor that of a constructor that the file's header brings, also where the declaration itself binds the same spelling somewhere, `let nay … in …`: from
/// that binder inward the word means the variable, and in a pattern of another clause it is read as the constructor (it
/// was once a fault). The proposal is added with its `?` filled, and all is admitted. (How the question is recorded and replayed:
/// `incr::probe_tests::as_a_pattern_reads_it_the_header_brings_what_the_group_binds_too`. A refused group has no record.)
#[test]
fn a_proposed_pattern_names_no_variable_like_a_constructor_that_the_declaration_binds_anew() {
    use crate::session::{Cache, CheckOptions, MemoryModules, check_with};
    for (con, word, leaf) in BROUGHT_AND_BOUND_ANEW {
        let low = format!(
            "pub data Tw : Type 0 where\n  {con} yea : Tw\n\npub data W : Type 0 where\n  mk : ({word} : Tw) → Tw → W\n"
        );
        let dir = std::env::temp_dir().join(format!("antt-bound-anew-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        let run = |clauses: &str| {
            let text = format!("from lib.Low use Tw, {leaf}, yea, W, mk\n\nf : W → Tw\n{clauses}");
            let (low, dir) = (low.clone(), dir.clone());
            antt_terms::with_large_stack(move |stack| {
                let mut files = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
                let options = CheckOptions {
                    cache: Some(Cache { dir, threads: 0 }),
                    ..CheckOptions::on(stack)
                };
                let c = check_with(&text, "lib.App", &mut files, options);
                assert!(c.stopped.is_none(), "{:?}", c.stopped);
                let f = c.decls.iter().find(|d| d.name == "f").expect("f");
                f.errors.first().map(|e| e.words().into_owned())
            })
        };
        for (written, constructor) in [
            // (the control: nothing in the declaration binds the spelling)
            ("f (mk _ yea) = yea\n".to_string(), word.to_string()),
            (
                format!("f (mk _ yea) = let {word} : Tw = yea in {word}\n"),
                format!("lib.Low.{con}"),
            ),
        ] {
            let said = run(&written).expect("a clause is missing");
            let proposed = (super::told_to_write_whole(&said).into_iter())
                .find(|line| line.starts_with("f (mk "))
                .unwrap_or_else(|| panic!("{leaf}: {said}"));
            // (where the constructor comes in under an `as` name, its print is not checked here: pasting it back is)
            assert!(
                con != word || proposed == format!("f (mk _ {constructor}) = …"),
                "{leaf}: {said}"
            );
            let filled = proposed.replace('…', "yea");
            assert_eq!(run(&format!("{written}{filled}\n")), None, "{filled}");
        }
        let _ = std::fs::remove_dir_all(&dir);
    }
}

/// Each row: a constructor, the name of `mk`'s field (the word that the header brings the constructor under), and the header's leaf. `Prim` is the
/// only word under which a line can bring an item while it is also a qualifier's first segment.
const BROUGHT_AND_BOUND_ANEW: [(&str, &str, &str); 3] = [
    ("nay", "nay", "nay"),
    ("Prim", "Prim", "Prim"),
    ("nay", "Prim", "nay as Prim"),
];

/// So too for the binder of an `elim`'s case in a printed term, whose name antt picks: under the same header, and with the spelling bound somewhere
/// else in the declaration, a goal showed `mk nay b ↦ b`, and pasted that is refused, "no case for 1 constructor". The
/// goal is pasted in the type's place, and gives itself.
#[test]
fn a_printed_cases_binder_is_not_named_like_a_constructor_that_the_declaration_binds_anew() {
    use crate::session::{CheckOptions, MemoryModules, check_with};
    let goal = |(con, word, leaf): (&str, &str, &str), ty: &str, body: &str| {
        let low = format!(
            "pub data Tw : Type 0 where\n  {con} yea : Tw\n\npub data W : Type 0 where\n  mk : ({word} : Tw) → Tw → W\n\n\
             pub data Q : Tw → Type 0 where\n  q : (t : Tw) → Q t\n"
        );
        let text = format!(
            "from lib.Low use Tw, {leaf}, yea, W, mk, Q\n\nt : (w : W) → {ty}\nt w = {body}\n"
        );
        antt_terms::with_large_stack(move |stack| {
            let mut files = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
            let c = check_with(&text, "lib.App", &mut files, CheckOptions::on(stack));
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            let t = c.decls.iter().find(|d| d.name == "t").expect("t");
            assert_eq!(t.errors.len(), 0, "{text}: {:?}", t.errors);
            t.goals[0].goal_text()
        })
    };
    let written = "Q (elim w [ mk _ b ↦ b ])";
    let binding = |word: &str| format!("let u : Tw = (let {word} : Tw = yea in {word}) in ?h");
    for row in BROUGHT_AND_BOUND_ANEW {
        let primed = format!("Q (elim w as (λ x. Tw) [ mk {}' b ↦ b ])", row.1);
        for body in ["?h", &binding(row.1)] {
            assert_eq!(goal(row, written, body), primed, "{}: {body}", row.2);
            assert_eq!(goal(row, &primed, body), primed, "{}: {body}", row.2);
        }
    }
    // (The control: no line brings an item under `Prim`, so the word is the prelude's qualifier alone. A pattern binds it like any other.)
    let (row, kept) = (
        ("nay", "Prim", "nay"),
        "Q (elim w as (λ x. Tw) [ mk Prim b ↦ b ])",
    );
    assert_eq!(goal(row, written, &binding("Prim")), kept);
    assert_eq!(goal(row, kept, &binding("Prim")), kept);
}

/// A proposed clause or case gives no variable a name that a pattern there would not bind: that of a constructor of the module's own or of the
/// prelude's, of the `where`-bound function whose clause it is, or of a level parameter. Such a variable is written `_`. A field's name that nothing else is
/// spelled like is kept. One that repeats is told apart by primes, in a clause and in a case alike, and the primed name is held to the same.
/// Each proposal is looked for in what is printed; then it is added with its `?` filled, and all is admitted.
#[test]
fn a_proposed_pattern_names_no_variable_like_a_constructor() {
    let decls = "
data Tw : Type 0 where
  aa bb : Tw

data Dc (A : Type 0) : Type 0 where
  yea : A → Dc A
  nay : A → Dc A

data Wr : Type 0 where
  own : (nay : Tw) → Dc Tw → Wr
  pre : (refl : Tw) → Dc Tw → Wr
  free : (kept : Tw) → Dc Tw → Wr

data Pr : Type 0 where
  x' : Pr
  two : (x : Tw) → (x : Tw) → Pr

data Hp : Type 0 where
  hp : (help : Tw) → Dc Tw → Hp

data Dd : Type 0 where
  dd : (x : Tw) → Dd
  ee : Dd

data Ww : Type 0 where
  ww : Dd → Dd → Ww

data Ix : Tw → Type 0 where
  ia : (nay : Tw) → (kept : Tw) → Ix aa
  ib : Ix bb

data Lv : Type 0 where
  lv : (ℓ : Tw) → Dc Tw → Lv
";
    // (a function's text before its last clauses, and after them)
    let texts: [(&str, &str, &str, &[&str]); 10] = [
        (
            "cov",
            "cov : Wr → Tw\ncov (own _ (yea x)) = x\ncov (pre _ (yea x)) = x\ncov (free _ (yea x)) = x\n",
            "",
            &[
                "cov (own _ (nay _)) = …",
                "cov (pre _ (nay _)) = …",
                "cov (free kept (nay _)) = …",
            ],
        ),
        (
            "cases",
            "cases : Wr → Tw\ncases w = elim w [ own _ (yea x) ↦ x | pre _ d ↦ aa | free _ d ↦ aa",
            " ]\n",
            &["own _ (nay _)"],
        ),
        (
            "caseless",
            "caseless : Wr → Tw\ncaseless w = elim w [ ",
            " ]\n",
            &["own _ _", "pre _ _", "free kept _"],
        ),
        // (two fields of one name: in a case, and in the cases of an `elim` that has none)
        (
            "twice",
            "twice : Ww → Tw\ntwice w = elim w [ ww (dd _) ee ↦ aa | ww ee _ ↦ aa",
            " ]\n",
            &["ww (dd _) (dd _)"],
        ),
        (
            "caseless-twice",
            "caseless-twice : Pr → Tw\ncaseless-twice p = elim p [ ",
            " ]\n",
            &["x'", "two _ _"],
        ),
        // (at an index that is no variable, the cases are those that the index equations leave possible)
        (
            "at-an-index",
            "at-an-index : Ix aa → Tw\nat-an-index i = elim i [ ",
            " ]\n",
            &["ia _ kept"],
        ),
        // (a field that is called like a level parameter of the function)
        (
            "leveled",
            "leveled {ℓ} : (A : Type ℓ) → Lv → Tw\nleveled A (lv _ (yea x)) = x\n",
            "",
            &["leveled A (lv _ (nay _)) = …"],
        ),
        (
            "leveled-case",
            "leveled-case {ℓ} : (A : Type ℓ) → Lv → Tw\nleveled-case A w = elim w [ lv _ (yea x) ↦ x",
            " ]\n",
            &["lv _ (nay _)"],
        ),
        (
            "primed",
            "primed : Pr → Tw\nprimed x' = aa\n",
            "",
            &["primed (two _ _) = …"],
        ),
        (
            "outer",
            "outer : Hp → Tw\nouter h = help h\n  where\n    help : Hp → Tw\n    help (hp _ (yea x)) = x\n",
            "",
            &["help (hp _ (nay _)) = …"],
        ),
    ];
    let src = |filled: bool| {
        let each = texts.iter().map(|(name, before, after, proposed)| {
            let is_elim = before.contains("elim");
            let more: String = match (filled, is_elim) {
                (false, _) => String::new(),
                (true, false) => {
                    let indent = if *name == "outer" { "    " } else { "" };
                    (proposed
                        .iter()
                        .map(|p| format!("{indent}{}\n", p.replace('…', "aa"))))
                    .collect()
                }
                (true, true) => {
                    let cases: Vec<String> =
                        (proposed.iter().map(|p| format!("{p} ↦ aa"))).collect();
                    let bar = if before.trim_end().ends_with('[') {
                        ""
                    } else {
                        " | "
                    };
                    format!("{bar}{}", cases.join(" | "))
                }
            };
            format!("{before}{more}{after}\n")
        });
        format!("{PRE}{decls}\n{}", each.collect::<String>())
    };
    let said = with(&src(false), move |c| {
        texts.map(|(name, ..)| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            d.errors[0].words().into_owned()
        })
    });
    for ((name, _, _, proposed), said) in texts.iter().zip(&said) {
        for p in *proposed {
            assert!(said.contains(p), "{name}: {p}: {said}");
        }
    }
    with(&src(true), move |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// And for the clauses that the clause compiler proposes: a missing clause that writes out an implicit argument, or a constructor's
/// implicit field. Each is taken as it is printed, its `?` filled, and added to the function: all is admitted.
#[test]
fn a_brace_is_kept_from_such_a_name_in_a_clause_that_antt_proposes() {
    for (n, zero_group, suc_group) in [
        ("-n", "{ -n = zero }", "{ -n = suc _}"),
        ("!n", "{ !n = zero }", "{ !n = suc _}"),
        ("n", "{n = zero}", "{n = suc _}"),
    ] {
        let decls = format!(
            "
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

data Bx : Type 0 where
  mk : {{ {n} : ℕ }} → Tg {n} → Bx
"
        );
        let k = format!("k : {{ {n} : ℕ }} → Tg {n} → ℕ\nk {zero_group} t = zero\n");
        let h = format!("h : Bx → ℕ\nh (mk {zero_group} t) = zero\n");
        let src = format!("{PRE}{decls}\n{k}\n{h}");
        let missing = with(&src, |c| {
            ["k", "h"].map(|name| {
                let d = c.decls.iter().find(|d| d.name == name).expect(name);
                let said = d.errors[0].words();
                let [clause] = &super::told_to_write_whole(&said)[..] else {
                    panic!("{name}: {said}")
                };
                clause.clone()
            })
        });
        assert_eq!(
            missing,
            [
                format!("k {suc_group} t = …"),
                format!("h (mk {suc_group} t) = …")
            ],
            "{n}"
        );
        let [more_k, more_h] = missing.map(|clause| clause.replace('…', "zero"));
        let again = format!("{PRE}{decls}\n{k}{more_k}\n\n{h}{more_h}\n");
        with(&again, move |c| {
            assert!(c.stopped.is_none(), "{:?}", c.stopped);
            for d in &c.decls {
                assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
            }
        });
    }
    // the pattern of an `elim`'s case, as a refusal states it
    for (n, m, pattern) in [("-n", "m-", "mk { -n = m- } t"), ("n", "m", "mk {n = m} t")] {
        let src = format!(
            "{PRE}
data Tg (n : ℕ) : Type 0 where
  tg : Tg n

data Bx : Type 0 where
  mk : {{ {n} : ℕ }} → Tg {n} → Bx

same : Bx → Bx
same b = elim b [ mk {{ {n} = {m} }} t ↦ b ]
"
        );
        let said = with(&src, |c| {
            let d = c.decls.iter().find(|d| d.name == "same").expect("same");
            d.errors[0].message.finding()
        });
        assert!(said.contains(pattern), "{n}: {said}");
    }
}

/// The heads of these tests are sealed constants, whose declared type stands under the seal; `Both`'s `B` is left out only if the
/// types of the positions before the one that determines it are found there.
#[test]
fn a_definition_that_is_not_marked_abbrev_is_a_sealed_constant() {
    with(PRE, |c| {
        let (_, row) = (c.table.rows().find(|(_, g)| g.name == "Both")).expect("Both");
        assert!(
            matches!(row.kernel, crate::elab::KernelRef::Sealed(_)),
            "{:?}",
            row.kernel
        );
    });
}

/// The core text format writes an implicit argument like any other: what `antt-text`'s own parser reads has not moved.
#[test]
fn the_core_format_prints_an_implicit_argument_like_any_other() {
    let src = format!("{PRE}\nabbrev t : (x : ℕ) → Same x x → ℕ\nt x s = x\n");
    with(&src, |c| {
        let stack = antt_terms::StackBudget::UNLIMITED;
        assert_eq!(
            c.type_of("t", stack).expect("admitted"),
            "(x : ℕ) → Same x x → ℕ"
        );
        let d = c.lookup_written("t").expect("t");
        let ty = c.globals.def(d).expect("t").ty;
        let plain = antt_text::print::Printer::of(&c.globals, stack).term(&[], ty);
        assert_eq!(
            plain,
            "(x : scratch.T.ℕ) → scratch.T.Same scratch.T.ℕ x x → scratch.T.ℕ"
        );
    });
}

/// `antt type` writes a field's implicit arguments in braces also where the record's value is a definition's call: which record that is of is
/// told by the definition's declared type. So too where it is a binder whose type is a shorthand for the record's. Guards against printing `(idF 𝒞).map X Y f`, which is read with `X` at the first
/// explicit place. Each printed type is then read again, and is the type that was printed.
#[test]
fn antt_type_writes_the_implicit_arguments_of_a_field_of_a_call_in_braces() {
    let decls = "
record Cat : Type 1 where
  Ob : Type 0
  Hom : Ob → Ob → Type 0

record Fun (𝒞 : Cat) : Type 0 where
  map : {X Y : 𝒞.Ob} → 𝒞.Hom X Y → 𝒞.Hom X Y

idF : (𝒞 : Cat) → Fun 𝒞
idF 𝒞 = record { map = λ f. f }

abbrev t : (𝒞 : Cat) (X Y : 𝒞.Ob) (f : 𝒞.Hom X Y) → Same ((idF 𝒞).map f) f → ℕ
t 𝒞 X Y f s = zero

abbrev Short : Cat → Type 0
Short 𝒞 = Fun 𝒞

abbrev u : (𝒞 : Cat) (F : Short 𝒞) (X Y : 𝒞.Ob) (f : 𝒞.Hom X Y) → Same (F.map f) f → ℕ
u 𝒞 F X Y f s = zero
";
    // (`u`: a binder whose type is a shorthand for the record's, which the shorthand's body tells)
    let [shown, short] = with(&format!("{PRE}{decls}"), |c| {
        ["t", "u"].map(|name| (c.type_of(name, antt_terms::StackBudget::UNLIMITED)).expect(name))
    });
    assert!(!shown.contains(".map X Y f"), "{shown}");
    assert!(!short.contains(".map X Y f"), "{short}");
    let backs = format!("back : {shown}\nback = t\n\nback' : {short}\nback' = u\n");
    with(&format!("{PRE}{decls}\n{backs}"), |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// Two names that are the display's own though they do not look it, and a message that compares two TEXTS. A λ does not
/// show its variable's type: `rw` looks for `λ x. S x x` in `K (λ x. S x x)`, at two types. And a binder of the goal takes the
/// spelling of an own item that the endpoint shows. A variable that is spelled like the library keeps its name, and so is told from an
/// item `lib'` that the other text shows.
#[test]
fn a_lambdas_variable_and_a_primed_variable_tell_nothing() {
    let decls = "
infix 4 ◌≡◌
abbrev pub ◌≡◌ : {A : Type 0} → A → A → Type 0
◌≡◌ {A = A} x y = (i : 𝕀) → A [ i = 0 ↦ x | i = 1 ↦ y ]

pub data 𝔹 : Type 0 where
  tt ff : 𝔹

pub data Tg (n : ℕ) : Type 0 where
  tg : Tg n

pub g1 : {n : ℕ} (y : Tg n) → ℕ
g1 y = zero

pub G2 : (k m : ℕ) → Type 0
G2 k m = ℕ

pub S : {A : Type 0} (x y : A) → ℕ
S x y = zero

pub K : (𝔹 → ℕ) → Type 0
K f = ℕ

pub lib' : Tg zero
lib' = tg

pub h1 : (y : Tg zero) → ℕ
h1 y = zero

pub f2 : (g : Tg zero → ℕ) {m : ℕ} (x : Tg m) → ℕ
f2 g x = zero

pub f3 : (g : Tg zero → ℕ) (x : Tg zero) → ℕ
f3 g x = zero
";
    let low = format!("pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n{decls}");
    let app = "from lib.Low use ℕ, zero, suc, 𝔹, Tg, ◌≡◌, g1, G2, S, K, lib', h1, f2, f3

l1 : ℕ
l1 = let e : ◌≡◌ {A = ℕ → ℕ} (λ x. S x x) (λ x. zero) = ? in let u : K (λ x. S x x) = rw e ? in zero

a1 : (lib : Tg (suc zero)) → ℕ
a1 lib = let e : g1 lib' ≡ zero = ? in let u : G2 zero (g1 lib) = rw e ? in zero

hh : ℕ
hh = zero

i2 : ℕ
i2 = let e : S hh hh ≡ zero = ? in let u : (hh : Tg zero) → G2 zero (S hh hh) = rw e ? in zero

e5 : (x : Tg zero) → ℕ
e5 x = let e : h1 x ≡ zero = ? in let u : G2 zero (f2 h1 x) = rw e ? in zero

e6 : (x : Tg zero) → ℕ
e6 x = let e : h1 x ≡ zero = ? in let u : G2 zero (f3 h1 x) = rw e ? in zero
";
    let said = antt_terms::with_large_stack(move |stack| {
        use crate::session::{CheckOptions, MemoryModules, check_with};
        let mut low = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
        let c = check_with(app, "lib.App", &mut low, CheckOptions::on(stack));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        ["l1", "a1", "i2", "e5", "e6"].map(|name| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let e = (d.errors.iter().find(|e| e.kind == EK::RewriteNoOccurrence))
                .unwrap_or_else(|| panic!("{name}: {:?}", d.errors));
            e.message.finding()
        })
    });
    for said in &said {
        assert!(!said.contains("as printed shows"), "{said}");
    }
    assert!(
        said[0].contains("`λ x. S {A = ℕ} x x`") && said[0].contains("`K (λ x. S {A = 𝔹} x x)`"),
        "{}",
        said[0]
    );
    assert!(
        said[1].contains("`g1 lib'`") && said[1].contains("`G2 0 (g1 lib)`"),
        "{}",
        said[1]
    );
    // (`rw` prints the two by one assignment of names, so the goal's own binder keeps off the item that the endpoint shows. Printed
    // apart they read `S hh hh` and `(hh : Tg 0) → G2 0 (S hh hh)`)
    assert!(
        said[2].contains("`S hh hh`") && said[2].contains("`(hh' : Tg 0) → G2 0 (S hh' hh')`"),
        "{}",
        said[2]
    );
    // (two arguments side by side read like an application, the more so where an implicit argument between them is left out: the
    // sentence asks for a PART of the goal, `antt_syntax::shows`. The second was so before this decision)
    assert!(
        said[3].contains("`h1 x` in the goal `G2 0 (f2 h1 x)`"),
        "{}",
        said[3]
    );
    assert!(
        said[4].contains("`h1 x` in the goal `G2 0 (f3 h1 x)`"),
        "{}",
        said[4]
    );
}

/// Nothing is left out of a text that is cut at its cap, since the cut may have taken away the argument that tells. Then nothing is
/// left out of the text that it is held against either, nor of the two normal forms. (With the found side alone
/// written in full the refusal read "first differ where one has `(pd (pd …` (expected), right after `Big2`, and the other has
/// `{A = Tg 0} (pd …`", of an argument that the two types share; and said the same again "computed as far as they go".)
#[test]
fn where_one_side_of_a_refusal_is_cut_both_write_every_implicit_argument() {
    let low = "pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data Tg (n : ℕ) : Type 0 where
  tg : Tg n

pub pd : ℕ → ℕ
pd n = n

pub Big2 : {A : Type 0} (pad : ℕ) (x : A) (pad2 : ℕ) → Type 0
Big2 pad x pad2 = ℕ
"
    .to_string();
    let pad = |n: usize| format!("({}zero{})", "pd (".repeat(n), ")".repeat(n));
    // (five bytes to a `pd`: the expected type's text fits the cap of some 4,000 bytes, and the found type's does not)
    let app = format!(
        "from lib.Low use ℕ, zero, Tg, pd, Big2

e : (t0 : Tg zero) → ℕ
e t0 = let a : Big2 {} t0 {} = ? in let c : Big2 {} t0 {} = a in zero
",
        pad(240),
        pad(620),
        pad(240),
        pad(500)
    );
    let said = antt_terms::with_large_stack(move |stack| {
        use crate::session::{CheckOptions, MemoryModules, check_with};
        let mut low = MemoryModules([("lib.Low".to_string(), low)].into_iter().collect());
        let c = check_with(&app, "lib.App", &mut low, CheckOptions::on(stack));
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        let d = c.decls.iter().find(|d| d.name == "e").expect("e");
        let e = (d.errors.iter().find(|e| e.kind == EK::TypeMismatch)).expect("a mismatch");
        e.message.finding()
    });
    let head: String = said.chars().take(400).collect();
    assert!(said.contains(antt_text::print::CUT_MARKER), "{head}");
    assert!(
        said.contains("expected type `Big2 {A = Tg 0} (pd "),
        "{head}"
    );
    assert!(
        said.contains("this has type `Big2 {A = Tg 0} (pd "),
        "{head}"
    );
    assert!(!said.contains("has `{A = Tg 0}"), "{head}");
    assert!(!said.contains("computed as far as they go"), "{head}");
}

/// How a head's level arguments are printed: left out where the arguments of the application determine each of
/// them. Each printed type is then read again, and is the type that was printed: what is of the one is of the other.
#[test]
fn level_arguments_are_left_out_where_the_arguments_determine_them() {
    let decls = "
Eq {ℓ} : {A : Type ℓ} → A → A → Type ℓ
Eq {A = A} x y = A

Fam {ℓ κ} : (A : Type ℓ) → (A → Type κ) → Type (ℓ ⊔ κ)
Fam A P = (a : A) → P a

data Boxed {ℓ} (A : Type ℓ) : Type ℓ where
  boxed : A → Boxed A

record ULift {ℓ κ} (A : Type ℓ) : Type (ℓ ⊔ κ) where
  lower : A

Of {ℓ} : {A : Type ℓ} → Boxed A → Type ℓ
Of {A = A} b = A

Down {ℓ κ} : {A : Type ℓ} → ULift {ℓ, κ} A → Type ℓ
Down {A = A} u = A

Two {ℓ κ} : Type (ℓ ⊔ κ) → Type (ℓ ⊔ κ)
Two A = A

Takes : (Type 0 → Type 0) → Type 0
Takes F = ℕ

data Good {ℓ} (F : Type ℓ → Type ℓ) : Type 0 where
  good : Good F

Has {ℓ} : {A : Type ℓ} → A → Type 0
Has x = ℕ
";
    let cases = [
        // the argument is a type, or a family of types, and a type is at one level
        ("{ℓ}", "(A : Type ℓ) (x : A) → Eq x x", "A x", "Eq x x"),
        ("{ℓ}", "(A : Type ℓ) → Boxed A", "A", "Boxed A"),
        ("", "Fam ℕ (λ n. List ℕ)", "", "Fam ℕ (λ n. List ℕ)"),
        ("", "Eq {A = ℕ} zero zero", "", "Eq {A = ℕ} 0 0"),
        // the level stands in the type of an argument whose text fixes its type
        ("{ℓ}", "(A : Type ℓ) (b : Boxed A) → Of b", "A b", "Of b"),
        (
            "{ℓ κ}",
            "(A : Type ℓ) (u : ULift {ℓ, κ} A) → Down u",
            "A u",
            "Down u",
        ),
        // a record value has its type from where it stands: it is of `ULift {0, κ} ℕ` for every `κ`
        (
            "{κ}",
            "Down {0, κ} {A = ℕ} (record { lower = zero })",
            "",
            "Down {0, κ} {A = ℕ} record {lower = 0}",
        ),
        // only the result names `κ`
        ("{κ}", "ULift {0, κ} ℕ", "", "ULift {0, κ} ℕ"),
        // neither level stands bare
        (
            "{ℓ κ}",
            "(A : Type (ℓ ⊔ κ)) → Two {ℓ, κ} A",
            "A",
            "Two {ℓ, κ} A",
        ),
        // a head that is applied to nothing
        ("", "Takes (Boxed {0})", "", "Takes (Boxed {0})"),
        // a family whose text fixes its type
        ("{ℓ}", "(F : Type ℓ → Type ℓ) → Good F", "F", "Good F"),
        // a λ's binder has its type from where the λ stands: `λ X. X` is of `Type ℓ → Type ℓ` for every `ℓ`
        ("", "Good {1} (λ X. X)", "", "Good {1} (λ X. X)"),
        // so the λ tells `Good` no level. With that level written the text fixes the binder's type, and the binder tells in its turn
        ("", "Good {1} (λ X. Boxed X)", "", "Good {1} (λ X. Boxed X)"),
        (
            "",
            "Good {1} (λ X. (z : X) → Has z)",
            "",
            "Good {1} (λ X. (z : X) → Has z)",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} {levels} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = match ty.rsplit_once(" → ") {
            Some((telescope, result)) => (format!("{telescope} → "), result),
            None => (String::new(), *ty),
        };
        again += &format!(
            "\nback{k} {levels} : {telescope}{result} → {shown}\nback{k} {binders} it = it\n"
        );
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// A level is told also through a definition that unfolds everywhere, where it stands bare at a rigid place of the body:
/// `s : Set α`, with `Set α = α → hProp` and `hProp = (P : Type ℓ) × …`. Not through one that drops the level, one that is abstract,
/// or one in whose body the level stands under a function by cases. Each printed type is then read again, and is the type that was printed.
#[test]
fn a_level_is_told_through_a_definition_that_unfolds_everywhere() {
    let decls = "
abbrev hProp {ℓ} : Type (ℓ + 1)
hProp = (P : Type ℓ) × (P → P)

abbrev Set {κ ℓ} : Type κ → Type (κ ⊔ (ℓ + 1))
Set α = α → hProp {ℓ}

infix 50 ◌∈◌
abbrev ◌∈◌ {κ ℓ} : {α : Type κ} → α → Set {κ, ℓ} α → Type ℓ
a ∈ s = (s a).0

abbrev Keep {κ ℓ} : Type (κ + 1)
Keep = Type κ

InKeep {κ ℓ} : Keep {κ, ℓ} → Type 0
InKeep x = ℕ

InOne {κ} : Keep {κ, κ} → Type 0
InOne x = ℕ

Crossed {κ ℓ} : Keep {κ, ℓ} → Keep {ℓ, κ} → Type 0
Crossed x y = ℕ

abbrev Joined {κ ℓ} : Type ((κ ⊔ ℓ) + 1)
Joined = hProp {κ ⊔ ℓ}

InJoined {κ ℓ} : Joined {κ, ℓ} → Type 0
InJoined x = ℕ

abbrev Drops {ℓ} : Type 0 → Type 0
Drops A = A

InDrops {ℓ} : Drops {ℓ} ℕ → Type 0
InDrops x = ℕ

Shut {ℓ} : Type (ℓ + 1)
Shut = Type ℓ

InShut {ℓ} : Shut {ℓ} → Type 0
InShut x = ℕ

abbrev Pick {ℓ} : ℕ → Type (ℓ + 1)
Pick zero = Type ℓ
Pick (suc n) = Type ℓ

abbrev ByCases {ℓ} : ℕ → Type (ℓ + 1)
ByCases n = Pick {ℓ} n

InByCases {ℓ} : (n : ℕ) → ByCases {ℓ} n → Type 0
InByCases n x = ℕ
";
    let cases = [
        (
            "{κ ℓ}",
            "(α : Type κ) (a : α) (s : Set {κ, ℓ} α) → ◌∈◌ {κ, ℓ} a s",
            "α a s",
            "a ∈ s",
        ),
        // of two levels the shorthand keeps the first: that one is told, and the group stays for the other's sake
        (
            "{κ ℓ}",
            "(x : Keep {κ, ℓ}) → InKeep {κ, ℓ} x",
            "x",
            "InKeep {κ, ℓ} x",
        ),
        ("{κ}", "(x : Keep {κ, κ}) → InOne {κ} x", "x", "InOne x"),
        // two positions, each of which tells one of the two
        (
            "{κ ℓ}",
            "(x : Keep {κ, ℓ}) (y : Keep {ℓ, κ}) → Crossed {κ, ℓ} x y",
            "x y",
            "Crossed x y",
        ),
        // a link of the chain at which the level does not stand bare
        (
            "{κ ℓ}",
            "(x : Joined {κ, ℓ}) → InJoined {κ, ℓ} x",
            "x",
            "InJoined {κ, ℓ} x",
        ),
        // the shorthand itself: only its result names `ℓ`
        ("{κ ℓ}", "(α : Type κ) → Set {κ, ℓ} α", "α", "Set {κ, ℓ} α"),
        (
            "{ℓ}",
            "(x : Drops {ℓ} ℕ) → InDrops {ℓ} x",
            "x",
            "InDrops {ℓ} x",
        ),
        ("{ℓ}", "(x : Shut {ℓ}) → InShut {ℓ} x", "x", "InShut {ℓ} x"),
        (
            "{ℓ}",
            "(n : ℕ) (x : ByCases {ℓ} n) → InByCases {ℓ} n x",
            "n x",
            "InByCases {ℓ} n x",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} {levels} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            // (without what the goal computes to)
            .map(|k| goal(c, &format!("g{k}")).1)
            .map(|shown| {
                shown
                    .split("  (computed")
                    .next()
                    .expect("a first part")
                    .to_string()
            })
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        again += &format!(
            "\nback{k} {levels} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n"
        );
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// No level is told from under a face. Where the face never holds,
/// `ℕ → [ 0 = 1 ] → Type ℓ` is one type for every `ℓ`. The level is written under a face that can hold too: that is the rule's price.
#[test]
fn no_level_is_told_from_under_a_face() {
    let decls = "
f {ℓ} : (φ : 𝔽) → (ℕ → [ φ ] → Type ℓ) → Type (ℓ + 1)
f φ u = Type ℓ
";
    let cases = [
        ("(x : ℕ → [ 0 = 1 ] → [ ])", "x", "f {0} (0 = 1) x"),
        ("(x : ℕ → [ 0 = 1 ] → [ ])", "x", "f {1} (0 = 1) x"),
        ("(φ : 𝔽) (x : ℕ → [ φ ] → Type 0)", "φ x", "f {0} φ x"),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (telescope, binders, ty)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {telescope} → {ty}\ng{k} {binders} = ?\n");
    }
    with(&src, move |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for (k, (.., ty)) in cases.iter().enumerate() {
            let goal = goal(c, &format!("g{k}")).1;
            let stated = goal.split("  (computed").next().expect("a first part");
            assert_eq!(stated, *ty);
        }
    });
}

/// How a path applied to a dimension is printed: as one writes it, `p i`. Each printed type is then read
/// again, and is the type that was printed.
#[test]
fn a_path_applied_to_a_dimension_is_printed_as_one_writes_it() {
    let decls = "
abbrev Line : ℕ → ℕ → Type 0
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]

data On (n : ℕ) : Type 0 where
  on : On n

const : (a : ℕ) → Line a a
const a = λ i. a

abbrev Between : {a b : ℕ} → Line a b → Line a b → Type 0
Between {a = a} {b = b} p q = (i : 𝕀) → Line a b [ i = 0 ↦ p | i = 1 ↦ q ]

Over : (a b : ℕ) → (Line a b → Type 0) → Type 0
Over a b F = ℕ
";
    let cases = [
        // a variable of the context, a binder that the text shows with its type, a definition applied
        (
            "(a b : ℕ) (p : Line a b) (i : 𝕀) → On (p i)",
            "a b p i",
            "On (p i)",
            true,
        ),
        (
            "(a b : ℕ) (i : 𝕀) → (p : Line a b) → On (p i)",
            "a b i",
            "(p : Line a b) → On (p i)",
            true,
        ),
        (
            "(a : ℕ) (i : 𝕀) → On (const a i)",
            "a i",
            "On (const a i)",
            true,
        ),
        // a path between paths, applied twice
        (
            "(a : ℕ) (s : Between (const a) (const a)) (i j : 𝕀) → On (s i j)",
            "a s i j",
            "On (s i j)",
            true,
        ),
        // a λ's variable
        (
            "(a b : ℕ) (i : 𝕀) → Over a b (λ p. On (p i))",
            "a b i",
            "Over a b (λ p. On (p i))",
            true,
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (ty, binders, ..)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((ty, binders, expected, read), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        if *read {
            // (the first arrow ends the telescope that the clause binds)
            let (telescope, result) = ty.split_once(" → ").expect("a telescope");
            again += &format!(
                "\nback{k} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n"
            );
        }
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// Where a λ's binder counts as typed: where the λ stands in a place whose type the text fixes. The sign is `keep`'s
/// implicit argument: `keep (p i)` where the binder of `p` counts as typed, so that `p i` tells it, and `keep {A = ℕ} (p i)` where not. Each
/// printed type is then read again, and is the type that was printed. The rule holds in a goal's record alone: a refusal's two sides are
/// printed without it. (So is a term that `rw` looked for beside its goal: [`a_lambdas_variable_and_a_primed_variable_tell_nothing`].)
#[test]
fn a_lambda_that_stands_where_the_text_fixes_its_type_types_its_binder() {
    let decls = "
abbrev Line : ℕ → ℕ → Type 0
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Lines : ℕ → Type 0
Lines a = (i : 𝕀) → Line a a [ ]

data On (n : ℕ) : Type 0 where
  on : On n

data Ways (a b : ℕ) : Type 0 where
  w0 : Ways a b
  w1 : Line a b → Ways a b
  w2 : (ℕ → Line a b) → Ways a b → Ways a b

data Ring : Type 0 where
  pt : Ring
  around : (i : 𝕀) → Ring [ i = 0 ↦ pt | i = 1 ↦ pt ]

data Steps : ℕ → Type 0 where
  stop : Steps zero
  step : (n : ℕ) → Line n n → Steps n → Steps (suc n)

Over : (a b : ℕ) → (Line a b → Type 0) → Type 0
Over a b F = ℕ

Two : (a b : ℕ) → (Line a b → Line b a → Type 0) → Type 0
Two a b F = ℕ

Pairs : (a b : ℕ) → ((Line a b → Type 0) × (Line b a → Type 0)) → Type 0
Pairs a b F = ℕ

Any : {A : Type 0} → (A → Type 0) → A → Type 0
Any F x = ℕ

AnyFirst : {A : Type 0} → A → (A → Type 0) → Type 0
AnyFirst x F = ℕ

Dim : (a b : ℕ) → (𝕀 → Line a b → Type 0) → Type 0
Dim a b F = ℕ

record Fam (a b : ℕ) : Type 1 where
  fam : Line a b → Type 0

Fams : (a b : ℕ) → Fam a b → Type 0
Fams a b F = ℕ

keep : {A : Type 0} → A → A
keep x = x
";
    let cases = [
        // an explicit argument of a head whose text fixes its type; two binders
        (
            "(a b : ℕ) (i : 𝕀) → Over a b (λ p. On (keep (p i)))",
            "a b i",
            "Over a b (λ p. On (keep (p i)))",
        ),
        (
            "(a b : ℕ) (i : 𝕀) → Two a b (λ p q. Same (p i) (q i))",
            "a b i",
            "Two a b (λ p q. Same (p i) (q i))",
        ),
        // a component of a tuple in such a place
        (
            "(a b : ℕ) (i : 𝕀) → Pairs a b (λ p. On (keep (p i)), λ q. On (keep (q i)))",
            "a b i",
            "Pairs a b (λ p. On (keep (p i)), λ q. On (keep (q i)))",
        ),
        // under a dimension's λ in such a place; a field of a record value in such a place
        (
            "(a b : ℕ) → Dim a b (λ j p. On (keep (p j)))",
            "a b",
            "Dim a b (λ (j : 𝕀). λ p. On (keep (p j)))",
        ),
        (
            "(a b : ℕ) (i : 𝕀) → Fams a b (record { fam = λ p. On (keep (p i)) })",
            "a b i",
            "Fams a b record {fam = λ p. On (keep (p i))}",
        ),
        // the implicit argument that types the binder is told by an argument before the λ, or is written
        (
            "(a b : ℕ) (l : Line a b) (i : 𝕀) → AnyFirst l (λ p. On (keep (p i)))",
            "a b l i",
            "AnyFirst l (λ p. On (keep (p i)))",
        ),
        (
            "(a b : ℕ) (l : Line a b) (i : 𝕀) → Any (λ p. On (keep (p i))) l",
            "a b l i",
            "Any (λ p. On (keep (p i))) l",
        ),
        // an end of a type of paths whose base type the text fixes; a component of a tuple there
        (
            "(a b : ℕ) (i : 𝕀) → (j : 𝕀) → (Line a b → ℕ) [ j = 0 ↦ λ p. keep (p i) | j = 1 ↦ λ p. keep (p i) ]",
            "a b i",
            "Path (Line a b → ℕ) (λ p. keep (p i)) (λ p. keep (p i))",
        ),
        (
            "(a b : ℕ) (i : 𝕀) → (j : 𝕀) → ((Line a b → ℕ) × ℕ) [ j = 0 ↦ (λ p. keep (p i), a) | j = 1 ↦ (λ p. keep (p i), a) ]",
            "a b i",
            "Path ((Line a b → ℕ) × ℕ) (λ p. keep (p i), a) (λ p. keep (p i), a)",
        ),
        // a base type that mentions the dimension: each end is checked against it at that end
        (
            "(a : ℕ) (s : Lines a) (k : 𝕀) → (i : 𝕀) → (Line (s i k) a → ℕ) [ i = 0 ↦ λ p. keep (p k) | i = 1 ↦ λ p. keep (p k) ]",
            "a s k",
            "(i : 𝕀) → (Line (s i k) a → ℕ) [ i = 0 ↦ λ p. keep (p k) | i = 1 ↦ λ p. keep (p k) ]",
        ),
        // what a case of an `elim` binds, where the text fixes the types of the scrutinee and the motive; the λs with which a case's body begins,
        // also in a case that binds nothing; a λ deeper in a case
        (
            "(a b : ℕ) (v : Ways a b) (i : 𝕀) → On (elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep (p i) | w2 f (u → h) ↦ keep (f h i) ])",
            "a b v i",
            "On (elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep (p i) | w2 f (u → h) ↦ keep (f h i) ])",
        ),
        (
            "(a b : ℕ) (v : Ways a b) (i : 𝕀) → Over a b (elim v as (λ x. Line a b → Type 0) [ w0 ↦ λ q. On (keep (q i)) | w1 p ↦ λ q. On (keep (q i)) | w2 f u ↦ λ q. On (keep (q i)) ])",
            "a b v i",
            "Over a b (elim v as (λ x. Line a b → Type 0) [ w0 ↦ λ q. On (keep (q i)) | w1 p ↦ λ q. On (keep (q i)) | w2 f u ↦ λ q. On (keep (q i)) ])",
        ),
        (
            "(a b : ℕ) (v : Ways a b) (i : 𝕀) → elim v as (λ x. Type 0) [ w0 ↦ ℕ | w1 p ↦ Over (keep (p i)) b (λ q. On (keep (q i))) | w2 f u ↦ ℕ ]",
            "a b v i",
            "elim v as (λ x. Type 0) [ w0 ↦ ℕ | w1 p ↦ Over (keep (p i)) b (λ q. On (keep (q i))) | w2 f u ↦ ℕ ]",
        ),
        // a path constructor's case; an indexed family, whose field's type mentions an earlier field
        (
            "(a : ℕ) (r : Ring) (i : 𝕀) → Over a a (elim r as (λ x. Line a a → Type 0) [ pt ↦ λ q. On (keep (q i)) | around j ↦ λ q. On (keep (q i)) ])",
            "a r i",
            "Over a a (elim r as (λ x. Line a a → Type 0) [ pt ↦ λ q. On (keep (q i)) | around j ↦ λ q. On (keep (q i)) ])",
        ),
        (
            "(a : ℕ) (v : Steps a) (i : 𝕀) → On (elim v as (λ n x. ℕ) [ stop ↦ a | step n p u ↦ keep (p i) ])",
            "a v i",
            "On (elim v as (λ n x. ℕ) [ stop ↦ a | step n p u ↦ keep (p i) ])",
        ),
        // (not a λ's binder: a dimension that an extension type binds shows its type, so it may stand in the text of a path that is applied)
        (
            "(a : ℕ) (s : Lines a) → (i : 𝕀) → ((j : 𝕀) → On (keep (s i j)) [ ]) [ ]",
            "a s",
            "(i : 𝕀) → ((j : 𝕀) → On (keep (s i j)) [ ]) [ ]",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    // (the goal's normal form is printed as the goal is, so it reads the same, and is not said beside it)
    let whole = with(&src, |c| {
        let d = c.decls.iter().find(|d| d.name == "g0").expect("g0");
        d.goals[0].goal_text()
    });
    assert_eq!(whole, "Over a b (λ p. On (keep (p i)))");
    let mut again = format!("{PRE}{decls}");
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        // (the first arrow ends the telescope that the clause binds)
        let (telescope, result) = ty.split_once(" → ").expect("a telescope");
        again +=
            &format!("\nback{k} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n");
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
    // the two sides of a refusal are held against each other, and are printed without the rule; nor is anything said of what they compute
    // to, which is what they are
    let refused = format!(
        "{PRE}{decls}\nbad : (a : ℕ) (i : 𝕀) → Over a a (λ p. On (keep (p i))) → Over a a (λ p. On (suc (keep (p i))))\nbad a i x = x\n"
    );
    let said = with(&refused, |c| {
        let d = c.decls.iter().find(|d| d.name == "bad").expect("bad");
        d.errors[0].message.finding()
    });
    assert!(
        said.contains("`Over a a (λ p. On (suc (keep {A = ℕ} (p i))))`")
            && said.contains("`Over a a (λ p. On (keep {A = ℕ} (p i)))`")
            && !said.contains("computed as far as they go"),
        "{said}"
    );
}

/// What a case of an `elim` binds counts as typed only where the text fixes the motive and the type of the scrutinee.
/// Here the one or the other holds the variable of a λ that stands in a constructor's field, which is no such place: what
/// the case's variable would tell, `keep`'s implicit argument, stays written.
#[test]
fn a_case_types_its_binders_only_where_the_text_fixes_the_motive_and_the_scrutinees_type() {
    let src = format!(
        "{PRE}
abbrev Line : ℕ → ℕ → Type 0
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]

data Ways (a b : ℕ) : Type 0 where
  w0 : Ways a b
  w1 : Line a b → Ways a b

data Hold (a b : ℕ) : Type 0 where
  hold : (Ways a b → ℕ) → Hold a b

Held : (a b : ℕ) → Hold a b → Type 0
Held a b h = ℕ

keep : {{A : Type 0}} → A → A
keep x = x

g : (a b : ℕ) (i : 𝕀) → Held a b (hold (λ v. elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep (p i) ]))
g a b i = ?

abbrev Pick : (a b : ℕ) → Ways a b → Type 0
Pick a b z = ℕ

m : (a b : ℕ) (v : Ways a b) (i : 𝕀) → Held a b (hold (λ z. elim v as (λ x. Pick a b z) [ w0 ↦ a | w1 p ↦ keep (p i) ]))
m a b v i = ?
"
    );
    let shown = with(&src, |c| [goal(c, "g").1, goal(c, "m").1]);
    assert_eq!(
        shown[0],
        "Held a b (hold (λ v. elim v as (λ x. ℕ) [ w0 ↦ a | w1 p ↦ keep {A = ℕ} (p i) ]))"
    );
    // (the scrutinee is of the context; the motive mentions the λ's variable)
    assert_eq!(
        shown[1],
        "Held a b (hold (λ z. elim v as (λ x. Pick a b z) [ w0 ↦ a | w1 p ↦ keep {A = ℕ} (p i) ]))"
    );
}

/// A goal's normal form is said beside it only if something that the reader sees has unfolded. Here the type and its normal form differ in
/// an implicit argument that both leave out, `{A = Foo x}` and `{A = ℕ}`. `x` is the variable of a λ that stands in a constructor's
/// field, so its type is not fixed, and the λ after it types its binder in the normal form alone: the two texts differ
/// in `keep {A = ℕ} (p i)` and `keep (p i)`. The
/// control: an `abbrev` that is written is seen to unfold.
#[test]
fn a_normal_form_that_differs_only_in_what_is_left_out_is_not_said() {
    let src = format!(
        "{PRE}
abbrev Line : ℕ → ℕ → Type 0
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]

data On (n : ℕ) : Type 0 where
  on : On n

abbrev Foo : ℕ → Type 0
Foo n = ℕ

data Bx (A : Type 1) : Type 1 where
  bx : A → Bx A

Hb : Bx (ℕ → Type 0) → Type 1
Hb b = Type 0

Kw : {{A : Type 0}} → A → (Line zero zero → Type 0) → Type 0
Kw w f = ℕ

keep : {{A : Type 0}} → A → A
keep x = x

hidden : (w : ℕ) (i : 𝕀) → Hb (bx (λ x. Kw {{A = Foo x}} w (λ p. On (keep (p i)))))
hidden w i = ?

written : (w : ℕ) (i : 𝕀) → Hb (bx (λ x. Foo x))
written w i = ?
"
    );
    let [hidden, written] = with(&src, |c| {
        ["hidden", "written"].map(|name| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            d.goals[0].goal_text()
        })
    });
    assert_eq!(hidden, "Hb (bx (λ x. Kw w (λ p. On (keep {A = ℕ} (p i)))))");
    assert_eq!(
        written,
        "Hb (bx (λ x. Foo x))  (unfolded: Hb (bx (λ x. ℕ)))"
    );
}

/// `vproj` is printed as one writes it, `vproj r v e`, where the text of `v` fixes its type; and the equivalence of a `V` type stands where the
/// text fixes its type, so a λ in it types its binder. Each printed type is then read again, and is the type that
/// was printed.
#[test]
fn vproj_and_the_equivalence_of_a_v_type_are_printed_as_one_writes_them() {
    let decls = "
abbrev Pth : (A : Type 0) → A → A → Type 0
Pth A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

abbrev Fib : (A B : Type 0) (f : A → B) (b : B) → Type 0
Fib A B f b = (a : A) × Pth B (f a) b

abbrev Contr : (C : Type 0) → Type 0
Contr C = (c : C) × ((x : C) → Pth C x c)

abbrev Eqv : (A B : Type 0) → Type 0
Eqv A B = (f : A → B) × ((b : B) → Contr (Fib A B f b))

idf : {X : Type 0} → X → X
idf x = x

Is : (B : Type 0) → B → Type 0
Is B b = ℕ
";
    let cases = [
        (
            "(A B : Type 0) (e : Eqv A B) (i : 𝕀) (v : V i A B e)",
            "Is B (vproj i v e)",
            "A B e i v",
            "Is B (vproj i v e)",
        ),
        (
            "(A : Type 0) (c : (b : A) → Contr (Fib A A (λ a. idf a) b)) (i : 𝕀)",
            "V i A A (λ a. idf a, c) → ℕ",
            "A c i",
            "V i A A (λ a. idf a, c) → ℕ",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (telescope, result, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {telescope} → {result}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((telescope, result, binders, expected), shown)) in cases.iter().zip(&shown).enumerate()
    {
        assert_eq!(shown, expected, "{result}");
        again +=
            &format!("\nback{k} : {telescope} → ({result}) → {shown}\nback{k} {binders} it = it\n");
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// How a path constructor is printed: as one writes it, without the level arguments and the parameters of its data
/// type, which the type that is expected of it gives. Each printed type is then read again, and is the type that was printed.
#[test]
fn a_path_constructor_is_printed_as_one_writes_it() {
    let decls = "
data Glued {ℓ} (A : Type ℓ) (f : A → A) : Type ℓ where
  inj : A → Glued A f
  glue : (a : A) (i : 𝕀) → Glued A f [ i = 0 ↦ inj a | i = 1 ↦ inj (f a) ]

data At' {ℓ} {A : Type ℓ} {f : A → A} (x : Glued A f) : Type 0 where
  at' : At' x

data Circle : Type 0 where
  point : Circle
  round : (i : 𝕀) → Circle [ i = 0 ↦ point | i = 1 ↦ point ]

data Around (x : Circle) : Type 0 where
  around : Around x

data Ring {ℓ} : Type ℓ where
  spot : Ring
  ring : (i : 𝕀) → Ring [ i = 0 ↦ spot | i = 1 ↦ spot ]

data Along {ℓ} (x : Ring {ℓ}) : Type 0 where
  along : Along x
";
    let cases = [
        // (a constructor of a type with parameters tells nothing of them, so `At'`'s implicit arguments are written: they give `glue` its
        // parameters)
        (
            "{ℓ}",
            "(A : Type ℓ) (f : A → A) (a : A) (i : 𝕀) → At' {f = f} (glue a i)",
            "A f a i",
            "At' {A = A} {f = f} (glue a i)",
        ),
        ("", "(i : 𝕀) → Around (round i)", "i", "Around (round i)"),
        // (a level, no parameter: `Along {ℓ}` is written, as a constructor tells no level, and gives `ring` its level)
        (
            "{ℓ}",
            "(i : 𝕀) → Along {ℓ} (ring i)",
            "i",
            "Along {ℓ} (ring i)",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} {levels} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        again += &format!(
            "\nback{k} {levels} : {telescope} → {result} → {shown}\nback{k} {binders} it = it\n"
        );
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// So too where a parameter of its data type is not yet known.
/// The metavariable still stands in the print, in the implicit argument that gives the constructor its type. The
/// print is pasted at its own hole; so is one with another field, which must not fit. `gl`: so too where a level is not yet known.
#[test]
fn a_path_constructor_is_printed_as_one_writes_it_where_a_parameter_is_a_metavariable() {
    let text = |filling: &str| {
        format!(
            "{PRE}
data Glued {{ℓ}} (A : Type ℓ) (f : A → A) : Type ℓ where
  inj : A → Glued A f
  glue : (a : A) (i : 𝕀) → Glued A f [ i = 0 ↦ inj a | i = 1 ↦ inj (f a) ]

keep {{ℓ}} : {{A : Type ℓ}} {{f : A → A}} → Glued A f → ℕ
keep x = zero

Pk : ℕ → Type 0
Pk n = ℕ

lem {{ℓ}} : {{A : Type ℓ}} {{f : A → A}} (x : Glued A f) → Pk (keep x) → ℕ
lem x p = zero

g : (a : ℕ) (i : 𝕀) → ℕ
g a i = lem (glue a i) {filling}

data Ring {{ℓ}} : Type ℓ where
  spot : Ring
  loop : (i : 𝕀) → Ring [ i = 0 ↦ spot | i = 1 ↦ spot ]

keepL {{ℓ}} : Ring {{ℓ}} → ℕ
keepL x = zero

lemL {{ℓ}} : (x : Ring {{ℓ}}) → Pk (keepL x) → ℕ
lemL x p = zero

gl : (i : 𝕀) → ℕ
gl i = lemL (loop i) ?
"
        )
    };
    let shown = with(&text("?"), |c| {
        let stated = goal(c, "g").1;
        (stated.split("  (").next().expect("a first part")).to_string()
    });
    // (the blank stands twice in the term, in `{f = …}` and in the parameter that is not written, so it is bound once)
    assert_eq!(
        shown,
        "let b : ℕ → ℕ = ?1 a i in Pk (keep {A = ℕ} {f = b} (glue a i))"
    );
    // (so too where a LEVEL is open, as in the real prints: it was `loop {?ℓ0} i`)
    let open_level = with(&text("?"), |c| {
        let stated = goal(c, "gl").1;
        (stated.split("  (").next().expect("a first part")).to_string()
    });
    assert_eq!(open_level, "Pk (keepL {?ℓ0} (loop i))");
    let fits = |print: &str| {
        with(
            &text(&format!("{{! let hh : {print} = ?q in hh !}}")),
            |c| {
                let d = c.decls.iter().find(|d| d.name == "g").expect("g");
                let probes: Vec<_> = d.goals.iter().filter_map(|g| g.probe.clone()).collect();
                let [probe] = &probes[..] else {
                    panic!("one probe: {:?}", d.goals)
                };
                probe.fits
            },
        )
    };
    assert!(fits(&shown));
    assert!(!fits(&shown.replace("glue a i", "glue (suc a) i")));
}

/// So too inside the `mod _` block that declares its data type, where the block's variables are the first of the type's
/// parameters and the type has more of its own (it was a known fault: `gp f a i`). One whose spelling another data type of the
/// block shares is written behind its type's bare name (it was `lib.M.G.gp`, which is not read). Each printed
/// type is then read again in the block, and is the type that was printed.
#[test]
fn a_path_constructor_is_printed_as_one_writes_it_in_the_block_that_declares_it() {
    let block = "
mod _ (A : Type 0) where
  data G (f : A → A) : Type 0 where
    gi : A → G f
    gp : (a : A) (i : 𝕀) → G f [ i = 0 ↦ gi a | i = 1 ↦ gi (f a) ]

  data OnG {f : A → A} (x : G f) : Type 0 where
    onG : OnG x

  data L {ℓ} (f : A → A) : Type ℓ where
    li : A → L f
    lp : (a : A) (i : 𝕀) → L f [ i = 0 ↦ li a | i = 1 ↦ li (f a) ]

  data OnL {ℓ} {f : A → A} (x : L {ℓ} f) : Type 0 where
    onL : OnL x

  data S1 (f : A → A) : Type 0 where
    s0 : A → S1 f
    sp : (a : A) (i : 𝕀) → S1 f [ i = 0 ↦ s0 a | i = 1 ↦ s0 (f a) ]

  data S2 : Type 0 where
    t0 : S2
    sp : (i : 𝕀) → S2 [ i = 0 ↦ t0 | i = 1 ↦ t0 ]

  data OnS {f : A → A} (x : S1 f) : Type 0 where
    onS : OnS x
";
    let cases = [
        (
            "",
            "(f : A → A) (a : A) (i : 𝕀) → OnG {f = f} (gp a i)",
            "f a i",
            "OnG {f = f} (gp a i)",
        ),
        (
            "{ℓ}",
            "(f : A → A) (a : A) (i : 𝕀) → OnL {ℓ} {f = f} (lp a i)",
            "f a i",
            "OnL {ℓ} {f = f} (lp a i)",
        ),
        (
            "",
            "(f : A → A) (a : A) (i : 𝕀) → OnS {f = f} (sp a i)",
            "f a i",
            "OnS {f = f} (S1.sp a i)",
        ),
    ];
    let mut src = format!("{PRE}{block}");
    for (k, (levels, ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\n  g{k} {levels} : {ty}\n  g{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{block}");
    for (k, ((levels, ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        again += &format!(
            "\n  back{k} {levels} : {telescope} → {result} → {shown}\n  back{k} {binders} it = it\n"
        );
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
    // (under a variable spelled like the type, the type's bare name is not what stands before the constructor's)
    let hidden = format!(
        "{PRE}{block}\n  g : (S1 : ℕ) (f : A → A) (a : A) (i : 𝕀) → OnS {{f = f}} (sp a i)\n  g S1 f a i = ?\n"
    );
    let shown = with(&hidden, |c| goal(c, "g").1);
    assert!(
        shown.contains(".S1.sp a i") && !shown.contains("(S1.sp"),
        "{shown}"
    );
    // (One that shares its spelling with nobody, under a variable spelled like ITSELF, goes behind its type too; it was printed whole,
    // which is not read. What is printed is what the signature writes.)
    let own = format!(
        "{PRE}{block}\n  g : (gp : ℕ) (f : A → A) (a : A) (i : 𝕀) → OnG {{f = f}} (G.gp a i)\n  g = λ gp f a i. ?\n"
    );
    assert_eq!(with(&own, |c| goal(c, "g").1), "OnG {f = f} (G.gp a i)");
}

/// How an abstraction over dimensions is printed: as one writes it, `λ i. t`. Each printed type is then read
/// again, and is the type that was printed.
#[test]
fn an_abstraction_over_dimensions_is_printed_as_one_writes_it() {
    let decls = "
abbrev Line : ℕ → ℕ → Type 0
Line a b = (i : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ b ]

data OnLine {a b : ℕ} (p : Line a b) : Type 0 where
  onLine : OnLine p

abbrev Square : ℕ → Type 0
Square a = (i j : 𝕀) → ℕ [ i = 0 ↦ a | i = 1 ↦ a | j = 0 ↦ a | j = 1 ↦ a ]

data OnSquare {a : ℕ} (s : Square a) : Type 0 where
  onSquare : OnSquare s

OnFun : (𝕀 → ℕ) → Type 0
OnFun f = ℕ

data OnFamily {a : ℕ} (p : (i : 𝕀) → (ℕ → ℕ) [ i = 0 ↦ λ x. a | i = 1 ↦ λ x. a ]) : Type 0 where
  onFamily : OnFamily p

data OnLines {a : ℕ} (f : ℕ → Line a a) : Type 0 where
  onLines : OnLines f
";
    let cases = [
        // (a λ shows no type, so `{a = a} {b = a}` stay; `OnLine`'s type makes it a λ over a dimension)
        (
            "(a : ℕ) → OnLine {a = a} {b = a} (λ i. a)",
            "a",
            "OnLine {a = a} {b = a} (λ i. a)",
        ),
        (
            "(a : ℕ) → OnSquare {a = a} (λ i j. a)",
            "a",
            "OnSquare {a = a} (λ i j. a)",
        ),
        // a body that uses the dimension
        (
            "(a b : ℕ) (p : Line a b) → OnLine (λ i. p i)",
            "a b p",
            "OnLine {a = a} {b = b} (λ i. p i)",
        ),
        // a path of functions, and a function into paths
        (
            "(a : ℕ) → OnFamily {a = a} (λ i x. a)",
            "a",
            "OnFamily {a = a} (λ i. λ x. a)",
        ),
        (
            "(a : ℕ) → OnLines {a = a} (λ x i. a)",
            "a",
            "OnLines {a = a} (λ x. λ i. a)",
        ),
        // a function of `𝕀` shows its binder's type
        ("(a : ℕ) → OnFun (λ i. a)", "a", "OnFun (λ (i : 𝕀). a)"),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = ty.split_once(" → ").expect("a telescope");
        again +=
            &format!("\nback{k} : {telescope} → {result} → {shown}\nback{k} {binders} it = it\n");
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// A variable that stands only in what is not written needs no name. The clauses below do not name the implicit
/// `A`, so its name does not say which variable it is. Where it stands only in what is left out, levels and a path's ends are still
/// left out. Each printed type is then read again, and is the type that was printed.
#[test]
fn a_variable_that_stands_only_in_what_is_not_written_needs_no_name() {
    let decls = "
abbrev Ln {ℓ} : {A : Type ℓ} → A → A → Type ℓ
Ln {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

still {ℓ} : {A : Type ℓ} (a : A) → Ln a a
still a = λ i. a

Here {ℓ} : {A : Type ℓ} → A → Type ℓ
Here {A = A} x = A

data Holds {ℓ} (X : Type ℓ) : Type ℓ where
  holds : Holds X
";
    let cases = [
        // a head's level: `Here {A = A} a` tells it
        (
            "{A : Type ℓ} (a : A) → Holds (Here a)",
            "a",
            "Holds (Here a)",
        ),
        // where the variable is written, it tells: in a goal's record its line shows its type
        ("{A : Type ℓ} (a : A) → Holds A", "a", "Holds A"),
        // a path's application: `still {A = A} a`. (It tells `Here`'s `A` in its turn.)
        (
            "{A : Type ℓ} (a : A) (i : 𝕀) → Holds (Here (still a i))",
            "a i",
            "Holds (Here (still a i))",
        ),
        // a dimension that a λ binds, in the head of a second application
        (
            "{A : Type ℓ} (a : A) (s : Ln (still a) (still a)) → Holds (Ln {A = Ln a a} (λ j. s j j) (still a))",
            "a s",
            "Holds (Ln (λ j. s j j) (still a))",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} {{ℓ}} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        again += &format!(
            "\nback{k} {{ℓ}} : {telescope} → {result} → {shown}\nback{k} {binders} it = it\n"
        );
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// A function of dimensions tells what its body tells, at a position that is declared to take one, and so does a path applied to
/// dimensions. Each printed type is then read again, and is the type that was printed.
#[test]
fn a_function_of_dimensions_tells_what_its_body_tells() {
    let decls = "
abbrev Ln {ℓ} : {A : Type ℓ} → A → A → Type ℓ
Ln {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

stay {ℓ} : {A : Type ℓ} (L : 𝕀 → A) → Ln (L 0) (L 0)
stay L = λ i. L 0

Over {ℓ} : (A : 𝕀 → Type ℓ) → A 0 → Type ℓ
Over A a = A 0

Here {ℓ} : {A : Type ℓ} → A → Type ℓ
Here {A = A} x = A

data Holds {ℓ} (X : Type ℓ) : Type ℓ where
  holds : Holds X
";
    let cases = [
        // the body is a path applied to the dimension: it tells `A`, and so the level; the whole is then `p i` too
        (
            "{A : Type ℓ} {x y : A} (p : Ln x y) (j : 𝕀) → Holds (Here (stay (λ k. p k) j))",
            "p j",
            "Holds (Here (stay (λ (k : 𝕀). p k) j))",
        ),
        // the body is an application of a variable
        (
            "{A B : Type ℓ} (f : A → B) (L : 𝕀 → A) (j : 𝕀) → Holds (Here (stay (λ k. f (L k)) j))",
            "f L j",
            "Holds (Here (stay (λ (k : 𝕀). f (L k)) j))",
        ),
        // a line of types tells its level
        (
            "(B : ℕ → Type ℓ) (b : B zero) → Holds (Over (λ k. B zero) b)",
            "B b",
            "Holds (Over (λ (k : 𝕀). B 0) b)",
        ),
        // a body that antt only checks tells nothing: `A` is written
        (
            "(j : 𝕀) → Holds (Here (stay (λ k. zero) j))",
            "j",
            "Holds (Here (stay {A = ℕ} (λ (k : 𝕀). 0) j))",
        ),
        // one whose head the clause does not name does, in a goal's record, which lists it (it was
        // `Holds {ℓ} (Here (stay {ℓ} {A = A} (λ (k : 𝕀). x) @ j ⟨x, x⟩))`)
        (
            "{A : Type ℓ} {x : A} (p : Ln x x) (j : 𝕀) → Holds (Here (stay (λ k. x) j))",
            "p j",
            "Holds (Here (stay (λ (k : 𝕀). x) j))",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} {{ℓ}} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = ty.rsplit_once(" → ").expect("a telescope");
        again += &format!(
            "\nback{k} {{ℓ}} : {telescope} → {result} → {shown}\nback{k} {binders} it = it\n"
        );
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// A field of a value that an `open` line opened is printed by the name that the line gave it, and in operator form if that name is
/// an operator with a fixity, case by case. Each printed type is then read again where it was printed, and is
/// the type that was printed.
#[test]
fn a_field_of_an_opened_value_is_printed_by_the_name_that_the_open_line_gave_it() {
    let head = "
record Mag (M : Type 0) : Type 0 where
  mul : M → M → M
  one : M

record Two (M : Type 0) : Type 0 where
  left : Mag M
  right : Mag M

nat : Mag ℕ
nat = record { mul = λ a b. a; one = zero }

flip : {M : Type 0} → Mag M → Mag M
flip m = record { mul = λ a b. m.mul b a; one = m.one }

open nat use one as 𝟘

mod _ (M : Type 0) (𝓜 : Mag M) (𝓣 : Two M) where
  early : (a : M) → Same (𝓜.mul a 𝓜.one) a
  early a = ?

  both : Mag M
  both = 𝓣.right

  open 𝓜 use mul as ◌*◌, one as 𝟙
  open 𝓣.left use mul as ◌⋆◌, one
  open both use mul as ◌∙◌
  open flip 𝓜 use mul as ◌▹◌
  infixl 7 ◌*◌
  infixl 7 ◌∙◌
  infixl 7 ◌▹◌
";
    let cases = [
        // an operator with a fixity, and a plain name
        ("(a : M) → Same (a * 𝟙) a", "a", "Same (a * 𝟙) a"),
        // written as projections, they are printed by the names all the same
        (
            "(a : M) → Same (𝓜.mul (𝓜.mul a a) 𝓜.one) a",
            "a",
            "Same (a * a * 𝟙) a",
        ),
        // a value with a projection; an operator with no fixity is prefix
        ("(a : M) → Same (◌⋆◌ a one) a", "a", "Same (◌⋆◌ a one) a"),
        // a definition of the block, and a term, which antt admits under a name that no text can write
        (
            "(a : M) → Same (a ∙ a) (a ▹ a)",
            "a",
            "Same (a ∙ a) (a ▹ a)",
        ),
        // too few arguments
        (
            "(a : M) → Same (◌*◌ a) (◌*◌ a)",
            "a",
            "Same (◌*◌ a) (◌*◌ a)",
        ),
        // an `open` line of the top level
        ("Same 𝟘 𝟘", "", "Same 𝟘 𝟘"),
        // another value's fields
        (
            "(a : M) → Same (𝓣.right.mul a a) 𝓣.right.one",
            "a",
            "Same (𝓣.right.mul a a) 𝓣.right.one",
        ),
        (
            "(𝓝 : Mag M) (a : M) → Same (𝓝.mul a a) 𝓝.one",
            "𝓝 a",
            "Same (𝓝.mul a a) 𝓝.one",
        ),
        // a variable of the name's spelling hides it; the other name is still written
        ("(a : M) → Same (a * 𝟙) a", "𝟙", "Same (𝟙 * 𝓜.one) 𝟙"),
        // so does a binder of the text
        (
            "Same {A = M → M} (λ x. x * 𝟙) (λ x. x)",
            "",
            "Same {A = M → M} (λ x. x * 𝟙) (λ x. x)",
        ),
        // a variable that hides the opened VALUE's name hides no opened name. (That value's head is then a variable that the reader
        // cannot write. The goal's record lists it, so what is projected from it tells `A` all the same.)
        ("(a : M) → Same (a * 𝟙) a", "𝓜", "Same (𝓜 * 𝟙) 𝓜"),
    ];
    let mut src = format!("{PRE}{head}");
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\n  g{k} : {ty}\n  g{k} {binders} = ?\n");
    }
    // (a `let`'s value is printed under the variables that stand before it, for a reader who has them all in view)
    src += "\n  kept : M → M → ℕ\n  kept = λ a. let y : M = 𝟙 in λ 𝟙. ?\n";
    src += "\nlate : (M : Type 0) (𝓜 : Mag M) (a : M) → Same (𝓜.mul a 𝓜.one) a\nlate M 𝓜 a = ?\n";
    // (a name that equals a name part of an operator is read as the part)
    src += "\ninfixl 5 ◌then◌\n◌then◌ : ℕ → ℕ → ℕ\na then b = a\n";
    src += "\nmod _ (𝓝 : Mag ℕ) where\n  open 𝓝 use one as then\n\n  part : Same 𝓝.one 𝓝.one\n  part = ?\n";
    let shown = with(&src, move |c| {
        let of = |name: &str| goal(c, name).1;
        // above the line, and below the block, the names are not in force
        assert_eq!(of("early"), "Same (𝓜.mul a 𝓜.one) a");
        assert_eq!(of("late"), "Same (𝓜.mul a 𝓜.one) a");
        assert_eq!(of("part"), "Same 𝓝.one 𝓝.one");
        let kept = goal(c, "kept").0;
        assert!(kept.contains("𝓜.one"), "{kept}");
        (0..cases.len())
            .map(|k| of(&format!("g{k}")))
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{head}").replace("early a = ?", "early a = early a");
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        // (where the clause names a variable otherwise than the signature does, the text is none for a signature)
        if ["𝟙", "𝓜"].contains(binders) {
            continue;
        }
        let (telescope, result) = match ty.rsplit_once(" → ") {
            Some((telescope, result)) if telescope.starts_with('(') => {
                (format!("{telescope} → "), result)
            }
            _ => (String::new(), *ty),
        };
        again +=
            &format!("\n  back{k} : {telescope}{result} → {shown}\n  back{k} {binders} it = it\n");
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in c.decls.iter().filter(|d| d.name.starts_with("back")) {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// A binder that no text names, whose hint is a name part of an operator that an `open` line brought, is primed, as one is whose hint is
/// such a name itself: `*` would be read as the part of `◌*◌`. The field is then printed in operator form.
#[test]
fn a_hint_that_is_a_part_of_an_opened_operator_is_primed() {
    let src = format!(
        "{PRE}
record Mag (A : Type 0) : Type 0 where
  mul : A → A → A
  one : A

abbrev Fam : {{A : Type 0}} → Mag A → Type 0
Fam {{A = A}} M = (* : A) → Same * (M.mul M.one M.one)

mod _ (M : Mag ℕ) where
  open M use mul as ◌*◌
  infixl 7 ◌*◌

  hinted : Fam M
  hinted = λ _. ?

  named : Fam M
  named = λ x. ?
"
    );
    with(&src, |c| {
        let (context, shown) = goal(c, "hinted");
        // (`A` is left out: the record lists the variable with its type, though the reader cannot write it)
        assert_eq!(shown, "Same *' (M.one * M.one)", "{context}");
        assert!(context.contains("*' : ℕ  (not in scope)"), "{context}");
        assert_eq!(goal(c, "named").1, "Same x (M.one * M.one)");
    });
}

/// A message that mentions an implicit binder in braces keeps the brace from a `-` or a `!` at either end of the name: `{-` would open a comment
/// and `{!` a probe in the file of a reader who copies it (`names::braces`).
#[test]
fn a_mention_in_braces_is_kept_from_a_dash() {
    let src = format!(
        "{PRE}
empty : {{ -A : Type 0}} → List -A
empty = []

absent : List ℕ
absent = empty {{ -B = ℕ}}

by-clauses : {{ -A : Type 0}} → List -A → ℕ
by-clauses {{ -B = T}} [] = zero
by-clauses {{ -B = T}} (cons x xs) = zero
"
    );
    with(&src, |c| {
        let said = |name: &str| {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            d.errors.first().expect("an error").message.finding()
        };
        assert!(
            said("absent").starts_with("`{ -B = …}`: no implicit argument `-B` is expected here"),
            "{}",
            said("absent")
        );
        // (of a pattern on the left of a clause)
        assert!(
            said("by-clauses")
                .starts_with("`{ -B}`: the signature has no implicit `-B` at this position"),
            "{}",
            said("by-clauses")
        );
    });
}

/// A constructor whose spelling another data type shares is printed by its own name. A binder of that spelling
/// is given another name, so it does not hide it. Where no type is expected it stays behind its type. The printed types are then read again.
#[test]
fn a_constructor_whose_spelling_is_shared_is_printed_by_its_own_name() {
    let decls = "
data N₁ : Type 0 where
  low : N₁

data N₂ : Type 0 where
  low : N₂

data Q₁ (n : N₁) : Type 0 where
  q₁ : Q₁ n
";
    let src = format!(
        "{PRE}{decls}
g0 : Q₁ low
g0 = ?

abbrev kept : N₁
kept = low

abbrev hidden : ℕ → N₁
hidden = λ low. kept

matched : Q₁ (elim N₁.low as (λ x. N₁) [ low ↦ low ])
matched = q₁
"
    );
    let (shown, hidden, matched) = with(&src, |c| {
        (
            goal(c, "g0").1,
            c.normal_form("hidden").expect("a normal form"),
            (c.type_of("matched", antt_terms::StackBudget::UNLIMITED)).expect("admitted"),
        )
    });
    assert_eq!(matched, "Q₁ (elim N₁.low as (λ x. N₁) [ N₁.low ↦ low ])");
    assert_eq!(shown, "Q₁ low");
    assert_eq!(hidden, "λ low'. low");
    let again = format!(
        "{PRE}{decls}\nback : Q₁ low → {shown}\nback it = it\n\nback' : {matched}\nback' = q₁\n"
    );
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// How the extension type, a system, a partial element's type and a subtype are printed: as one writes them. Each
/// printed type is then read again, and is the type that was printed.
#[test]
fn the_cubical_types_are_printed_as_one_writes_them() {
    let cases = [
        (
            "(a : ℕ) → (i : 𝕀) → ℕ [ i = 0 ↦ a ]",
            "(i : 𝕀) → ℕ [ i = 0 ↦ a ]",
        ),
        (
            "(a : ℕ) → (i j : 𝕀) → ℕ [ i = 0 ↦ a | j = 1 ↦ a ]",
            "(i j : 𝕀) → ℕ [ i = 0 ↦ a | j = 1 ↦ a ]",
        ),
        ("(a : ℕ) → (i : 𝕀) → ℕ [ ]", "(i : 𝕀) → ℕ [ ]"),
        // a function type in it, and it in a function type
        (
            "(a : ℕ) → (i : 𝕀) → (ℕ → ℕ) [ i = 0 ↦ λ x. a ]",
            "(i : 𝕀) → (ℕ → ℕ) [ i = 0 ↦ λ x. a ]",
        ),
        (
            "(a : ℕ) → ((i : 𝕀) → ℕ [ i = 0 ↦ a ]) → ℕ",
            "((i : 𝕀) → ℕ [ i = 0 ↦ a ]) → ℕ",
        ),
        // a function of `𝕀` into the extension type is not the extension type of two dimensions
        (
            "(a : ℕ) → (j : 𝕀) → (i : 𝕀) → ℕ [ i = 0 ↦ a ]",
            "𝕀 → (i : 𝕀) → ℕ [ i = 0 ↦ a ]",
        ),
        // nor is a function of `𝕀` into a subtype the extension type
        (
            "(a : ℕ) → (i : 𝕀) → (ℕ [ i = 0 ↦ a ])",
            "(i : 𝕀) → (ℕ [ i = 0 ↦ a ])",
        ),
        (
            "(a : ℕ) → (i j : 𝕀) → (ℕ [ i = 0 ↦ a | j = 0 ↦ a ]) → ℕ",
            "(i : 𝕀) → (j : 𝕀) → (ℕ [ i = 0 ↦ a | j = 0 ↦ a ]) → ℕ",
        ),
        (
            "(a : ℕ) → (φ : 𝔽) → ([ φ ] → ℕ) → ℕ",
            "(φ : 𝔽) → ([ φ ] → ℕ) → ℕ",
        ),
        // three faces
        (
            "(a : ℕ) → (i j : 𝕀) → (ℕ [ i = 0 ↦ a | j = 0 ↦ a | j = 1 ↦ a ]) → ℕ",
            "(i : 𝕀) → (j : 𝕀) → (ℕ [ i = 0 ↦ a | j = 0 ↦ a | j = 1 ↦ a ]) → ℕ",
        ),
        // the true cofibration and the false one, which the kernel makes of these
        (
            "(a : ℕ) → ([ ∀ i. 0 = 0 ] → ℕ) → (ℕ [ ∀ i. 0 = 0 ↦ a ]) → ℕ",
            "([ 0 = 0 ] → ℕ) → (ℕ [ 0 = 0 ↦ a ]) → ℕ",
        ),
        (
            "(a : ℕ) → (F : 𝔽 → Type 0) → F (∀ i. 0 = 1) → F (∀ i. 0 = 0)",
            "(F : 𝔽 → Type 0) → F (0 = 1) → F (0 = 0)",
        ),
    ];
    let mut src = PRE.to_string();
    for (k, (ty, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {ty}\ng{k} a = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = PRE.to_string();
    for (k, ((ty, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let result = ty.strip_prefix("(a : ℕ) → ").expect("the first binder");
        again += &format!("\nback{k} : (a : ℕ) → ({result}) → {shown}\nback{k} a it = it\n");
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// An application of an operator is printed in operator form, case by case. Each printed type is then read
/// again, and is the type that was printed.
#[test]
fn an_application_of_an_operator_is_printed_in_operator_form() {
    let decls = "
infixl 6 ◌+◌
◌+◌ : ℕ → ℕ → ℕ
m + n = m

infix 4 ◌≈◌
◌≈◌ : {A : Type 0} → A → A → Type 0
x ≈ y = ℕ

infixr 5 ◌∷◌
data Vec : Type 0 where
  nil : Vec
  ◌∷◌ : ℕ → Vec → Vec

infix 3 if◌then◌else◌
if◌then◌else◌ : ℕ → ℕ → ℕ → ℕ
if a then b else c = b

infix 8 ¬◌
¬◌ : Type 0 → Type 0
¬ A = A

⟦◌⟧ : ℕ → Type 0
⟦ n ⟧ = ℕ

◌⊕◌ : ℕ → ℕ → ℕ
◌⊕◌ m n = m

abbrev Fn : Type 0
Fn = ℕ → ℕ

infixl 6 ◌∘◌
◌∘◌ : Fn → Fn → ℕ → ℕ
◌∘◌ f g x = f (g x)
";
    let cases = [
        // an operand that is in operator form stands bare where it is read back as that operand: between two parts of the name; and
        // at either end if it binds tighter, or as tightly on the side to which both associate
        (
            "(m n : ℕ) → (m + suc n) ≈ suc (m + n)",
            "m n",
            "m + suc n ≈ suc (m + n)",
        ),
        ("(m n k : ℕ) → (m + n + k) ≈ m", "m n k", "m + n + k ≈ m"),
        (
            "(m n k : ℕ) → (m + (n + k)) ≈ m",
            "m n k",
            "m + (n + k) ≈ m",
        ),
        // the whole stands in parentheses, except where it is all that stands between two delimiters, or beside a `×`, which is read
        // as an operator of level 2
        // (or before an arrow, which binds looser than every operator)
        ("(m : ℕ) → (m ≈ m) → m ≈ m", "m", "m ≈ m → m ≈ m"),
        (
            "(m : ℕ) → (p : m ≈ m) → (m ≈ m) × (m ≈ m)",
            "m",
            "m ≈ m → m ≈ m × m ≈ m",
        ),
        // a constructor; three parts; a prefix operator; a closed one, which needs no fixity
        ("(m : ℕ) (v : Vec) → (m ∷ v) ≈ v", "m v", "m ∷ v ≈ v"),
        (
            "(a b : ℕ) → (if a then b + a else b) ≈ b",
            "a b",
            "(if a then b + a else b) ≈ b",
        ),
        ("(m : ℕ) → ¬ (m ≈ m)", "m", "¬ (m ≈ m)"),
        ("(m : ℕ) → ¬ ⟦ m + m ⟧", "m", "¬ ⟦ m + m ⟧"),
        // prefix: no fixity is in scope; an implicit argument is written; too few arguments, or too many
        ("(m : ℕ) → ◌⊕◌ m m ≈ m", "m", "◌⊕◌ m m ≈ m"),
        ("zero ≈ zero", "", "◌≈◌ {A = ℕ} 0 0"),
        ("(m : ℕ) → ◌+◌ m ≈ ◌+◌ m", "m", "◌+◌ m ≈ ◌+◌ m"),
        ("(f : Fn) (m : ℕ) → (f ∘ f) m ≈ m", "f m", "◌∘◌ f f m ≈ m"),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        // (what the clause binds is the telescope in front, if there is one)
        let (telescope, result) = match binders.is_empty() {
            true => (String::new(), *ty),
            false => {
                let (front, rest) = ty.split_once(" → ").expect("a telescope");
                (format!("{front} → "), rest)
            }
        };
        again +=
            &format!("\nback{k} : {telescope}({result}) → {shown}\nback{k} {binders} it = it\n");
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// A parameter of a `mod _` block that is an operator is printed in operator form inside the block, if the block has a fixity line for it
/// or it needs none, and so is a definition of the block for which the block has one. Case by case; each printed type is then read again in the same block, and is
/// the type that was printed.
#[test]
fn a_blocks_parameter_that_is_an_operator_is_printed_in_operator_form() {
    let head = "
mod _ (A : Type 0) (◌≤◌ : A → A → Type 0) (◌⊔◌ : A → A → A) (⌊◌⌋ : A → A) (◌⊗◌ : A → A → A) (◌≤'◌ ◌≤''◌ : A → A → Type 0) where
  infix 50 ◌≤◌ ◌≤'◌
  infixl 60 ◌⊔◌

  infix 40 ◌⊢◌
  abbrev ◌⊢◌ : A → A → Type 0
  a ⊢ b = a ≤ b

  ◌⊩◌ : A → A → Type 0
  ◌⊩◌ a b = a ≤ b
";
    // (the telescope, which the clause binds; the result; the clause's binders; the goal)
    let cases = [
        ("(a b : A)", "a ≤ b", "a b", "a ≤ b"),
        // (fixities decide the parentheses, as for any operator)
        (
            "(a b c : A)",
            "(a ⊔ b ⊔ c) ≤ (a ⊔ (b ⊔ c))",
            "a b c",
            "a ⊔ b ⊔ c ≤ a ⊔ (b ⊔ c)",
        ),
        ("(a b : A)", "a ≤ b → b ≤ a", "a b", "a ≤ b → b ≤ a"),
        // a closed one needs no fixity
        ("(a : A)", "⌊ a ⊔ a ⌋ ≤ a", "a", "⌊ a ⊔ a ⌋ ≤ a"),
        // prefix: the block has no fixity line for it; too few arguments; another with no fixity line
        ("(a : A)", "◌⊗◌ a a ≤ a", "a", "◌⊗◌ a a ≤ a"),
        (
            "(a : A) (P : (A → Type 0) → Type 0)",
            "P (◌≤◌ a)",
            "a P",
            "P (◌≤◌ a)",
        ),
        ("(a : A)", "◌≤''◌ a a", "a", "◌≤''◌ a a"),
        // another parameter with a fixity line of its own
        ("(a : A)", "a ≤' a", "a", "a ≤' a"),
        // a definition of the block for which the block has a fixity line; prefix: one for which it has none
        ("(a b : A)", "(a ⊔ b) ⊢ a", "a b", "a ⊔ b ⊢ a"),
        ("(a : A)", "◌⊩◌ a a", "a", "◌⊩◌ a a"),
        // prefix: a nearer binder takes the spelling, and has no fixity
        (
            "(a : A) (◌≤◌ : A → A → Type 0)",
            "◌≤◌ a a",
            "a ◌≤◌",
            "◌≤◌ a a",
        ),
    ];
    let mut src = format!("{PRE}{head}");
    for (k, (telescope, result, binders, _)) in cases.iter().enumerate() {
        src += &format!("\n  g{k} : {telescope} → {result}\n  g{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{head}");
    for (k, ((telescope, result, binders, expected), shown)) in cases.iter().zip(&shown).enumerate()
    {
        assert_eq!(shown, expected, "{result}");
        again += &format!(
            "\n  back{k} : {telescope} → ({result}) → {shown}\n  back{k} {binders} it = it\n"
        );
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// The same where the blocks are less plain. A top-level operator of the parameter's spelling is hidden in the block. An unnamed parameter, an implicit
/// one and a dimension stand before the operator, so that it is not the block's first variable. The place lies in a block within the block.
#[test]
fn a_blocks_parameter_is_found_among_the_variables_of_all_the_blocks_around() {
    let src = format!(
        "{PRE}
infix 30 ◌≤◌
◌≤◌ : ℕ → ℕ → Type 0
m ≤ n = ℕ

top : (m : ℕ) → m ≤ m
top m = ?

mod _ (_ : ℕ) {{A : Type 0}} (i : 𝕀) (◌≤◌ : A → A → Type 0) where
  infix 50 ◌≤◌

  outer : (a : A) → a ≤ a
  outer a = ?

  mod _ (◌⊔◌ : A → A → A) where
    infixl 60 ◌⊔◌

    inner : (a b : A) → (a ⊔ b) ≤ a
    inner a b = ?
"
    );
    with(&src, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for (name, shown) in [("top", "m ≤ m"), ("outer", "a ≤ a"), ("inner", "a ⊔ b ≤ a")]
        {
            assert_eq!(goal(c, name).1, shown, "{name}");
        }
    });
}

/// So too where an `open` line above the block brings the parameter's spelling. A group in the block then counts as one that binds a spelling which
/// was brought, by which mark an opened FIELD is written as the projection; the parameter is written by its own name whatever that mark says.
#[test]
fn a_blocks_parameter_of_a_spelling_that_an_open_line_brings_is_in_operator_form_too() {
    let src = format!(
        "{PRE}
record Ord : Type 1 where
  le : ℕ → ℕ → Type 0

mod _ (𝓞 : Ord) where
  open 𝓞 use le as ◌≤◌
  infix 30 ◌≤◌

  field : (m : ℕ) → m ≤ m
  field m = ?

  mod _ (A : Type 0) (◌≤◌ : A → A → Type 0) where
    infix 50 ◌≤◌

    parameter : (a : A) → a ≤ a
    parameter a = ?
"
    );
    with(&src, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for (name, shown) in [("field", "m ≤ m"), ("parameter", "a ≤ a")] {
            assert_eq!(goal(c, name).1, shown, "{name}");
        }
    });
}

/// A constructor tells its type if its data type has no parameter, no level parameter and no index: an implicit
/// argument that it determines is left out, and an operator then stands in its places. A closed number does not, since it is printed as a
/// numeral, which waits to be told; nor does a constructor of any other data type. Each printed type is then read again, and is the type that was printed.
#[test]
fn a_constructor_of_a_type_without_parameters_levels_or_indices_tells_its_type() {
    let decls = "
infix 4 ◌≈◌
◌≈◌ : {A : Type 0} → A → A → Type 0
x ≈ y = ℕ

data Two : Type 0 where
  ff tt : Two

data Sign : Type 0 where
  pos neg : ℕ → Sign

data Other : Type 0 where
  tt : Other

data Fin : ℕ → Type 0 where
  fz : (n : ℕ) → Fin (suc n)

data Lift {ℓ} : Type ℓ where
  lift : Lift

Wide {ℓ} : {A : Type ℓ} → A → Type 0
Wide a = ℕ

infix 0 if◌then◌else◌
if◌then◌else◌ {ℓ} : {A : Type ℓ} → Two → A → A → A
if ff then a else b = b
if tt then a else b = a

either : {A : Type 0} → A → List A → A → A
either a l b = a

Along : {A : Type 0} → (𝕀 → A) → Type 0
Along f = ℕ

record Late : Type 0 where
  told : {u : Unit {0}} → ℕ × ℕ

mod _ (k : ℕ) where
  data Under : Type 0 where
    under : Under
";
    let cases = [
        ("(m n : ℕ) → suc m ≈ suc n", "m n", "suc m ≈ suc n"),
        ("(m : ℕ) → suc (suc m) ≈ m", "m", "suc (suc m) ≈ m"),
        ("ff ≈ ff", "", "ff ≈ ff"),
        ("(m : ℕ) → pos m ≈ neg m", "m", "pos m ≈ neg m"),
        ("(m : ℕ) → Same (suc m) m", "m", "Same (suc m) m"),
        // (the position that determines `A` is the first, which holds `m`)
        ("(m : ℕ) → m ≈ suc m", "m", "m ≈ suc m"),
        // a name that two data types share is written bare, and the type that is expected chooses
        ("Two.tt ≈ Two.tt", "", "◌≈◌ {A = Two} tt tt"),
        // a closed number is a numeral, which is read at the type that is expected
        ("suc zero ≈ suc zero", "", "◌≈◌ {A = ℕ} 1 1"),
        // (it waits for a later argument of its type, and so does a call that only its place can type)
        ("(m : ℕ) → zero ≈ m", "m", "0 ≈ m"),
        (
            "(b : Two) → Fin (if b then 1 else 0)",
            "b",
            "Fin (if b then 1 else 0)",
        ),
        (
            "(b : Two) (m : ℕ) → (if b then 1 else (if b then 2 else 0)) ≈ m",
            "b m",
            "(if b then 1 else (if b then 2 else 0)) ≈ m",
        ),
        (
            "(b : Two) → ◌≈◌ {A = ℕ} 1 (if b then 1 else 0)",
            "b",
            "◌≈◌ {A = ℕ} 1 (if b then 1 else 0)",
        ),
        (
            "(b : Two) → Along {A = ℕ} (λ i. if b then 1 else 0)",
            "b",
            "Along {A = ℕ} (λ (i : 𝕀). if b then 1 else 0)",
        ),
        // (the one element of a record type with no field is put in by antt)
        ("(l : Late) → Fin l.told.0", "l", "Fin l.told.0"),
        (
            "(l : Late) (i : 𝕀) → ([ i = 0 ∨ i = 1 ] → Fin l.told.0) → ℕ",
            "l i",
            "([ i = 0 ∨ i = 1 ] → [ i = 0 ↦ Fin l.told.0 | i = 1 ↦ Fin l.told.0 ]) → ℕ",
        ),
        ("(m : ℕ) → Fin (either 0 [] m)", "m", "Fin (either 0 [] m)"),
        // a parameter, an index, a level parameter, a block's parameter
        ("[] ≈ cons zero []", "", "◌≈◌ {A = List ℕ} [] (cons 0 [])"),
        ("(n : ℕ) → fz n ≈ fz n", "n", "fz n ≈ fz n"),
        ("Wide {A = Lift {0}} lift", "", "Wide {A = Lift {0}} lift"),
        (
            "(k : ℕ) → ◌≈◌ {A = Under k} under under",
            "k",
            "◌≈◌ {A = Under k} under under",
        ),
    ];
    let mut src = format!("{PRE}{decls}");
    for (k, (ty, binders, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {ty}\ng{k} {binders} = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = format!("{PRE}{decls}");
    for (k, ((ty, binders, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let (telescope, result) = match binders.is_empty() {
            true => (String::new(), *ty),
            false => {
                let (front, rest) = ty.split_once(" → ").expect("a telescope");
                (format!("{front} → "), rest)
            }
        };
        again +=
            &format!("\nback{k} : {telescope}({result}) → {shown}\nback{k} {binders} it = it\n");
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// Whatever parentheses the printer leaves out, the text is read back as the tree that was printed. The operators are constructors, so two
/// trees are equal only if they are the same tree: each is written prefix, printed as a goal, and then held against its printed text by
/// `refl`. The trees of two layers over fourteen operators: infix to the left (two of one level, one tighter), to the right and to
/// neither side; a loose and a tight prefix operator, a tight and a loose postfix one, and one of each that has the very fixity of
/// the operator that is infix to the right; a closed one; and two of three places, one with places at both ends, which have one
/// place filled at a time. And three hundred trees of three layers, drawn by a fixed rule.
#[test]
fn what_is_printed_with_fewer_parentheses_is_read_back_as_the_same_tree() {
    const DECLS: &str = "
infixl 6 ◌+◌
infixl 6 ◌∸◌
infixl 7 ◌*◌
infixr 5 ◌∷◌
infix 4 ◌≈◌
infix 3 ¬◌
infix 8 √◌
infix 9 ◌†
infix 2 ◌‡
infix 1 if◌then◌else◌
infixr 5 ∇◌
infixr 5 ◌§
infixl 6 ◌⟨◌⟩◌
data E : Type 0 where
  x : E
  ◌+◌ ◌∸◌ ◌*◌ ◌∷◌ ◌≈◌ : E → E → E
  ¬◌ √◌ ◌† ◌‡ ⟦◌⟧ ∇◌ ◌§ : E → E
  if◌then◌else◌ ◌⟨◌⟩◌ : E → E → E → E

data P : E → Type 0 where
";
    let two = ["◌+◌", "◌∸◌", "◌*◌", "◌∷◌", "◌≈◌"];
    let one = ["¬◌", "√◌", "◌†", "◌‡", "⟦◌⟧", "∇◌", "◌§"];
    // (each tree in prefix form, in parentheses unless it is the leaf)
    let over = |below: &[String]| -> Vec<String> {
        let mut trees = Vec::new();
        for op in two {
            for a in below {
                trees.extend(below.iter().map(|b| format!("({op} {a} {b})")));
            }
        }
        for op in one {
            trees.extend(below.iter().map(|a| format!("({op} {a})")));
        }
        // (one place at a time)
        for a in below {
            trees.push(format!("(if◌then◌else◌ {a} x x)"));
            trees.push(format!("(if◌then◌else◌ x {a} x)"));
            trees.push(format!("(if◌then◌else◌ x x {a})"));
            trees.push(format!("(◌⟨◌⟩◌ {a} x x)"));
            trees.push(format!("(◌⟨◌⟩◌ x {a} x)"));
            trees.push(format!("(◌⟨◌⟩◌ x x {a})"));
        }
        trees
    };
    let mut first = vec!["x".to_string()];
    first.extend(over(&["x".to_string()]));
    first.dedup();
    let second = over(&first);
    let mut trees = second.clone();
    let pick = |k: usize| &second[(k * 7919 + 13) % second.len()];
    for k in 0..300 {
        let (a, b) = (pick(2 * k), pick(2 * k + 1));
        trees.push(match k % 3 {
            0 | 1 => format!("({} {a} {b})", two[k % two.len()]),
            _ => format!("({} {a})", one[k % one.len()]),
        });
    }
    let mut src = DECLS.to_string();
    for (k, tree) in trees.iter().enumerate() {
        src += &format!("\ng{k} : P {tree}\ng{k} = ?\n");
    }
    let count = trees.len();
    let shown = with(&src, move |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        (0..count)
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = DECLS.to_string();
    let mut bare = 0;
    for (k, (tree, shown)) in trees.iter().zip(&shown).enumerate() {
        let printed = shown.strip_prefix("P ").expect("the goal is `P …`");
        assert!(
            !printed.contains('_'),
            "in operator form: {tree}: {printed}"
        );
        // (the argument's own pair apart)
        bare += usize::from(printed.matches('(').count() < tree.matches('(').count());
        again += &format!("\nc{k} : Id E {tree} {printed}\nc{k} = refl\n");
    }
    assert!(
        bare * 2 > count,
        "{bare} of {count} lose a pair of parentheses"
    );
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// An operator's application stands bare before an arrow, which binds looser than every operator, and the text is read back as the type
/// that was printed. The operators are data types, so two types are equal only if they are the same tree. Each tree of one layer or
/// two (an operator of three places has one place filled at a time) stands as a domain, as a codomain, as both, and in a function
/// type that is itself a domain or an operand, where the function type keeps its parentheses. Some two thousand goals, which take
/// about two seconds: the shapes are few, and what may go wrong is a pair of them.
#[test]
fn an_operators_application_before_an_arrow_is_read_back_as_the_same_type() {
    const DECLS: &str = "
infixr 1 ◌⊎◌
infixl 6 ◌⊞◌
infix 4 ◌≈◌
infix 3 ¬◌
infix 9 ◌†
infix 1 if◌then◌else◌
infixl 5 ◌⟨◌⟩◌
data ◌⊎◌ (A B : Type 0) : Type 0 where
data ◌⊞◌ (A B : Type 0) : Type 0 where
data ◌≈◌ (A B : Type 0) : Type 0 where
data ¬◌ (A : Type 0) : Type 0 where
data ◌† (A : Type 0) : Type 0 where
data ⟦◌⟧ (A : Type 0) : Type 0 where
data if◌then◌else◌ (A B C : Type 0) : Type 0 where
data ◌⟨◌⟩◌ (A B C : Type 0) : Type 0 where
data X : Type 0 where
data Q : Type 0 → Type 1 where
";
    let over = |below: &[String]| -> Vec<String> {
        let mut trees = Vec::new();
        for op in ["◌⊎◌", "◌⊞◌", "◌≈◌"] {
            for a in below {
                trees.extend(below.iter().map(|b| format!("({op} {a} {b})")));
            }
        }
        for op in ["¬◌", "◌†", "⟦◌⟧"] {
            trees.extend(below.iter().map(|a| format!("({op} {a})")));
        }
        // (one place at a time)
        for op in ["if◌then◌else◌", "◌⟨◌⟩◌"] {
            for a in below {
                trees.push(format!("({op} {a} X X)"));
                trees.push(format!("({op} X {a} X)"));
                trees.push(format!("({op} X X {a})"));
            }
        }
        trees
    };
    let mut operands = vec!["X".to_string()];
    operands.extend(over(&["X".to_string()]));
    operands.dedup();
    // (those of one layer are among them: each operand may be `X`)
    let domains = over(&operands);
    let mut types = Vec::new();
    for (k, d) in domains.iter().enumerate() {
        let e = &domains[(k * 31 + 7) % domains.len()];
        types.extend([
            format!("({d} → X)"),
            format!("(X → {d})"),
            format!("({d} → {e} → {d})"),
            format!("(({d} → X) → {e})"),
            format!("(◌⊞◌ ({d} → X) {e})"),
            format!("(¬◌ ({d} → {e}))"),
        ]);
    }
    let mut src = DECLS.to_string();
    for (k, ty) in types.iter().enumerate() {
        src += &format!("\ng{k} : Q {ty}\ng{k} = ?\n");
    }
    let count = types.len();
    let shown = with(&src, move |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        (0..count)
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    assert_eq!(shown[0], "Q (X ⊎ X → X)");
    let mut again = DECLS.to_string();
    for (k, (ty, shown)) in types.iter().zip(&shown).enumerate() {
        let printed = shown.strip_prefix("Q ").expect("the goal is `Q …`");
        assert!(!printed.contains('_'), "in operator form: {ty}: {printed}");
        again += &format!("\nc{k} : Id (Type 0) {ty} {printed}\nc{k} = refl\n");
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// The built-in `×` is printed as the operator that it is read as, `infixr 2`, and the text is read back as the type that was printed. The
/// operators are data types, so two types are equal only if they are the same tree: looser than `×`, tighter, and of its own
/// level, to the right and to the left. Each tree of one layer stands as each component of a product of two and of three; a
/// product stands at each place of each operator, before and after an arrow, and as a component of a product, on either side;
/// and the same with the first component named.
#[test]
fn a_product_is_read_back_as_the_same_type() {
    assert_eq!(antt_text::show::TIMES_LEVEL, crate::fixity::TIMES_LEVEL);
    const DECLS: &str = "
infixr 1 ◌⊎◌
infixl 6 ◌⊞◌
infix 4 ◌≈◌
infixr 2 ◌⊗◌
infixl 2 ◌⊘◌
infix 3 ¬◌
infix 1 ∼◌
infix 9 ◌†
infix 1 ◌‡
infix 1 if◌then◌else◌
infixl 5 ◌⟨◌⟩◌
data ◌⊎◌ (A B : Type 0) : Type 0 where
data ◌⊞◌ (A B : Type 0) : Type 0 where
data ◌≈◌ (A B : Type 0) : Type 0 where
data ◌⊗◌ (A B : Type 0) : Type 0 where
data ◌⊘◌ (A B : Type 0) : Type 0 where
data ¬◌ (A : Type 0) : Type 0 where
data ∼◌ (A : Type 0) : Type 0 where
data ◌† (A : Type 0) : Type 0 where
data ◌‡ (A : Type 0) : Type 0 where
data ⟦◌⟧ (A : Type 0) : Type 0 where
data if◌then◌else◌ (A B C : Type 0) : Type 0 where
data ◌⟨◌⟩◌ (A B C : Type 0) : Type 0 where
data X : Type 0 where
data R (x : X) : Type 0 where
data Q : Type 0 → Type 1 where
";
    // (every place of every operator filled with `a`, the others with `X`)
    let around = |a: &str| -> Vec<String> {
        let mut trees = Vec::new();
        for op in ["◌⊎◌", "◌⊞◌", "◌≈◌", "◌⊗◌", "◌⊘◌"] {
            trees.extend([format!("({op} {a} X)"), format!("({op} X {a})")]);
        }
        for op in ["¬◌", "∼◌", "◌†", "◌‡", "⟦◌⟧"] {
            trees.push(format!("({op} {a})"));
        }
        for op in ["if◌then◌else◌", "◌⟨◌⟩◌"] {
            trees.extend([
                format!("({op} {a} X X)"),
                format!("({op} X {a} X)"),
                format!("({op} X X {a})"),
            ]);
        }
        trees
    };
    let mut types = Vec::new();
    for d in around("X") {
        types.extend([
            format!("({d} × X)"),
            format!("(X × {d})"),
            format!("({d} × {d})"),
            format!("({d} × X × X)"),
            format!("(X × {d} × X)"),
            format!("(X × X × {d})"),
            // (a name that nothing uses is not printed: so one that is used)
            format!("((x : X) × {d} × R x)"),
            format!("((x : X) × R x × {d})"),
        ]);
    }
    for product in [
        "(X × X)",
        "(X × X × X)",
        "((x : X) × R x)",
        "(X × (x : X) × R x)",
    ] {
        types.extend(around(product));
        types.extend([
            format!("({product} → X)"),
            format!("(X → {product})"),
            format!("({product} → {product})"),
            format!("({product} × X)"),
            format!("(X × {product})"),
            format!("(X × {product} × X)"),
            format!("((y : X) × R y × {product})"),
        ]);
    }
    // three layers; a name that is used inside a bare component; a bare component before a named one
    types.extend(
        [
            "(X × (◌≈◌ X (X × X)))",
            "(◌⊎◌ X ((◌≈◌ X X) × (◌≈◌ X X)))",
            "(((◌≈◌ X X) × (◌≈◌ X X)) → X)",
            "((x : X) × (◌≈◌ (R x) X))",
            "((◌≈◌ X X) × (x : X) × (R x))",
        ]
        .map(str::to_string),
    );
    // (an operator's places all filled with `X` give one text several times)
    types.sort();
    types.dedup();
    let mut src = DECLS.to_string();
    for (k, ty) in types.iter().enumerate() {
        src += &format!("\ng{k} : Q {ty}\ng{k} = ?\n");
    }
    let count = types.len();
    let shown = with(&src, move |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        (0..count)
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = DECLS.to_string();
    for (k, (ty, shown)) in types.iter().zip(&shown).enumerate() {
        let printed = shown.strip_prefix("Q ").expect("the goal is `Q …`");
        assert!(!printed.contains('_'), "in operator form: {ty}: {printed}");
        again += &format!("\nc{k} : Id (Type 0) {ty} {printed}\nc{k} = refl\n");
    }
    let of = |ty: &str| {
        let at = types.iter().position(|t| t == ty).expect(ty);
        shown[at].clone()
    };
    assert_eq!(of("((◌≈◌ X X) × X)"), "Q (X ≈ X × X)");
    assert_eq!(of("(X × (◌⊎◌ X X))"), "Q (X × (X ⊎ X))");
    assert_eq!(of("((X × X) → X)"), "Q (X × X → X)");
    assert_eq!(of("(◌⊎◌ X (X × X))"), "Q (X ⊎ X × X)");
    assert_eq!(of("(◌≈◌ X (X × X))"), "Q (X ≈ (X × X))");
    assert_eq!(of("(X × (X × X))"), "Q (X × (X × X))");
    assert_eq!(of("(((x : X) × R x) → X)"), "Q (((x : X) × R x) → X)");
    assert_eq!(
        of("((x : X) × R x × (◌≈◌ X X))"),
        "Q ((x : X) × R x × X ≈ X)"
    );
    assert_eq!(of("((x : X) × (◌≈◌ (R x) X))"), "Q ((x : X) × R x ≈ X)");
    assert_eq!(
        of("((◌≈◌ X X) × (x : X) × (R x))"),
        "Q (X ≈ X × (x : X) × R x)"
    );
    assert_eq!(of("(X × (◌≈◌ X (X × X)))"), "Q (X × X ≈ (X × X))");
    // a closed operator on either side of the question; an operator of the product's own fixity
    assert_eq!(of("((⟦◌⟧ X) × X)"), "Q (⟦ X ⟧ × X)");
    assert_eq!(of("(⟦◌⟧ (X × X))"), "Q (⟦ X × X ⟧)");
    assert_eq!(of("(◌⊗◌ X (X × X))"), "Q (X ⊗ X × X)");
    assert_eq!(of("(◌⊗◌ (X × X) X)"), "Q ((X × X) ⊗ X)");
    assert_eq!(of("(X × (◌⊗◌ X X))"), "Q (X × (X ⊗ X))");
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// Two operators that share a name part are read together (spec §2.4, restriction R2). So an operator stays prefix where a function of
/// a `where` block shares a part with it. So does an operator that is a variable.
#[test]
fn an_operator_stays_prefix_beside_one_that_shares_a_part_with_it() {
    let src = format!(
        "{PRE}
infixl 6 ◌+◌
◌+◌ : ℕ → ℕ → ℕ
m + n = m

g0 : (m n : ℕ) → Same (m + n) m
g0 m n = ?

g1 : (m n : ℕ) → Same (◌+◌ m n) m
g1 m n = ?
  where
    ◌+◌∶◌ : ℕ → ℕ → ℕ → ℕ
    ◌+◌∶◌ a b c = a

g2 : (◌⊓◌ : ℕ → ℕ → ℕ) (m : ℕ) → Same (◌⊓◌ m m) m
g2 ◌⊓◌ m = ?
"
    );
    let shown = with(&src, |c| ["g0", "g1", "g2"].map(|name| goal(c, name).1));
    assert_eq!(shown[0], "Same (m + n) m");
    assert_eq!(shown[1], "Same (◌+◌ m n) m");
    assert_eq!(shown[2], "Same (◌⊓◌ m m) m");
}

/// A record field's implicit arguments are printed as implicit ones, `{x = t}`. The kernel's `r.f` names no record, so this holds where the text tells which record `r` is of: a variable
/// of the context, a binder that shows its type, a field of such a value, a definition's call. Each printed type is then put
/// back, and is admitted.
#[test]
fn a_fields_implicit_arguments_are_printed_as_implicit_ones() {
    let pre = format!(
        "{PRE}
record Cat : Type 1 where
  Ob : Type 0
  Hom : Ob → Ob → Type 0
  id : {{X : Ob}} → Hom X X
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z

record Picks : Type 1 where
  pick : {{A : Type 0}} → A → A → A

record Tac : Type 1 where
  comp : {{P : Type 0}} → P → ℕ → P

record Holds {{A : Type 0}} (a : A) : Type 1 where
  held : {{B : Type 0}} → B → B

record Fam : Type 1 where
  at : ℕ → Cat

record Two : Type 1 where
  fst : Cat
  snd : Cat

the-cat : ℕ → Cat → Cat
the-cat n C = C

abbrev Kitty : Type 1
Kitty = Cat

tom : Cat → Kitty
tom C = C

abbrev Kitten : Type 1
Kitten = Kitty

Same₁ : {{A : Type 1}} → A → A → Type 0
Same₁ x y = ℕ

record Over (Ob : Type 0) (Hom : Ob → Ob → Type 0) : Type 0 where
  unit : {{X : Ob}} → Hom X X
  then : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z

mod _ (Ob : Type 0) where
  record Within (Hom : Ob → Ob → Type 0) : Type 0 where
    join : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z

abbrev Overℕ : (ℕ → ℕ → Type 0) → Type 0
Overℕ H = Over ℕ H

abbrev Overℕ' : (ℕ → ℕ → Type 0) → Type 0
Overℕ' = Over ℕ

abbrev Twin : Type 1
Twin = Two

record Par (A : Type 1) : Type 1 where
  val : A
"
    );
    let cases = [
        // a variable of the context
        (
            "(C : Cat) (A B D : C.Ob) (f : C.Hom A B) (g : C.Hom B D) → Same (C.comp f g) (C.comp f g)",
            "C A B D f g",
            "Same (C.comp {X = A} {Y = B} {Z = D} f g) (C.comp {X = A} {Y = B} {Z = D} f g)",
        ),
        // (left out where an argument tells it)
        (
            "(p : Picks) (x y : ℕ) → Same (p.pick x y) x",
            "p x y",
            "Same (p.pick x y) x",
        ),
        // what the result type alone determines is written
        (
            "(C : Cat) (A : C.Ob) → Same (C.id {X = A}) C.id",
            "C A",
            "Same (C.id {X = A}) (C.id {X = A})",
        ),
        // a field of a value of which the text tells
        (
            "(T : Two) (A : T.snd.Ob) (f : T.snd.Hom A A) → Same (T.snd.comp f f) f",
            "T A f",
            "Same (T.snd.comp {X = A} {Y = A} {Z = A} f f) f",
        ),
        // a field that is applied before the next is projected
        (
            "(F : Fam) (n : ℕ) (A : (F.at n).Ob) (f : (F.at n).Hom A A) → Same ((F.at n).comp f f) f",
            "F n A f",
            "Same ((F.at n).comp {X = A} {Y = A} {Z = A} f f) f",
        ),
        // two records that share a label, with other implicit arguments
        (
            "(C : Cat) (D : Tac) (A : C.Ob) (f : C.Hom A A) (n : ℕ) → Same (C.comp f f) (D.comp {P = C.Hom A A} f n)",
            "C D A f n",
            "Same (C.comp {X = A} {Y = A} {Z = A} f f) (D.comp f n)",
        ),
        // a record with an implicit parameter
        (
            "(r : Holds zero) (n : ℕ) → Same (r.held n) n",
            "r n",
            "Same (r.held n) n",
        ),
        // a record with parameters, and one that was declared in a block
        (
            "(O : Type 0) (H : O → O → Type 0) (C : Over O H) (A : O) (f : H A A) → Same (C.then f (C.unit {X = A})) f",
            "O H C A f",
            "Same (C.then {X = A} {Y = A} {Z = A} f (C.unit {X = A})) f",
        ),
        (
            "(O : Type 0) (H : O → O → Type 0) (C : Within O H) (A : O) (f : H A A) → Same (C.join f f) f",
            "O H C A f",
            "Same (C.join {X = A} {Y = A} {Z = A} f f) f",
        ),
        // a definition's call, by its declared type; and one whose declared type is a shorthand for the record
        (
            "(C : Cat) (A : (the-cat zero C).Ob) (f : (the-cat zero C).Hom A A) → Same ((the-cat zero C).comp f f) f",
            "C A f",
            "Same ((the-cat 0 C).comp {X = A} {Y = A} {Z = A} f f) f",
        ),
        (
            "(C : Cat) (A : (tom C).Ob) (f : (tom C).Hom A A) → Same ((tom C).comp f f) f",
            "C A f",
            "Same ((tom C).comp {X = A} {Y = A} {Z = A} f f) f",
        ),
        // a variable of the context whose type is a shorthand for the record, a shorthand for that, and one that takes an argument
        (
            "(K : Kitty) (A : K.Ob) (f : K.Hom A A) → Same (K.comp f f) f",
            "K A f",
            "Same (K.comp {X = A} {Y = A} {Z = A} f f) f",
        ),
        (
            "(K : Kitten) (A : K.Ob) (f : K.Hom A A) → Same (K.comp f f) f",
            "K A f",
            "Same (K.comp {X = A} {Y = A} {Z = A} f f) f",
        ),
        (
            "(H : ℕ → ℕ → Type 0) (C : Overℕ H) (n : ℕ) (f : H n n) → Same (C.then f f) f",
            "H C n f",
            "Same (C.then {X = n} {Y = n} {Z = n} f f) f",
        ),
        // (one whose body takes the argument that is left over; and a field of such a variable's field)
        (
            "(H : ℕ → ℕ → Type 0) (C : Overℕ' H) (n : ℕ) (f : H n n) → Same (C.then f f) f",
            "H C n f",
            "Same (C.then {X = n} {Y = n} {Z = n} f f) f",
        ),
        (
            "(T : Twin) (A : T.snd.Ob) (f : T.snd.Hom A A) → Same (T.snd.comp f f) f",
            "T A f",
            "Same (T.snd.comp {X = A} {Y = A} {Z = A} f f) f",
        ),
        // (a field whose type is a parameter of its record)
        (
            "(r : Par Cat) (A : r.val.Ob) → Same (r.val.id {X = A}) r.val.id",
            "r A",
            "Same (r.val.id {X = A}) (r.val.id {X = A})",
        ),
        // (behind a dozen shorthands)
        (
            "(K : Far12) (A : K.Ob) (f : K.Hom A A) → Same (K.comp f f) f",
            "K A f",
            "Same (K.comp {X = A} {Y = A} {Z = A} f f) f",
        ),
    ];
    let far = (1..=12).map(|k| format!("\nabbrev Far{k} : Type 1\nFar{k} = Far{}\n", k - 1));
    let pre = format!("{pre}\nabbrev Far0 : Type 1\nFar0 = Cat\n") + &far.collect::<String>();
    let mut src = pre.clone();
    for (k, (ty, pats, _)) in cases.iter().enumerate() {
        src.push_str(&format!("\ng{k} : {ty} → ℕ\ng{k} {pats} u = ?\n"));
    }
    // a binder that the printed text itself shows
    src.push_str(
        "\nbound : ((C : Cat) (A : C.Ob) (f : C.Hom A A) → Same (C.comp f f) f) → ℕ\nbound u = ?\n",
    );
    // (and one whose type is a shorthand for the record)
    src.push_str("\nbound-short : ((K : Kitty) (A : K.Ob) (f : K.Hom A A) → Same (K.comp f f) f) → ℕ\nbound-short u = ?\n");
    // a λ that is an argument of a definition, of a field, of a data type or of a record type: the position's declared type tells which records its
    // variables are of
    src.push_str("\nTakes : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\nTakes f = ℕ\n\nan-argument : Takes (λ C X. C.id {X = X}) → ℕ\nan-argument u = ?\n");
    src.push_str("\nrecord Asks : Type 1 where\n  asks : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\n\na-fields-argument : (a : Asks) → a.asks (λ C X. C.id {X = X}) → ℕ\na-fields-argument a u = ?\n");
    src.push_str("\ndata Wraps : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 1 where\n  wraps : (f : (C : Cat) (X : C.Ob) → C.Hom X X) → Wraps f\n\nan-index : Wraps (λ C X. C.id {X = X}) → ℕ\nan-index u = ?\n");
    src.push_str("\nrecord Keeps (f : (C : Cat) (X : C.Ob) → C.Hom X X) : Type 0 where\n  kept : ℕ\n\na-parameter : Keeps (λ C X. C.id {X = X}) → ℕ\na-parameter u = ?\n");
    // (the λ stands after an implicit and an explicit argument; and a chain of fields under a λ)
    src.push_str("\nLater : {A : Type 0} → A → ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\nLater a f = ℕ\n\nlater : Later {A = ℕ} zero (λ C X. C.id {X = X}) → ℕ\nlater u = ?\n");
    src.push_str("\nrecord Deep : Type 1 where\n  before : Picks\n\ndata Wrap₂ : (Deep → ℕ) → Type 1 where\n  wrap₂ : (f : Deep → ℕ) → Wrap₂ f\n\na-chain : (m : ℕ) → Wrap₂ (λ r. r.before.pick m m) → ℕ\na-chain m u = ?\n");
    // (a λ whose variables' records are found, and then, under as many names, one at a position whose type is a variable, for which the implicit argument stands)
    src.push_str("\nThen : ((C : Cat) (X : C.Ob) → C.Hom X X) → {A : Type 1} → A → Type 0\nThen f a = ℕ\n\nthen-none : Then (λ C X. C.id {X = X}) {A = (C : Tac) → ℕ → ℕ} (λ C n. C.comp n n) → ℕ\nthen-none u = ?\n");
    // (the position's declared type is a variable, and the argument that stands for it tells which record the λ's variable is of)
    src.push_str("\nunder-a-λ : Same₁ {A = (C : Cat) (X : C.Ob) → C.Hom X X} (λ C X. C.id {X = X}) (λ C X. C.id {X = X}) → ℕ\nunder-a-λ u = ?\n");
    let n = cases.len();
    let shown = with(&src, move |c| {
        (0..n)
            .map(|k| format!("g{k}"))
            .chain(
                [
                    "bound",
                    "bound-short",
                    "an-argument",
                    "a-fields-argument",
                    "an-index",
                    "a-parameter",
                    "later",
                    "a-chain",
                    "then-none",
                    "under-a-λ",
                ]
                .map(str::to_string),
            )
            .map(|name| {
                let (context, _) = goal(c, &name);
                let mut lines = context.lines().map(str::trim);
                let line = lines.find_map(|line| line.strip_prefix("u : "));
                line.expect("u's line").to_string()
            })
            .collect::<Vec<String>>()
    });
    let want: Vec<&str> = (cases.iter().map(|(_, _, printed)| *printed))
        .chain([
            "(C : Cat) → (A : C.Ob) → (f : C.Hom A A) → Same (C.comp {X = A} {Y = A} {Z = A} f f) f",
            "(K : Kitty) → (A : K.Ob) → (f : K.Hom A A) → Same (K.comp {X = A} {Y = A} {Z = A} f f) f",
            "Takes (λ C X. C.id {X = X})",
            "a.asks (λ C X. C.id {X = X})",
            "Wraps (λ C X. C.id {X = X})",
            "Keeps (λ C X. C.id {X = X})",
            "Later {A = ℕ} 0 (λ C X. C.id {X = X})",
            "Wrap₂ (λ r. r.before.pick m m)",
            "Then (λ C X. C.id {X = X}) {A = Tac → ℕ → ℕ} (λ C n. C.comp n n)",
            "Same₁ {A = (C : Cat) → (X : C.Ob) → C.Hom X X} (λ C X. C.id {X = X}) (λ C X. C.id {X = X})",
        ])
        .collect();
    assert_eq!(shown, want);
    let mut again = pre;
    for (k, ((ty, pats, _), printed)) in cases.iter().zip(&shown).enumerate() {
        let binders = ty.rsplit_once(" → ").map_or("", |(binders, _)| binders);
        again.push_str(&format!(
            "\nabbrev back{k} : {binders} → Type 0\nback{k} {pats} = {printed}\n"
        ));
    }
    again.push_str(&format!(
        "\nabbrev back-bound : Type 1\nback-bound = {}\n\nabbrev back-bound-short : Type 1\nback-bound-short = {}\n",
        shown[n],
        shown[n + 1]
    ));
    again.push_str(&format!(
        "\nTakes : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\nTakes f = ℕ\n\nabbrev back-an-argument : Type 0\nback-an-argument = {}\n",
        shown[n + 2]
    ));
    again.push_str(&format!(
        "\nrecord Asks : Type 1 where\n  asks : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\n\nabbrev back-a-fields-argument : Asks → Type 0\nback-a-fields-argument a = {}\n",
        shown[n + 3]
    ));
    again.push_str(&format!(
        "\ndata Wraps : ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 1 where\n  wraps : (f : (C : Cat) (X : C.Ob) → C.Hom X X) → Wraps f\n\nabbrev back-an-index : Type 1\nback-an-index = {}\n",
        shown[n + 4]
    ));
    again.push_str(&format!(
        "\nrecord Keeps (f : (C : Cat) (X : C.Ob) → C.Hom X X) : Type 0 where\n  kept : ℕ\n\nabbrev back-a-parameter : Type 0\nback-a-parameter = {}\n",
        shown[n + 5]
    ));
    again.push_str(&format!(
        "\nLater : {{A : Type 0}} → A → ((C : Cat) (X : C.Ob) → C.Hom X X) → Type 0\nLater a f = ℕ\n\nabbrev back-later : Type 0\nback-later = {}\n",
        shown[n + 6]
    ));
    again.push_str(&format!(
        "\nrecord Deep : Type 1 where\n  before : Picks\n\ndata Wrap₂ : (Deep → ℕ) → Type 1 where\n  wrap₂ : (f : Deep → ℕ) → Wrap₂ f\n\nabbrev back-a-chain : ℕ → Type 1\nback-a-chain m = {}\n",
        shown[n + 7]
    ));
    again.push_str(&format!(
        "\nThen : ((C : Cat) (X : C.Ob) → C.Hom X X) → {{A : Type 1}} → A → Type 0\nThen f a = ℕ\n\nabbrev back-then-none : Type 0\nback-then-none = {}\n\nabbrev back-under-a-λ : Type 0\nback-under-a-λ = {}\n",
        shown[n + 8],
        shown[n + 9]
    ));
    let refused = with(&again, |c| {
        (c.decls.iter())
            .filter(|d| d.status != Status::Admitted)
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .collect::<Vec<String>>()
    });
    assert!(refused.is_empty(), "{again}\n{refused:?}");
}

/// The declared types are followed through a path that is applied to a dimension: `p i` is of the record that `p` is a path in
/// (`antt_text::copy::known`). The print is put back, and is read.
#[test]
fn the_declared_types_are_followed_through_a_path_that_is_applied() {
    let text = |name: &str, ty: &str| {
        format!(
            "{PRE}
record Cat : Type 1 where
  Ob : Type 0
  Hom : Ob → Ob → Type 0
  id : {{X : Ob}} → Hom X X

abbrev {name} : {ty}
{name} = ?
"
        )
    };
    let written =
        "(C : Cat) (p : Path Cat C C) (i : 𝕀) (A : (p i).Ob) → Same ((p i).id {X = A}) (p i).id";
    let shown = with(&text("a-path", written), |c| goal(c, "a-path").1);
    assert_eq!(
        shown,
        "(C : Cat) → (p : Path Cat C C) → (i : 𝕀) → (A : (p i).Ob) → Same ((p i).id {X = A}) ((p i).id {X = A})"
    );
    let again = with(&text("back", &shown), |c| goal(c, "back").1);
    assert_eq!(again, shown);
}

/// A field's implicit arguments are printed as implicit ones in the lines of a check's report too, also where the record's value is a definition's call or a
/// binder whose type is a shorthand for the record type. Each line here is the type of the constant that holds an abstract definition's body, which is the definition's own. It is then put back,
/// and is admitted.
#[test]
fn a_reports_line_prints_a_fields_implicit_arguments_as_implicit_ones() {
    let pre = format!(
        "{PRE}
record Cat : Type 1 where
  Ob : Type 0
  Hom : Ob → Ob → Type 0
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z

the-cat : ℕ → Cat → Cat
the-cat n C = C

abbrev Kitty : Type 1
Kitty = Cat
"
    );
    let cases = [
        (
            "(C : Cat) (A : (the-cat zero C).Ob) (f : (the-cat zero C).Hom A A) → Same ((the-cat zero C).comp f f) f → ℕ",
            "(C : Cat) → (A : (the-cat 0 C).Ob) → (f : (the-cat 0 C).Hom A A) → Same ((the-cat 0 C).comp {X = A} {Y = A} {Z = A} f f) f → ℕ",
        ),
        (
            "(K : Kitty) (A : K.Ob) (f : K.Hom A A) → Same (K.comp f f) f → ℕ",
            "(K : Kitty) → (A : K.Ob) → (f : K.Hom A A) → Same (K.comp {X = A} {Y = A} {Z = A} f f) f → ℕ",
        ),
    ];
    let mut src = pre.clone();
    for (k, (ty, _)) in cases.iter().enumerate() {
        src.push_str(&format!("\ng{k} : {ty}\ng{k} = λ C A f u. zero\n"));
    }
    let n = cases.len();
    let lines = with(&src, move |c| {
        (0..n)
            .map(|k| {
                let name = format!("g{k}");
                let d = c.decls.iter().find(|d| d.name == name).expect("declared");
                assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
                let held = (d.auxiliary.iter()).find(|a| a.name.ends_with(".@unfolding"));
                held.expect("the holder's line").ty.to_string()
            })
            .collect::<Vec<String>>()
    });
    assert_eq!(lines, cases.map(|(_, printed)| printed));
    let mut again = pre;
    for (k, line) in lines.iter().enumerate() {
        again.push_str(&format!("\nabbrev back{k} : Type 1\nback{k} = {line}\n"));
    }
    let refused = with(&again, |c| {
        (c.decls.iter())
            .filter(|d| d.status != Status::Admitted)
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .collect::<Vec<String>>()
    });
    assert!(refused.is_empty(), "{again}\n{refused:?}");
}

/// A field's implicit arguments are printed as implicit ones however many fields lie between the field and the variable that tells the record, applied
/// or not. And of two binders that stand at one place in the printed text, one after
/// the other, each tells its own record. Each printed type is then put back, and is admitted.
#[test]
fn a_long_chain_of_fields_still_tells_its_record() {
    const DEEP: usize = 12;
    let mut pre = format!(
        "{PRE}
record D0 : Type 1 where
  pick : {{A : Type 0}} → A → A → A

record E0 : Type 1 where
  pick : {{A : Type 0}} → A → A → A

record Tac : Type 1 where
  comp : {{P : Type 0}} → P → ℕ → P

Beside : Type 1 → Type 1 → Type 1
Beside a b = a
"
    );
    for k in 1..=DEEP {
        let below = k - 1;
        pre.push_str(&format!(
            "\nrecord D{k} : Type 1 where\n  before : D{below}\n\nrecord E{k} : Type 1 where\n  at : ℕ → E{below}\n"
        ));
    }
    let plain = format!("c{}", ".before".repeat(DEEP));
    let shown = format!("(c{}){}", ".before".repeat(9), ".before".repeat(DEEP - 9));
    let applied = (1..DEEP).fold("(c.at x)".to_string(), |c, _| format!("({c}.at x)"));
    let cases = [
        (
            format!("(c : D{DEEP}) (x y : ℕ) → Same (({plain}).pick x y) x"),
            format!("Same ({shown}.pick x y) x"),
        ),
        (
            format!("(c : E{DEEP}) (x y : ℕ) → Same ({applied}.pick x y) x"),
            format!("Same ({applied}.pick x y) x"),
        ),
    ];
    let mut src = pre.clone();
    for (k, (ty, _)) in cases.iter().enumerate() {
        src.push_str(&format!("\ng{k} : {ty} → ℕ\ng{k} c x y u = ?\n"));
    }
    // (two arguments of one call: so both binders stand at one position, under as many names)
    let siblings = "Beside ((p : D0) → Same (p.pick zero zero) zero) ((p : Tac) → Same (p.comp zero zero) zero)";
    src.push_str(&format!("\nsiblings : {siblings} → ℕ\nsiblings u = ?\n"));
    let shown = with(&src, |c| {
        let refused: Vec<_> = (c.decls.iter().filter(|d| !d.errors.is_empty()))
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .collect();
        assert!(refused.is_empty(), "{refused:?}");
        ["g0", "g1", "siblings"].map(|name| {
            let (context, _) = goal(c, name);
            let mut lines = context.lines().map(str::trim);
            let line = lines.find_map(|line| line.strip_prefix("u : "));
            line.expect("u's line").to_string()
        })
    });
    assert_eq!(shown[0], cases[0].1);
    assert_eq!(shown[1], cases[1].1);
    assert_eq!(
        shown[2],
        "Beside ((p : D0) → Same (p.pick {A = ℕ} 0 0) 0) ((p : Tac) → Same (p.comp {P = ℕ} 0 0) 0)"
    );
    let mut again = pre;
    for (k, ((ty, _), printed)) in cases.iter().zip(&shown).enumerate() {
        let binders = ty.rsplit_once(" → ").map_or("", |(binders, _)| binders);
        again.push_str(&format!(
            "\nabbrev back{k} : {binders} → Type 0\nback{k} c x y = {printed}\n"
        ));
    }
    again.push_str(&format!(
        "\nabbrev back-siblings : Type 1\nback-siblings = {}\n",
        shown[2]
    ));
    let refused = with(&again, |c| {
        (c.decls.iter())
            .filter(|d| d.status != Status::Admitted)
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .collect::<Vec<String>>()
    });
    assert!(refused.is_empty(), "{again}\n{refused:?}");
}

/// A subtype at a constant dimension is printed as one writes it. Its cofibration is kept as it was written, `0 = 0 ∨ 0 = 1`, and of its
/// faces the one that holds is left, `0 = 0`: the two are spelled differently, and are one cofibration. The print is read again as the type of
/// the variable whose type it is.
#[test]
fn a_subtype_whose_cofibration_holds_outright_is_printed_as_one_writes_it() {
    let pre = format!(
        "{PRE}\nk : (a : ℕ) (i : 𝕀) → ((ℕ [ i = 0 ↦ a | i = 1 ↦ a ]) → ℕ) → ℕ\nk a i f = a\n"
    );
    let printed = with(
        &format!("{pre}\ng : ℕ → ℕ\ng a = k a 0 (λ x. ?)\n"),
        |c| {
            let d = c.decls.iter().find(|d| d.name == "g").expect("g");
            let x = d.goals[0].context.last().expect("x");
            x.ty.as_ref().expect("a variable has a type").glued.clone()
        },
    );
    assert_eq!(printed, "ℕ [ 0 = 0 ↦ a ]");
    let again = format!("{pre}\ng : ℕ → ℕ\ng a = k a 0 (λ x. let y : {printed} = x in zero)\n");
    let refused = with(&again, |c| {
        (c.decls.iter())
            .filter(|d| d.status != Status::Admitted)
            .map(|d| format!("{}: {:?}", d.name, d.errors))
            .collect::<Vec<String>>()
    });
    assert!(refused.is_empty(), "{refused:?}");
}

/// How a face's proof, a partial element, `in_s`, `out_s`, `hcom` and a path type over a line of types are printed:
/// as one writes them. Each printed type is then read again, and is the type that it was printed from.
#[test]
fn the_cubical_terms_are_printed_as_one_writes_them() {
    let pre = format!(
        "{PRE}
Takes : (i : 𝕀) → ([ i = 0 ] → ℕ) → Type 0
Takes i u = ℕ

infix 4 ◌▸◌
◌▸◌ : (i : 𝕀) → [ i = 0 ] → ℕ
◌▸◌ i = zero

infix 4 ◌◂◌
◌◂◌ : [ 0 = 0 ] → ℕ → ℕ
◌◂◌ n = n

infixl 7 ◌+◌
◌+◌ : ℕ → ℕ → ℕ
◌+◌ x y = x

infixl 6 ◌⊕◌
◌⊕◌ : (i : 𝕀) → ℕ → ℕ [ i = 0 ↦ zero ]
◌⊕◌ i y = zero

infixl 8 ◌⊞◌
◌⊞◌ : ([ 0 = 0 ] → ℕ) → ℕ → ℕ
◌⊞◌ u y = y
"
    );
    let cases = [
        // a partial element applied: its proof is not written
        (
            "(a : ℕ) → (i : 𝕀) (u : [ i = 0 ] → ℕ) → (ℕ [ i = 0 ↦ u ]) → ℕ",
            "(i : 𝕀) → (u : [ i = 0 ] → ℕ) → (ℕ [ i = 0 ↦ u ]) → ℕ",
        ),
        // a partial element is written as its body
        ("(a : ℕ) → (i : 𝕀) → Takes i a", "(i : 𝕀) → Takes i a"),
        // an operator one of whose places takes a proof has fewer written arguments than places, and stays prefix
        ("(a : ℕ) → Same {A = ℕ} (◌▸◌ 0) a", "Same (◌▸◌ 0) a"),
        ("(a : ℕ) → Same {A = ℕ} (◌◂◌ a) a", "Same (◌◂◌ a) a"),
        // what stands under a form that is not written keeps the parentheses that it needs as an operand
        (
            "(a : ℕ) → (i : 𝕀) (y z : ℕ) → Same {A = ℕ} ((i ⊕ y) + z) a",
            "(i : 𝕀) → (y : ℕ) → (z : ℕ) → Same ((i ⊕ y) + z) a",
        ),
        (
            "(a : ℕ) → (x y z : ℕ) → Same {A = ℕ} ((x + y) ⊞ z) a",
            "(x : ℕ) → (y : ℕ) → (z : ℕ) → Same ((x + y) ⊞ z) a",
        ),
        // `out_s` and `in_s` are not written: antt puts them in
        (
            "(a : ℕ) → (i : 𝕀) (s : ℕ [ i = 0 ↦ a ]) → Same {A = ℕ} s a",
            "(i : 𝕀) → (s : ℕ [ i = 0 ↦ a ]) → Same s a",
        ),
        (
            "(a : ℕ) → (i : 𝕀) (F : (ℕ [ i = 0 ↦ a ]) → Type 0) → F a",
            "(i : 𝕀) → (F : (ℕ [ i = 0 ↦ a ]) → Type 0) → F a",
        ),
        // the cap first and no type
        (
            "(a : ℕ) → (i : 𝕀) (p : 𝕀 → ℕ) → Same {A = ℕ} (hcom 0 1 (p 0) [ i = 0 ↦ j. p 0 ]) a",
            "(i : 𝕀) → (p : 𝕀 → ℕ) → Same (hcom 0 1 (p 0) [ i = 0 ↦ j. p 0 ]) a",
        ),
        // no face
        (
            "(a : ℕ) → Same {A = ℕ} (hcom 0 1 a [ ]) a",
            "Same (hcom 0 1 a [ ]) a",
        ),
        // a path type over a line of types is an extension type like any other
        (
            "(a : ℕ) → (F : 𝕀 → Type 0) (x : F 0) (y : F 1) → ((i : 𝕀) → F i [ i = 0 ↦ x | i = 1 ↦ y ]) → ℕ",
            "(F : 𝕀 → Type 0) → (x : F 0) → (y : F 1) → ((i : 𝕀) → F i [ i = 0 ↦ x | i = 1 ↦ y ]) → ℕ",
        ),
    ];
    let mut src = pre.clone();
    for (k, (ty, _)) in cases.iter().enumerate() {
        src += &format!("\ng{k} : {ty}\ng{k} a = ?\n");
    }
    let shown = with(&src, move |c| {
        (0..cases.len())
            .map(|k| goal(c, &format!("g{k}")).1)
            .collect::<Vec<_>>()
    });
    let mut again = pre;
    for (k, ((ty, expected), shown)) in cases.iter().zip(&shown).enumerate() {
        assert_eq!(shown, expected, "{ty}");
        let result = ty.strip_prefix("(a : ℕ) → ").expect("the first binder");
        again += &format!("\nback{k} : (a : ℕ) → ({result}) → {shown}\nback{k} a it = it\n");
    }
    with(&again, |c| {
        assert!(c.stopped.is_none(), "{:?}", c.stopped);
        for d in &c.decls {
            assert_eq!(d.status, Status::Admitted, "{}: {:?}", d.name, d.errors);
        }
    });
}

/// Every print of a declaration's report shows a field's implicit arguments in one way: a goal's type as it
/// unfolds, an unsolved metavariable's type, and a comparison that had to wait and is refused at the declaration's end, as a goal and
/// a message do. (Until then those three printed `C.comp A A A f f`, which antt does not read.)
#[test]
fn a_fields_implicit_arguments_are_printed_alike_all_over_a_report() {
    let src = format!(
        "{PRE}
record Cat : Type 1 where
  Ob : Type 0
  Hom : Ob → Ob → Type 0
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z

abbrev Twice : (C : Cat) (A : C.Ob) → C.Hom A A → Type 0
Twice C A f = Same (C.comp f f) f

unfolds : (C : Cat) (A : C.Ob) (f : C.Hom A A) → Twice C A f
unfolds C A f = ?

takes : (C : Cat) (A : C.Ob) (f : C.Hom A A) → Same (C.comp f f) f → ℕ
takes C A f u = zero

unsolved : (C : Cat) (A : C.Ob) (f : C.Hom A A) → ℕ
unsolved C A f = takes C A f _

App : {{A : Type 0}} (F : A → Type 0) (a : A) → F a → ((x : A) → F x) → Type 0
App F a x y = ℕ

late : (C : Cat) (A : C.Ob) (f : C.Hom A A) (u : Same (C.comp f f) f) (v : (x : C.Hom A A) → ℕ) → Type 0
late C A f u v = App _ (C.comp f f) u v
"
    );
    with(&src, |c| {
        for name in ["unfolds", "unsolved", "late"] {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            // (an error by its words: a term among a message's parts is debug-printed in the core syntax)
            let said: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            let all = format!("{:?} {:?} {said:?}", d.goals, d.obligations);
            assert!(
                all.contains("C.comp {X = A} {Y = A} {Z = A} f f"),
                "{name}: {all}"
            );
            assert!(!all.contains("C.comp A A A"), "{name}: {all}");
        }
    });
}

/// A variable whose type was a metavariable when it was bound: `λ C.` against `?B → ℕ`. By the time a goal or a refusal is printed the metavariable is solved, and the
/// record at the head of its solution tells a field's implicit arguments (once both printed `C.comp A A A f f`, which antt does
/// not read). The goal pasted back as its hole's type is taken. So it is where the solution is another metavariable, solved in its turn: `same C D` solves one of the
/// two types by the other, whichever way round, before `k2 C` settles both. And where the metavariable stands at a dimension, so that its solution begins with a λ over the
/// interval.
#[test]
fn a_variable_whose_type_was_a_metavariable_when_it_was_bound_tells_its_record() {
    const SHOWN: &str =
        "Same (C.comp {X = A} {Y = A} {Z = A} f f) (C.comp {X = A} {Y = A} {Z = A} f f)";
    let src = format!(
        "{PRE}
record Cat : Type 1 where
  Ob : Type 0
  Hom : Ob → Ob → Type 0
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z

takes2 : {{T : Type 0}} → (x : T) → Same x x → ℕ
takes2 x s = zero

apply : {{B : Type 1}} → (B → ℕ) → ℕ
apply f = zero

apply2 : {{B D : Type 1}} → (B → D → ℕ) → ℕ
apply2 f = zero

same : {{T : Type 1}} → T → T → ℕ
same x y = zero

then : ℕ → ℕ → ℕ
then a b = zero

k2 : (C : Cat) → ((A : C.Ob) → C.Hom A A → ℕ) → ℕ
k2 C g = zero

goal : ℕ
goal = apply (λ C. k2 C (λ A f. takes2 (C.comp f f) ?))

pasted : ℕ
pasted = apply (λ C. k2 C (λ A f. takes2 (C.comp f f) (let h : {SHOWN} = ? in h)))

refused : ℕ
refused = apply (λ C. k2 C (λ A f. takes2 (C.comp f f) f))

through-another : ℕ
through-another = apply2 (λ C D. then (same C D) (k2 C (λ A f. takes2 (C.comp f f) ?)))

through-the-other : ℕ
through-the-other = apply2 (λ D C. then (same C D) (k2 C (λ A f. takes2 (C.comp f f) ?)))

under-a-dimension : 𝕀 → ℕ
under-a-dimension i = apply (λ C. k2 C (λ A f. takes2 (C.comp f f) ?))
"
    );
    with(&src, |c| {
        for name in [
            "goal",
            "pasted",
            "refused",
            "through-another",
            "through-the-other",
            "under-a-dimension",
        ] {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let said: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            let all = format!("{:?} {said:?}", d.goals);
            assert!(all.contains(SHOWN), "{name}: {all}");
            assert!(!all.contains("C.comp A A A"), "{name}: {all}");
            let refused = d.status == Status::Rejected;
            assert_eq!(refused, name == "refused", "{name}: {said:?}");
        }
    });
}

/// A refusal knows the record of a field of what a variable gives, as a goal does, in a side as quoted and as computed.
#[test]
fn a_refusal_writes_the_braces_of_a_field_that_a_variables_type_tells() {
    let src = format!(
        "{PRE}
record Cat : Type 1 where
  Ob : Type 0
  Hom : Ob → Ob → Type 0
  id : {{X : Ob}} → Hom X X

data P {{A : Type 0}} (a : A) : Type 0 where

abbrev Q : (c : Cat) → c.Ob → Type 0
Q c x = P (c.id {{X = x}})

result : (f : ℕ → Cat) (x : (f zero).Ob) → Q (f zero) x → P ((f zero).id {{X = x}}) → ℕ
result f x computed quoted = quoted

computed : (f : ℕ → Cat) (x : (f zero).Ob) → Q (f zero) x → ℕ
computed f x h = h

component : (c : Cat × ℕ) (x : c.0.Ob) → P (c.0.id {{X = x}}) → ℕ
component c x h = h

path : (K : Cat) (p : (i : 𝕀) → Cat [ i = 0 ↦ K ]) (i : 𝕀) (x : (p i).Ob) → P ((p i).id {{X = x}}) → ℕ
path K p i x h = h

ends : (K : Cat) (p : Path Cat K K) (i : 𝕀) (x : (p i).Ob) → P ((p i).id {{X = x}}) → ℕ
ends K p i x h = h

record Par (A : Type 0) : Type 0 where
  a : ℕ
  b : ℕ
  c : ℕ

no-update : (g : Par ℕ → ℕ) (h : (Par (ℕ → ℕ) → ℕ) → ℕ) → P (h (λ y. g (record {{ a = y.a; b = y.b; c = zero }}))) → ℕ
no-update g h e = e
"
    );
    antt_terms::with_large_stack(move |stack| {
        let c = crate::session::check_file(&src, stack);
        let said = |name| {
            let d = c.decls.iter().find(|d| d.name == name).expect("reported");
            d.errors[0].words()
        };
        for name in ["result", "computed", "component", "path", "ends"] {
            assert!(said(name).contains(".id {X = x})"), "{}", said(name));
        }
        // (the two records have other parameters)
        assert!(
            !said("no-update").contains("record y"),
            "{}",
            said("no-update")
        );
    });
}

/// A λ's own variable, where the λ is an argument of a variable of the goal's context. The context's line has the variable's whole type, so the place's type is known, and with it
/// the record that the λ's variable is of (the goal is not `P (h (λ C X. C.id X))`, which antt does not read). The goal pasted back as its
/// hole's type is taken. So it is with whatever else is read by such a variable's type: a field of what the function gives, a record literal that is its argument, a field of a path
/// at a dimension, of a tuple's component and of an element of a subtype; and where the variable's type is a definition's call that stands for such a type.
#[test]
fn a_lambda_that_is_an_argument_of_a_variable_of_the_context_tells_its_variables_records() {
    const SHOWN: &str = "P (h (λ C X. C.id {X = X}))";
    let src = format!(
        "{PRE}
record Cat : Type 1 where
  Ob : Type 0
  Hom : Ob → Ob → Type 0
  id : {{X : Ob}} → Hom X X
  comp : {{X Y Z : Ob}} → Hom X Y → Hom Y Z → Hom X Z

record Over (Ob : Type 0) (Hom : Ob → Ob → Type 0) : Type 0 where
  unit : {{X : Ob}} → Hom X X

data P : ℕ → Type 0 where

goal : (h : ((C : Cat) → (X : C.Ob) → C.Hom X X) → ℕ) → P (h (λ C X. C.id))
goal h = ?

with-an-explicit-argument : (h : ((C : Cat) → (X : C.Ob) → C.Hom X X → C.Hom X X) → ℕ) → P (h (λ C X f. C.comp f f))
with-an-explicit-argument h = ?

at-parameters : (H : ℕ → ℕ → Type 0) (h : ((o : Over ℕ H) → H zero zero) → ℕ) → P (h (λ o. o.unit))
at-parameters H h = ?

a-functions-result : (g : ℕ → Cat) (n : ℕ) (x : (g n).Ob) (k : (g n).Hom x x → ℕ) → P (k (g n).id)
a-functions-result g n x k = ?

a-record-literal : (h : Cat → ℕ) → P (h record {{Ob = ℕ; Hom = λ _ _. ℕ; id = zero; comp = λ f g. f}})
a-record-literal h = ?

a-path : (K : Cat) (p : (i : 𝕀) → Cat [ i = 0 ↦ K | i = 1 ↦ K ]) (i : 𝕀) (x : (p i).Ob) (k : (p i).Hom x x → ℕ) → P (k (p i).id)
a-path K p i x k = ?

a-tuple : (t : ℕ × Cat) (x : t.1.Ob) (k : t.1.Hom x x → ℕ) → P (k t.1.id)
a-tuple t x k = ?

abbrev Line : (A : Type 1) → A → A → Type 1
Line A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]

a-path-by-a-name : (K : Cat) (p : Line Cat K K) (i : 𝕀) (x : (p i).Ob) (k : (p i).Hom x x → ℕ) → P (k (p i).id)
a-path-by-a-name K p i x k = ?

abbrev Fam : Type 1 → Type 1
Fam T = T → ℕ

a-function-by-a-name : (h : Fam ((C : Cat) → (X : C.Ob) → C.Hom X X)) → P (h (λ C X. C.id))
a-function-by-a-name h = ?

a-subtype : (K : Cat) (i : 𝕀) (c : Cat [ i = 0 ↦ K ]) (x : c.Ob) (k : c.Hom x x → ℕ) → P (k c.id)
a-subtype K i c x k = ?

abbrev Kitty : Type 1
Kitty = Cat

shown-by-a-lets-name : ℕ
shown-by-a-lets-name = let T : Type 1 = Kitty in let f : (c : T) → (x : c.Ob) → (c.Hom x x → ℕ) → ℕ = λ c x k. let z : P (k c.id) = ? in zero in zero

pasted : (h : ((C : Cat) → (X : C.Ob) → C.Hom X X) → ℕ) → P (h (λ C X. C.id))
pasted h = let it : {SHOWN} = ? in it
"
    );
    with(&src, |c| {
        for name in ["goal", "pasted"] {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let said: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
            let all = format!("{:?}", d.goals);
            assert!(all.contains(SHOWN), "{name}: {all}");
            // (nor in a form that is printed later by the record's names: the computed form reads as the goal does, and is not shown)
            assert!(!all.contains("C.id X"), "{name}: {all}");
            assert_eq!(d.status, Status::HasHoles, "{name}: {said:?}");
        }
        for (name, shown) in [
            (
                "with-an-explicit-argument",
                "P (h (λ C X f. C.comp {X = X} {Y = X} {Z = X} f f))",
            ),
            ("at-parameters", "P (h (λ o. o.unit {X = 0}))"),
            ("a-functions-result", "P (k ((g n).id {X = x}))"),
            (
                "a-record-literal",
                "id = λ {X}. 0; comp = λ {X} {Y} {Z} f g. f}",
            ),
            ("a-path", "P (k ((p i).id {X = x}))"),
            ("a-tuple", ".id {X = x}))"),
            ("a-path-by-a-name", "P (k ((p i).id {X = x}))"),
            ("a-function-by-a-name", SHOWN),
            ("a-subtype", ".id {X = x}))"),
            // (a type that was written by the name of a `let`)
            ("shown-by-a-lets-name", "P (k (c.id {X = x}))"),
        ] {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let all = format!("{:?}", d.goals);
            assert!(all.contains(shown), "{name}: {all}");
        }
    });
}

/// A goal's record holds a kept value against its line's type, and a face's value against the goal, so a record literal there binds its field's implicit position in braces, as antt
/// reads it. So do the texts that are printed again once a `_` in them is solved, after the hole was met. In a refusal
/// a constructor's field goes by the constructor's declaration, though nothing tells the type of the whole.
#[test]
fn a_kept_value_and_a_faces_value_are_read_by_their_types() {
    const LITERAL: &str = "record {g = λ {A} a. a}";
    let src = format!(
        "{PRE}
record Rc : Type 1 where
  g : {{A : Type 0}} → A → A

record With : Type 1 where
  fst : Rc
  snd : ℕ

data Is : ℕ → Type 0 where
  is : (n : ℕ) → Is n

the : (A : Type 0) → A → A
the A a = a

data H : Type 1 where
  d : Rc → H
  e : H

kept : ℕ → ℕ
kept n = let z : Rc = record {{ g = λ a. a }} in ?

kept-and-filled-in : (n : ℕ) → Is n
kept-and-filled-in n = let z : With = record {{ fst = record {{ g = λ a. a }} ; snd = _ }} in let w : ℕ = ? in the (Is z.snd) (is n)

a-face : Path Rc (record {{ g = λ a. a }}) (record {{ g = λ a. a }})
a-face = λ i. ?

a-face-filled-in : (n : ℕ) → Is n
a-face-filled-in n = let p : Path With (record {{ fst = record {{ g = λ a. a }} ; snd = _ }}) (record {{ fst = record {{ g = λ a. a }} ; snd = n }}) = λ i. ? in the (Is (p 0).snd) (is n)

data S : Type 1 where
  b0 : S
  b1 : S
  lp : (i : 𝕀) → S [ i = 0 ↦ b0 | i = 1 ↦ b1 ]

the-faces-of-a-case : S → Rc
the-faces-of-a-case b0 = record {{ g = λ a. a }}
the-faces-of-a-case b1 = record {{ g = λ a. a }}
the-faces-of-a-case (lp i) = ?

pasted : ℕ → ℕ
pasted n = let z : Rc = {LITERAL} in ?

refused : Path H (d (record {{ g = λ a. a }})) e
refused = λ _. e
"
    );
    with(&src, |c| {
        for (name, shown) in [
            ("kept", format!("z ≔ {LITERAL} : Rc")),
            (
                "kept-and-filled-in",
                format!("z ≔ record {{fst = {LITERAL}; snd = n}} : With"),
            ),
            ("pasted", format!("z ≔ {LITERAL} : Rc")),
        ] {
            assert!(
                goal(c, name).0.contains(&shown),
                "{name}: {:?}",
                goal(c, name)
            );
        }
        for (name, shown) in [
            ("a-face", LITERAL.to_string()),
            ("the-faces-of-a-case", LITERAL.to_string()),
            (
                "a-face-filled-in",
                format!("record {{fst = {LITERAL}; snd = n}}"),
            ),
        ] {
            let d = c.decls.iter().find(|d| d.name == name).expect(name);
            let boundary = format!("{:?}", d.goals[0].boundary);
            assert!(boundary.contains(&shown), "{name}: {boundary}");
            assert!(!boundary.contains("λ A a. a"), "{name}: {boundary}");
        }
        let d = c
            .decls
            .iter()
            .find(|d| d.name == "refused")
            .expect("refused");
        let said: Vec<String> = d.errors.iter().map(|e| e.message.to_string()).collect();
        let requires = format!("requires `d {LITERAL}`");
        assert!(said.iter().any(|m| m.contains(&requires)), "{said:?}");
    });
}

/// A path constructor's implicit field is printed as an implicit one, as a point constructor's is. The printed type
/// is then put back as a definition's body, and is admitted. (Printed like an explicit one, `vswap n a b v i`, antt takes it for a call
/// with one argument too many.) So it is for a data type in a `mod _` block, whose parameters are the kernel's data type's too.
#[test]
fn a_path_constructors_implicit_field_is_printed_as_an_implicit_one() {
    let pre = format!(
        "{PRE}
data Vq (A : Type 0) : ℕ → Type 0 where
  vnil : Vq A zero
  vcons : {{n : ℕ}} → A → Vq A n → Vq A (suc n)
  vswap : {{n : ℕ}} (a b : A) (v : Vq A n) → (i : 𝕀) → Vq A (suc (suc n)) [ i = 0 ↦ vcons {{n = suc n}} a (vcons {{n = n}} b v) | i = 1 ↦ vcons {{n = suc n}} b (vcons {{n = n}} a v) ]
"
    );
    let binders = "(n : ℕ) (a b : ℕ) (v : Vq ℕ n) (i : 𝕀)";
    let src = format!(
        "{pre}
shows : {binders} → Same (vswap a b v i) (vswap a b v i)
shows n a b v i = ?
"
    );
    let printed = with(&src, |c| goal(c, "shows").1);
    assert_eq!(
        printed,
        "Same {A = Vq ℕ (suc (suc n))} (vswap a b v i) (vswap a b v i)"
    );
    let again = format!("{pre}\nagain : {binders} → Type 0\nagain n a b v i = {printed}\n");
    with(&again, |c| {
        let d = c.decls.iter().find(|d| d.name == "again").expect("again");
        assert_eq!(d.status, Status::Admitted, "{:?}", d.errors);
    });
    let in_a_block = format!(
        "{PRE}
mod _ (A : Type 0) (P : A → Type 0) where
  data Glued : Type 0 where
    at : A → Glued
    glued : {{x : A}} (p : P x) (y : A) → (i : 𝕀) → Glued [ i = 0 ↦ at x | i = 1 ↦ at y ]

  inside : (x y : A) (p : P x) (i : 𝕀) → Same {{A = Glued}} (glued p y i) (glued p y i)
  inside x y p i = ?

outside : (Q : ℕ → Type 0) (x y : ℕ) (p : Q x) (i : 𝕀) → Same {{A = Glued ℕ Q}} (glued p y i) (glued p y i)
outside Q x y p i = ?
"
    );
    with(&in_a_block, |c| {
        assert_eq!(
            goal(c, "inside").1,
            "Same {A = Glued} (glued {x = x} p y i) (glued {x = x} p y i)"
        );
        assert_eq!(
            goal(c, "outside").1,
            "Same {A = Glued ℕ Q} (glued {x = x} p y i) (glued {x = x} p y i)"
        );
    });
}

/// `antt type` ([`crate::session::Checked::type_of`]) prints a definition's declared type with its signature's braces, so that the reader sees how
/// the definition is called: a leading implicit binder and one that follows an explicit binder, of a definition, of a field's
/// projection function, and of an item of a `mod _` block, whose own parameters come first. An implicit binder keeps its declared name, by which an
/// argument is given to it: of two of one name the inner is renamed only if it would hide a use of the outer, and an explicit binder of that spelling is. A Π in a binder's own type, or in
/// the result, is none of the telescope's.
#[test]
fn a_signature_is_printed_with_its_braces() {
    let src = "\
pub data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

pub data P : ℕ → Type 0 where
  p : (n : ℕ) → P n

pub lead : {m : ℕ} → (n : ℕ) → P m → P n → ℕ
lead n a b = n

pub k : (n : ℕ) → {m : ℕ} → P m → ℕ
k n a = n

pub both {ℓ} : {A : Type ℓ} → (a : A) → {m : ℕ} → P m → A
both a b = a

pub record R : Type 1 where
  Ob : Type 0
  op : (x : Ob) → {m : ℕ} → P m → Ob

mod _ {X : Type 0} (x₀ : X) where
  pub inblock : (a : X) → {m : ℕ} → P m → X
  inblock a b = x₀

pub dash : (n : ℕ) → { -m : ℕ} → P -m → ℕ
dash n a = n

pub twice : {n : ℕ} → P n → {n : ℕ} → P n → ℕ
twice a b = zero

mod _ {n : ℕ} (a : P n) where
  pub hides : {n : ℕ} → P n → Path (P _) a a
  hides b = λ i. a

pub spelled : (n : ℕ) → P n → {n : ℕ} → P n → ℕ
spelled n a b = n

pub inside : (f : (a : ℕ) → P a) → {m : ℕ} → P m → (b : ℕ) → P b
inside f a b = f b

pub none : (n : ℕ) → P n → ℕ
none n a = n
";
    with(src, |c| {
        for (name, signature) in [
            ("lead", "{m : ℕ} → (n : ℕ) → P m → P n → ℕ"),
            ("k", "ℕ → {m : ℕ} → P m → ℕ"),
            ("both", "{A : Type ℓ} → A → {m : ℕ} → P m → A"),
            ("R.op", "(r : R) → r.Ob → {m : ℕ} → P m → r.Ob"),
            ("inblock", "{X : Type 0} → X → X → {m : ℕ} → P m → X"),
            ("dash", "ℕ → { -m : ℕ} → P -m → ℕ"),
            ("twice", "{n : ℕ} → P n → {n : ℕ} → P n → ℕ"),
            (
                "hides",
                "{n : ℕ} → (a : P n) → {n' : ℕ} → P n' → Path (P n) a a",
            ),
            ("spelled", "(n' : ℕ) → P n' → {n : ℕ} → P n → ℕ"),
            ("inside", "((a : ℕ) → P a) → {m : ℕ} → P m → (b : ℕ) → P b"),
            ("none", "(n : ℕ) → P n → ℕ"),
        ] {
            assert_eq!(c.ty(name).as_deref(), Some(signature), "{name}");
        }
    });
}

/// A definition that antt derives for a data type takes the type's parameters as the type does: an implicit one as an implicit argument. It is printed so too. It has no
/// row of its own, so the positions are its data type's: with the parameter printed as a plain argument, `Box.NoConfusion Two ff …`, the print was refused when
/// pasted. The test runs a parameter of the type itself and one of a `mod _` block.
#[test]
fn a_derived_definition_is_printed_with_its_types_implicit_parameters_as_implicit() {
    const TWO: &str = "data Two : Type 0 where\n  ff tt : Two\n\n";
    let own = "data Box {A : Type 0} (a : A) : Type 0 where\n  box : A → Box a\n\n";
    let of_a_block =
        "mod _ {A : Type 0} (a : A) where\n  data Box : Type 0 where\n    box : A → Box\n\n";
    // the type of `x` in the context of `t`'s hole
    let shown = |text: &str| {
        let context = with(text, |c| goal(c, "t").0);
        let line = (context.lines().map(str::trim)).find_map(|l| l.strip_prefix("x : "));
        let line = line.expect("the line of `x`");
        line.split("  (").next().unwrap_or(line).to_string()
    };
    for data in [own, of_a_block] {
        let text = |ty: &str| {
            format!("{TWO}{data}t : (e : Id (Box ff) (box tt) (box tt)) → {ty} → Two\nt e x = ?\n")
        };
        let printed = shown(&text("Box.NoConfusion ff Two (box tt) (box tt) e"));
        assert_eq!(printed, "Box.NoConfusion ff Two (box tt) (box tt) e");
        // (pasted, it is read, and as the same type)
        assert_eq!(shown(&text(&printed)), printed);
    }
}

/// A call that stops just before an implicit argument is written under a λ. Bare, antt would fill the argument in, and read another statement.
#[test]
fn a_call_that_stops_before_an_implicit_argument_is_written_under_a_lambda() {
    let decls = "
H : {T : Type 1} → T → Type 0
H x = ℕ

L : {T : Type 1} → ((i : 𝕀) → T) → Type 0
L x = ℕ

data Q (g : Unit {0} → Type 0) : Type 0 where

lem : {g : Unit {0} → Type 0} → Q g → H g
unfolding H
lem y = zero

along : {g : Unit {0} → Type 0} → Q g → L (λ i. g)
unfolding L
along y = zero

at : {g : Unit {0} → Type 0} → Q g → (F : (Unit {0} → Type 0) → Type 0) → F g → F g
at y F x = x

k : {u : Unit {0}} → Type 0
k = ℕ

data D : {u : Unit {0}} → Type 0 where

record R : Type 1 where
  f : {u : Unit {0}} → Type 0

abbrev P : ℕ → {u : Unit {0}} → Type 0
P zero = ℕ
P (suc n) = Q (λ u. P n {u = u})
";
    let shown = |decl: &str| with(&format!("{PRE}{decls}\n{decl}"), |c| goal(c, "t"));
    let line = |decl: &str, ty: &str| {
        let context = shown(&decl.replace("TYPE", ty)).0;
        let line = (context.lines().map(str::trim)).find_map(|l| l.strip_prefix("z ≔ "));
        let (_, ty) = (line.and_then(|l| l.split_once(" : "))).expect("the line of `z`");
        ty.to_string()
    };
    let top =
        |of: &str| format!("t : (r : R) (n : ℕ) → {of} → ℕ\nt r n y = let z : TYPE = lem y in ?\n");
    let block = "mod _ (m : ℕ) where\n  w : {u : Unit {0}} → Type 0\n  w = Same m m\n\n  t : Q (λ u. w {u = u}) → ℕ\n  t y = let z : TYPE = lem y in ?\n";
    for (decl, argument) in [
        (top("Q (λ u. k {u = u})"), "(λ u. k {u = u})"),
        (top("Q (λ u. D {u = u})"), "(λ u. D {u = u})"),
        (top("Q (λ u. r.f {u = u})"), "(λ u. r.f {u = u})"),
        (block.to_string(), "(λ u. w {u = u})"),
        (top("P (suc n)"), "(λ u. P n {u = u})"),
    ] {
        let printed = line(&decl, "_");
        let begins = format!("H {{T = Unit {{0}} → Type 0}} {argument}");
        assert!(printed.starts_with(&begins), "{printed}");
        // (pasted, it is the same type)
        line(&decl, &printed);
    }
    // (a blank's argument would have no type as a λ)
    let blank = "t : Q (λ u. k {u = u}) → ℕ\nt y = let z = at y ?F in ?\n";
    let last = |c: &Checked| c.decls.last().map(|d| d.goals[1].context_text());
    let context = with(&format!("{PRE}{decls}\n{blank}"), last).expect("t");
    assert!(context.ends_with("= ?0 y in b → b"), "{context}");
    let under_a_dimension = "t : Q (λ u. k {u = u}) → ℕ\nt y = let z = along y in ?\n";
    assert!(line(under_a_dimension, "").starts_with("L {T = Unit {0} → Type 0} "));
    let value =
        "t : Q (λ u. k {u = u}) → ℕ\nt y = let z : Unit {0} → Type 0 = _ in let w : Q z = y in ?\n";
    assert!(shown(value).0.contains("z ≔ λ x. k {u = x} :"));
    let earlier = "data Of (A : Type 0) (a : A) : Type 1 where\n\nrecord t : Type 1 where\n  g : {u : Unit {0}} → Unit {0} → Type 0\n  x : Of (H (g {u = tt})) ?\n";
    assert_eq!(shown(earlier).1, "H (g {u = tt {0}})");
}
