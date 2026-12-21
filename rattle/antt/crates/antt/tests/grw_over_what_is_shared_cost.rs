// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cost guard: `grw` in a goal whose parts are shared. A value is a graph in memory, and the plain read-back
//! writes it as a tree, with a copy for each mention. A call must not pay for that tree, nor make the kernel pay.
//!
//! The texts are built here and are no fixtures: other tests normalize every definition of a fixture.

use antt_elab::session::{CheckOptions, Status, check_file_with};

/// The elaboration and kernel steps of `t` in `src`, which must be admitted.
fn steps_of_t(src: String, what: String) -> (u64, u64) {
    antt_terms::with_large_stack(move |stack| {
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
            .select("nat")
            .expect("nat is offered");
        let checked = check_file_with(
            &src,
            CheckOptions {
                natives,
                ..CheckOptions::on(stack)
            },
        );
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        let d = (checked.decls.iter()).find(|d| d.name == "t").expect("t");
        assert_eq!(
            d.status,
            Status::Admitted,
            "{what}: `t` is a right proof. `grw` probably writes something out as a tree again. {:?}",
            d.errors.first().map(|e| e.message.finding())
        );
        (d.steps.elaboration, d.steps.kernel)
    })
}

/// `w n` is a full tree of `sep`s, n deep, whose two halves are one value at each level; `wb n` has `b` for its leftmost leaf. `under` makes the
/// goal's two sides of the two.
fn a_tree_of_stars(n: usize, under: fn(String) -> String) -> (u64, u64) {
    let (left, right) = (under(format!("w {n}")), under(format!("wb {n}")));
    let src = format!(
        "from Prim.Native.Nat use ℕ, zero, suc

mod _ (Pr : Type 0) (ent : Pr → Pr → Type 0) (sep : Pr → Pr → Pr) (ex : (A : Type 0) → (A → Pr) → Pr)
    (id⊢ : (P : Pr) → ent P P)
    (via : (P R Q : Pr) → ent P Q → ent Q R → ent P R)
    (monoL : (P P' Q : Pr) → ent P P' → ent (sep P Q) (sep P' Q))
    (monoR : (P Q Q' : Pr) → ent Q Q' → ent (sep P Q) (sep P Q'))
    (ex-mono : (A : Type 0) (K K' : A → Pr) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K'))
    (a b : Pr) (ab : ent a b) where

  abbrev w : ℕ → Pr
  w zero = a
  w (suc n) = sep (w n) (w n)

  abbrev wb : ℕ → Pr
  wb zero = b
  wb (suc n) = sep (wb n) (w n)

  t : ent ({left}) ({right})
  t = grw (via, id⊢, monoL, monoR, ex-mono, ab)
"
    );
    steps_of_t(src, format!("a tree {n} deep"))
}

/// The tree is the goal's side.
fn a_tree(n: usize) -> (u64, u64) {
    a_tree_of_stars(n, |tree| tree)
}

/// It stands under a binder, which a congruence's premise goes under: what the part becomes is closed over that binder.
fn a_tree_under_a_binder(n: usize) -> (u64, u64) {
    a_tree_of_stars(n, |tree| format!("ex ℕ (λ x. {tree})"))
}

/// The same tree with `sep` a constructor, and written with `let`s: no call stands for a part, so it shares its parts through introductions alone, of which the
/// kernel infers no type. `head`, `own`, `pr`: the data type as its declaration begins, as its constructors name it, and as the text uses it. `under` makes the goal's two
/// sides of the two trees.
fn a_tree_of_constructors(
    n: usize,
    [head, own, pr]: [&str; 3],
    under: fn(String) -> String,
) -> (u64, u64) {
    let halves: String = (2..=n)
        .map(|i| format!("let z{i} : P = sep z{} z{} in ", i - 1, i - 1))
        .collect();
    let with_b: String = (2..=n)
        .map(|i| format!("let y{i} : P = sep y{} z{} in ", i - 1, i - 1))
        .collect();
    let left = under(format!("let z1 : P = sep a a in {halves}sep z{n} z{n}"));
    let right = under(format!(
        "let z1 : P = sep a a in {halves}let y1 : P = sep b a in {with_b}sep y{n} z{n}"
    ));
    let src = format!(
        "from Prim.Native.Nat use ℕ

data {head} : Type 1 where
  a b : {own}
  sep : {own} → {own} → {own}
  ex : (A : Type 0) → (A → {own}) → {own}

abbrev P : Type 1
P = {pr}

data ent : P → P → Type 1 where
  ax : (x y : P) → ent x y

id⊢ : (X : P) → ent X X
id⊢ X = ax X X

via : (X Z Y : P) → ent X Y → ent Y Z → ent X Z
via X Z Y p q = ax X Z

monoL : (X X' Y : P) → ent X X' → ent (sep X Y) (sep X' Y)
monoL X X' Y p = ax (sep X Y) (sep X' Y)

monoR : (X Y Y' : P) → ent Y Y' → ent (sep X Y) (sep X Y')
monoR X Y Y' p = ax (sep X Y) (sep X Y')

ex-mono : (A : Type 0) (K K' : A → P) → ((x : A) → ent (K x) (K' x)) → ent (ex A K) (ex A K')
ex-mono A K K' p = ax (ex A K) (ex A K')

ab : ent a b
ab = ax a b

t : ent ({left}) ({right})
t = grw (via, id⊢, monoL, monoR, ex-mono, ab)
"
    );
    steps_of_t(src, format!("a tree of constructors {n} deep"))
}

/// The tree is the goal's side, and its data type has a parameter, so that no constructor says of what type it is.
fn constructors_of_a_type_with_a_parameter(n: usize) -> (u64, u64) {
    a_tree_of_constructors(n, ["Pr (T : Type 0)", "Pr T", "Pr ℕ"], |tree| tree)
}

/// The tree stands under a λ, which the matcher proposes for an argument of the congruence.
fn constructors_under_a_binder(n: usize) -> (u64, u64) {
    a_tree_of_constructors(n, ["Pr", "Pr", "Pr"], |tree| format!("ex ℕ (λ x. {tree})"))
}

/// The number in a cell after `n` statements is bounded, given a bound on what stood there at first. A state is a list of cells, and each
/// statement names the state before it six times where it writes the next. What a statement adds is `added`, a number made of the state `u`, and
/// `mono` is the congruence that goes past it.
fn a_cell_after(n: usize, added: &str, mono: &str) -> (u64, u64) {
    let body: Vec<String> = (0..n)
        .map(|i| format!("op {} {}", i % 5, 3 + i % 8))
        .collect();
    let state = |x: &str| format!("((0, 0) ∷ (f n, 0) ∷ ({x}, 0) ∷ [])");
    let src = format!(
        "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌

infixr 5 ◌∷◌
data List (A : Type 0) : Type 0 where
  [] : List A
  ◌∷◌ : A → List A → List A

abbrev Cell : Type 0
Cell = ℕ × ℕ

abbrev St : Type 0
St = List Cell

abbrev hd : St → Cell
hd [] = (0, 0)
hd (x ∷ xs) = x

abbrev tl : St → St
tl [] = []
tl (x ∷ xs) = xs

abbrev rd : ℕ → St → Cell
rd zero u = hd u
rd (suc n) u = rd n (tl u)

abbrev wr : ℕ → Cell → St → St
wr zero c u = c ∷ tl u
wr (suc n) c u = hd u ∷ wr n c (tl u)

abbrev setV : ℕ → Cell → Cell
setV v c = (v, c.1)

data Stmt : Type 0 where
  op : ℕ → ℕ → Stmt

abbrev run : (Cell → ℕ) → List Stmt → St → St
run q [] u = u
run q (op k d ∷ ss) u = run q ss (wr 2 (setV ((rd 2 u).0 + {added}) (rd 2 u)) (wr d (setV ((rd 2 u).0 + k) (rd d u)) u))

abbrev body : List Stmt
body = {} ∷ []

t : (f : ℕ → ℕ) (q : Cell → ℕ) (n m K : ℕ) (le : ℕ → ℕ → Type 0) (tr : (a b c : ℕ) → le a b → le b c → le a c) (rf : (a : ℕ) → le a a)
    (mono : {mono}) (h : le m K)
  → le (rd 2 (run q body {})).0 (rd 2 (run q body {})).0
t f q n m K le tr rf mono h = grw (tr, rf, mono, h)
",
        body.join(" ∷ "),
        state("m"),
        state("K"),
    );
    steps_of_t(src, format!("{n} statements"))
}

/// The congruence's third argument is a call over the state.
fn a_number_is_added(n: usize) -> (u64, u64) {
    let mono = "(a b c : ℕ) → le a b → le (a + c) (b + c)";
    a_cell_after(n, "(rd 1 u).0", mono)
}

/// It is a pair of such calls: a record value, of which the kernel infers no type, so that it is checked against the argument's.
fn a_function_of_a_pair_is_added(n: usize) -> (u64, u64) {
    let mono = "(a b : ℕ) (c : Cell) → le a b → le (a + q c) (b + q c)";
    a_cell_after(n, "q ((rd 1 u).0 , (rd 1 u).0)", mono)
}

#[test]
fn what_grw_builds_is_as_shared_as_what_it_walked() {
    // Before: a tree 16 deep took 7,277,178 + 5,116,557 steps, twice for each level more, and one 24 deep was refused. Six statements took
    // 8,035,405 + 5,321,044, sixfold for each one more, and seven were refused; with the pair, five took 4,486,392 + 2,792,334, and six were refused. Under a binder the
    // tree was refused from 16 deep on. Both trees of constructors were refused at 24 deep; under a binder, from 18 on.
    // measured: 315,206 + 48,405; 354,375 + 50,637; 203,278 + 50,169; 232,313 + 58,933; the constructors: 563,951 + 85,304; 451,633 + 66,109
    type Family = fn(usize) -> (u64, u64);
    // (its name, the family, two sizes, and the bounds at the first)
    type Row = (&'static str, Family, [usize; 2], (u64, u64));
    let families: [Row; 6] = [
        ("a tree of stars", a_tree, [24, 25], (410_000, 63_000)),
        (
            "constructors of a type with a parameter",
            constructors_of_a_type_with_a_parameter,
            [24, 25],
            (733_000, 111_000),
        ),
        (
            "constructors under a binder",
            constructors_under_a_binder,
            [24, 25],
            (587_000, 86_000),
        ),
        (
            "a tree under a binder",
            a_tree_under_a_binder,
            [24, 25],
            (457_000, 66_000),
        ),
        (
            "a number is added",
            a_number_is_added,
            [8, 9],
            (265_000, 66_000),
        ),
        (
            "a function of a pair is added",
            a_function_of_a_pair_is_added,
            [8, 9],
            (302_000, 77_000),
        ),
    ];
    for (name, family, [n, one_more], bounds) in families {
        let (at_n, next) = (family(n), family(one_more));
        println!("{name}: {n} and {one_more}: {at_n:?} {next:?}");
        assert!(
            at_n.0 <= bounds.0 && at_n.1 <= bounds.1,
            "{name}, {n}: {at_n:?} steps, elaboration and kernel (bounds {bounds:?})"
        );
        // The shape, whatever the figures come to.
        assert!(
            next.0 * 2 < at_n.0 * 3 && next.1 * 2 < at_n.1 * 3,
            "{name}: at {n} it takes {at_n:?} steps, and at {one_more} {next:?}: more than half as much again"
        );
    }
}
