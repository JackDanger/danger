// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `reify L` finds the expressions for a proof by reflection (spec §4.13), end to end.

use crate::session::{Status, check_file};

const PRE: &str = r#"data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ

data List (A : Type 0) : Type 0 where
  nil : List A
  cons : A → List A → List A

abbrev nth : {A : Type 0} → A → List A → ℕ → A
nth d nil i = d
nth d (cons x xs) zero = x
nth d (cons x xs) (suc i) = nth d xs i

record Ring : Type 1 where
  C : Type 0
  lit : ℕ → C
  add : C → C → C
  neg : C → C

data E : Type 0 where
  con : ℕ → E
  add : E → E → E
  sub : E → E → E
  twice : E → E
  same : E → E
  neg : E → E
  var : ℕ → E

abbrev run : (R : Ring) → List R.C → E → R.C
run R env (con n) = R.lit n
run R env (add a b) = R.add (run R env a) (run R env b)
run R env (sub a b) = R.add (run R env a) (R.neg (run R env b))
run R env (twice a) = R.add (run R env a) (run R env a)
run R env (same a) = run R env a
run R env (neg a) = R.neg (run R env a)
run R env (var i) = nth (R.lit 0) env i

abbrev One : (R : Ring) → R.C → Type 0
One R t = (vs : List R.C) × (e : E) × Path R.C (run R vs e) t

axiom plus : ℕ → ℕ → ℕ
axiom minus : ℕ → ℕ

abbrev nat : Ring
nat = record { C = ℕ; lit = λ n. n; add = plus; neg = minus }

abbrev alike : Ring
alike = record { C = ℕ; lit = λ n. n; add = plus; neg = λ x. x }

axiom any : {A : Type 0} → A → A → A
axiom swap : ℕ × ℕ → ℕ

abbrev functions : Ring
functions = record { C = ℕ → ℕ; lit = λ n m. n; add = any; neg = any (λ m. m) }

abbrev doubled : Ring
doubled = record { C = ℕ; lit = λ n. n; add = plus; neg = λ x. swap (x, 0) }

abbrev last : ℕ → List ℕ → E → ℕ
last d env e = elim e as (λ _. ℕ) [ con n ↦ n | add (_ → a) (_ → b) ↦ plus a b | sub (_ → a) _ ↦ a | twice (_ → a) ↦ a | same (_ → a) ↦ a | neg (_ → a) ↦ minus a | var i ↦ nth d env i ]

abbrev of_numbers : List ℕ → E → List ℕ
of_numbers env e = elim e as (λ _. List ℕ) [ con n ↦ nil | add (_ → a) _ ↦ a | sub (_ → a) _ ↦ a | twice (_ → a) ↦ a | same (_ → a) ↦ a | neg (_ → a) ↦ a | var i ↦ elim (nth 0 env i) as (λ _. List ℕ) [ zero ↦ nil | suc _ ↦ nil ] ]

axiom Le : ℕ → ℕ → Type 0

data S : Type 0 where
  le : E → E → S
  both : S → S → S
  given : S → S → S

abbrev says : List ℕ → S → Type 0
says env (le a b) = Le (run nat env a) (run nat env b)
says env (both p q) = says env p × says env q
says env (given p q) = says env p → says env q

abbrev Said : Type 0 → Type 1
Said G = (vs : List ℕ) × (s : S) × Path (Type 0) (says vs s) G

abbrev first : ℕ → ℕ → ℕ
first a b = a

abbrev deeper : ℕ → List ℕ → E → ℕ
deeper d env (con n) = n
deeper d env (add a b) = plus (deeper (suc d) env a) (deeper d env b)
deeper d env (sub a b) = 0
deeper d env (twice a) = 0
deeper d env (same a) = 0
deeper d env (neg a) = plus d (minus (deeper d env a))
deeper d env (var i) = nth 0 env i

data Box : Type 0 where
  box : List ℕ → Box

data Two : Type 0 where
  one two : Two
  under : Two → Two

axiom on_functions : (ℕ → ℕ → ℕ) → ℕ
axiom on_pairs : (ℕ × ℕ) × ℕ → ℕ
axiom everywhere : (ℕ → ℕ) → ℕ

abbrev closed : (ℕ × ℕ) × ℕ → Two → ℕ
closed p one = on_functions plus
closed p two = on_pairs p
closed p (under a) = everywhere (λ n. plus n (closed p a))

data K {ℓ} : Type 0 where

abbrev at_levels : Two → Type 0
at_levels one = K {0}
at_levels two = K {1}
at_levels (under a) = at_levels a

abbrev on_a_line : ((𝕀 → ℕ) → ℕ) → {n : ℕ} → Path ℕ n n → 𝕀 → Two → ℕ
on_a_line along p i one = p i
on_a_line along p i two = 0
on_a_line along p i (under a) = along (λ j. plus (p j) (on_a_line along p i a))

record Top : Type 0 where

axiom to_top : E → Top
axiom of_top : Top → ℕ

data Tree : Type 0 where
  leaf : Tree
  node : ℕ → (ℕ → Tree) → Tree

abbrev at_the_root : Tree → E → ℕ
at_the_root t e = elim e as (λ _. ℕ) [ con n ↦ n | add _ _ ↦ 0 | sub _ _ ↦ 0 | twice _ ↦ 0 | same _ ↦ 0 | neg _ ↦ 0 | var i ↦ elim t as (λ _. ℕ) [ leaf ↦ 0 | node x _ ↦ x ] ]

abbrev keep : {A : Type 0} → Type 0 → A → Type 0
keep T a = T

abbrev says_so : List ℕ → S → Type 0
says_so env (le a b) = Path ℕ (run nat env a) (run nat env b)
says_so env (both p q) = Top
says_so env (given p q) = (h : says_so env p) → keep (says_so env q) h

shut : List ℕ → E → ℕ
shut env e = run nat env e

abbrev says_shut : List ℕ → S → Type 0
says_shut env (le a b) = Le (shut env a) (shut env b)
says_shut env (both p q) = says_shut env p × says_shut env q
says_shut env (given p q) = says_shut env p → says_shut env q

abbrev by_function : (ℕ → ℕ) → E → ℕ
by_function ρ e = elim e as (λ _. ℕ) [ con n ↦ n | add (_ → a) (_ → b) ↦ plus a b | sub (_ → a) _ ↦ a | twice (_ → a) ↦ a | same (_ → a) ↦ a | neg (_ → a) ↦ minus a | var i ↦ ρ i ]

data Snoc {ℓ} (A : Type ℓ) : Type ℓ where
  lin : Snoc A
  snoc : Snoc A → A → Snoc A

abbrev from_the_end {ℓ} : {A : Type ℓ} → A → Snoc A → ℕ → A
from_the_end d lin i = d
from_the_end d (snoc xs x) zero = x
from_the_end d (snoc xs x) (suc i) = from_the_end d xs i

data Op : Type 0 where
  ov : ℕ → Op
  oo : Op → Op → Op

abbrev by_op : {A : Type 0} → A → List A → Op → A
by_op d env (ov i) = nth d env i
by_op d env (oo a b) = any (by_op d env a) (by_op d env b)

abbrev Square : Type 0
Square = (i j : 𝕀) → ℕ [ ]

abbrev pointwise : List (ℕ → ℕ) → Op → ℕ → ℕ
pointwise env (ov i) n = nth minus env i n
pointwise env (oo a b) n = any (pointwise env a) (pointwise env b) n

abbrev arrows {ℓ} : Type ℓ → Snoc (Type ℓ) → Op → Type ℓ
arrows D env (ov i) = from_the_end D env i
arrows D env (oo a b) = arrows D env a → arrows D env b

axiom erased : ℕ → Top
axiom beside : Top → ℕ → ℕ → ℕ

abbrev with_top : List ℕ → Op → ℕ
with_top env (ov i) = nth 0 env i
with_top env (oo a b) = beside (erased (with_top env a)) (with_top env a) (with_top env b)

abbrev rest : List ℕ → List ℕ
rest nil = nil
rest (cons x xs) = xs

abbrev number_first : ℕ → List ℕ → ℕ
number_first zero xs = nth 0 xs 0
number_first (suc i) xs = number_first i (rest xs)

abbrev by_number : List ℕ → Op → ℕ
by_number env (ov i) = number_first i env
by_number env (oo a b) = plus (by_number env a) (by_number env b)

abbrev forward : Snoc ℕ → List ℕ → List ℕ
forward lin xs = xs
forward (snoc ys y) xs = forward ys (cons y xs)

abbrev from_the_start : Snoc ℕ → Op → ℕ
from_the_start env (ov i) = nth 0 (forward env nil) i
from_the_start env (oo a b) = plus (from_the_start env a) (from_the_start env b)

shut_nth : List ℕ → ℕ → ℕ
shut_nth = nth 0

abbrev by_shut : List ℕ → Op → ℕ
by_shut env (ov i) = shut_nth env i
by_shut env (oo a b) = plus (by_shut env a) (by_shut env b)

abbrev two_ways : Two → ℕ
two_ways one = 0
two_ways two = 1
two_ways (under a) = plus (two_ways a) (closed ((0, 0), 0) a)

data C : Type 0 where
  atom : ℕ → C
  mixed : E → Two → C
  cle : E → E → C
  imp : C → C → C
  guard : E → E → C → C

abbrev holds : List ℕ → Snoc (Type 0) → C → Type 0
holds env ts (atom i) = from_the_end ℕ ts i
holds env ts (mixed a b) = Path ℕ (run alike env a) (closed ((0, 0), 0) b)
holds env ts (cle a b) = Le (run nat env a) (run nat env b)
holds env ts (imp p q) = holds env ts p → holds env ts q
holds env ts (guard a b q) = Le (run nat env a) (run nat env b) → holds env ts q

abbrev Held : Type 0 → Type 1
Held G = (vs : List ℕ) × (ts : Snoc (Type 0)) × (c : C) × Path (Type 0) (holds vs ts c) G
"#;

/// What is said of the first declaration of `text` that is not admitted: its errors and its notes. Nothing if all are admitted.
fn told(text: &str) -> String {
    let src = format!("{PRE}\n{text}\n");
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&src, stack);
        let open = |s: &Status| !matches!(s, Status::Admitted | Status::Axiom);
        let Some(d) = c.decls.iter().find(|d| open(&d.status)) else {
            return String::new();
        };
        let errors = d.errors.iter().map(|e| e.message.to_string());
        let notes = d.notes.iter().map(|it| it.1.clone());
        format!("{}: {}", d.name, errors.chain(notes).collect::<String>())
    })
}

#[test]
fn the_expression_that_is_found() {
    let binders = "(R : Ring) (x y : R.C) (n : ℕ) (sum : (ℕ → R.C) → R.C) (f : ℕ → R.C) (p : ℕ × ℕ) (g : ℕ × ℕ → ℕ)";
    for (goal, field, found) in [
        (
            "One R (R.add y (R.neg (R.neg x)))",
            "1",
            "sub (var 0) (neg (var 1))",
        ),
        ("One R (R.add x x)", "1", "twice (var 0)"),
        (
            "One R (R.add (R.lit 3) (R.lit n))",
            "1",
            "add (con 3) (var 0)",
        ),
        (
            "One R (R.add (sum (λ i. f i)) (sum f))",
            "1",
            "twice (var 0)",
        ),
        (
            "One R (run R (cons x (cons y nil)) (neg (var 1)))",
            "1",
            "neg (var 0)",
        ),
        ("One nat (plus (suc n) (suc 1))", "1", "add (var 0) (con 2)"),
        ("One nat (plus (g p) (g (p.0, p.1)))", "1", "twice (var 0)"),
        (
            "(e : E) × Path R.C (run R (cons x (cons (R.neg y) nil)) e) (R.add x (R.neg y))",
            "0",
            "add (var 0) (var 1)",
        ),
        (
            "(e : E) × Path ℕ (by_function (λ i. g (i, n)) e) (plus (g (3, n)) 1)",
            "0",
            "add (var 3) (con 1)",
        ),
        (
            "(a b : E) × (vs : List R.C) × Path R.C (run R vs b) y × Path R.C (run R vs a) (R.add x y)",
            "0",
            "add (var 1) (var 0)",
        ),
        (
            "(vs : List R.C) × (es : E × E) × Path R.C (run R vs es.1) y × Path R.C (run R vs es.0) x",
            "1.0",
            "var 1",
        ),
        (
            "One functions (any (any (λ m. m) minus) (plus n))",
            "1",
            "add (neg (var 0)) (var 1)",
        ),
        ("One doubled (swap (n, 0))", "1", "neg (var 0)"),
        ("One doubled (swap p)", "1", "var 0"),
        (
            "One functions (λ m. any minus minus m)",
            "1",
            "twice (var 0)",
        ),
        (
            "(e : E) × Path ℕ (last n (cons 1 nil) e) (plus n 1)",
            "0",
            "add (var 1) (var 0)",
        ),
    ] {
        let said = told(&format!(
            "mod _ {binders} where\n  abbrev q : {goal}\n  q = reify var\n  is : Path E q.{field} ({found})\n  is = λ _. {found}"
        ));
        assert_eq!(said, "", "{goal}");
    }
}

/// A clause may hand a field to another evaluator, or to the same at other parameters, and may be a function type or a pair of types.
#[test]
fn statements_are_read_over_terms() {
    for (goal, found) in [
        (
            "Le x y → Le (plus y 1) x × Le 0 y",
            "given (le (var 0) (var 1)) (both (le (add (var 1) (con 1)) (var 0)) (le (con 0) (var 1)))",
        ),
        (
            "(h : Le x x) → Le (first y (size h)) x",
            "given (le (var 0) (var 0)) (le (var 1) (var 0))",
        ),
    ] {
        let said = told(&format!(
            "mod _ (x y : ℕ) (size : Le x x → ℕ) where\n  abbrev q : Said ({goal})\n  q = reify var\n  is : Path S q.1 ({found})\n  is = λ _. {found}"
        ));
        assert_eq!(said, "", "{goal}");
    }
    for (goal, of, found) in [
        (
            "(e : E) × Path ℕ (deeper 0 vs e) (plus (plus 1 (minus x)) x)",
            "E",
            "add (neg (var 0)) (var 0)",
        ),
        (
            "(s : S) × Path (Type 0) (says_so vs s) (Path ℕ x 1 → Path ℕ 1 x)",
            "S",
            "given (le (var 0) (con 1)) (le (con 1) (var 0))",
        ),
        ("(e : E) × Path ℕ (run nat vs e) 1", "E", "con 1"),
    ] {
        let said = told(&format!(
            "abbrev q : (x : ℕ) → (vs : List ℕ) × {goal}\nq x = reify var\n\nis : (x : ℕ) → Path {of} (q x).1 ({found})\nis x = λ _. {found}"
        ));
        assert_eq!(said, "", "{goal}");
    }
}

/// A clause and a term are held together up to η, and under binders that the parts do not name. With no atoms there is no list.
#[test]
fn up_to_eta_and_under_binders() {
    for (term, found) in [
        ("on_functions (λ a b. plus a b)", Some("one")),
        ("on_pairs ((p.0.0, p.0.1), p.1)", Some("two")),
        ("everywhere (λ n. plus n (on_pairs p))", Some("under two")),
        ("everywhere (λ n. plus n (on_pairs (p.0, n)))", None),
    ] {
        let goal = format!("(p : (ℕ × ℕ) × ℕ) → (e : Two) × Path ℕ (closed p e) ({term})");
        let is = found.unwrap_or("one");
        let said = told(&format!(
            "abbrev q : {goal}\nq p = reify\n\nis : (p : (ℕ × ℕ) × ℕ) → Path Two (q p).0 ({is})\nis p = λ _. {is}"
        ));
        assert_eq!(said.is_empty(), found.is_some(), "{term}: {said}");
    }
}

/// In turn: a part at a type with one element; a left end, and an evaluator's clauses, written η-expanded; a list whose rest comes first; a part of a lower universe;
/// a look-up that goes by the number first; clauses that meet in one field while nothing reads the next; η at a square.
#[test]
fn the_verdict_goes_by_neither_spelling_nor_order() {
    let binders = "{ℓ} (P : Type ℓ) (x y : ℕ) (f : ℕ → ℕ) (p : ℕ × ℕ) (s : Square)";
    let twice = ("Op", "oo (ov 0) (ov 0)");
    for (goal, field, (of, found)) in [
        (
            "(e : Op) × Path ℕ (with_top (cons x nil) e) (beside (erased y) x x)",
            "0",
            twice,
        ),
        (
            "(e : Op) × Path (ℕ → ℕ) (λ n. by_op f nil e n) (any f f)",
            "0",
            twice,
        ),
        (
            "(e : Op) × Path (ℕ × ℕ) ((by_op p nil e).0, (by_op p nil e).1) (any p p)",
            "0",
            twice,
        ),
        (
            "(vs : List (ℕ → ℕ)) × (e : Op) × Path (ℕ → ℕ) (pointwise vs e) (any f f)",
            "1",
            twice,
        ),
        (
            "(vs : Snoc (Type 0)) × (e : Op) × Path (Type 0) (arrows ℕ vs e) (E → Two)",
            "1",
            ("Op", "oo (ov 0) (ov 1)"),
        ),
        (
            "(vs : Snoc (Type ℓ)) × (e : Op) × Path (Type ℓ) (arrows P vs e) (E → P)",
            "1",
            ("Op", "ov 0"),
        ),
        (
            "(e : Op) × Path ℕ (by_number (cons x (cons y nil)) e) (plus y 0)",
            "0",
            ("Op", "oo (ov 1) (ov 2)"),
        ),
        ("Held (Path ℕ (plus x x) x)", "2", ("C", "atom 0")),
        (
            "(e : Op) × Path Square (λ i j. by_op s nil e i j) (λ i j. any s s i j)",
            "0",
            twice,
        ),
    ] {
        let said = told(&format!(
            "mod _ {binders} where\n  abbrev q : {goal}\n  q = reify (ov, var, atom)\n  is : Path {of} q.{field} ({found})\n  is = λ _. {found}"
        ));
        assert_eq!(said, "", "{goal}");
    }
    let text = "it : (x : ℕ) (h : One nat 1 × Path ℕ x 1) → One nat 1 × Path ℕ x 1\nit x h = first_of (reify var, assumption)";
    assert_eq!(told(text), "");
}

/// In turn: a type former that is applied in part; η where the clause's type waits for a field; one tuple at two types; one line at two numbers of dimensions; a field alone beside a call; one function at two places.
#[test]
fn goals_that_convert_get_one_expression() {
    let text = "data Prod (A B : Type 0) : Type 0 where
axiom Map : (Type 0 → Type 0) → Type 0
axiom At : (A : Type 0) → A → Type 0
axiom some : (A : Type 0) → A
axiom pairs : List ℕ × ℕ → List E × ℕ → ℕ
axiom lines : List ((i : 𝕀) → ((j : 𝕀) → ℕ [ ]) [ ]) → List ((i j : 𝕀) → ℕ [ ]) → ℕ
axiom times : ℕ → ℕ → ℕ
axiom of_two : (ℕ → ℕ) → (ℕ → ℕ) → ℕ
data U : Type 0 where
  uv : ℕ → U
  mp pt : U → U
abbrev el : Snoc (Type 0) → U → Type 0
el ts (uv i) = from_the_end ℕ ts i
el ts (mp a) = Map (Prod (el ts a))
el ts (pt a) = At (el ts a) (some (el ts a))
data I1 : Type 0 where
  i1 : I1
data I2 : Type 0 where
  i2 : I2
abbrev l1 : I1 → List ℕ
l1 i1 = nil
abbrev l2 : I2 → List E
l2 i2 = nil
data W : Type 0 where
  wv wc : ℕ → W
  wp : I1 → I2 → W → W → W
  wl wm : W → W → W
  ws : ℕ → W → W
  w1 : W → W
  w2 : W → W → W
abbrev ew : List ℕ → W → ℕ
ew vs (wv i) = nth 0 vs i
ew vs (wc n) = n
ew vs (wp a b c d) = pairs (l1 a, ew vs c) (l2 b, ew vs d)
ew vs (wl c d) = lines (cons (λ i j. ew vs c) nil) (cons (λ i j. ew vs d) nil)
ew vs (wm c d) = times (ew vs c) (ew vs d)
ew vs (ws n d) = times n (ew vs d)
ew vs (w1 c) = of_two (λ n. ew vs c) (λ n. ew vs c)
ew vs (w2 c d) = of_two (λ n. ew vs c) (λ n. minus (ew vs d))
abbrev OfU : Type 0 → Type 1
OfU T = (ts : Snoc (Type 0)) × (e : U) × Path (Type 0) (el ts e) T
abbrev OfW : ℕ → Type 0
OfW t = (vs : List ℕ) × (e : W) × Path ℕ (ew vs e) t
";
    let both = "(wv 0) (wv 0)";
    for (goal, of, found) in [
        ("OfU (Map (λ B. Prod E B))", "U", "mp (uv 0)".to_string()),
        (
            "OfU (At (ℕ × ℕ) ((some (ℕ × ℕ)).0, (some (ℕ × ℕ)).1))",
            "U",
            "pt (uv 0)".to_string(),
        ),
        (
            "OfW (pairs (nil, minus y) (nil, minus y))",
            "W",
            format!("wp i1 i2 {both}"),
        ),
        (
            "OfW (lines (cons (λ i j. minus y) nil) (cons (λ i j. minus y) nil))",
            "W",
            format!("wl {both}"),
        ),
        ("OfW (times 2 y)", "W", "ws 2 (wv 0)".to_string()),
        ("OfW (of_two minus minus)", "W", "wv 0".to_string()),
    ] {
        let said = told(&format!(
            "{text}mod _ (y : ℕ) where\n  abbrev q : {goal}\n  q = reify (uv, wv)\n  is : Path {of} q.1 ({found})\n  is = λ _. {found}"
        ));
        assert_eq!(said, "", "{goal}");
    }
}

/// The evaluators of a `mutual` block are fields of one value, and each is read.
#[test]
fn two_evaluators_of_one_block_are_read() {
    let said = told(
        "axiom too : Unit {0} × ℕ → Unit {0} × ℕ → Unit {0} × ℕ\naxiom pick : Unit {0} × ℕ → ℕ → ℕ\n\
        axiom p : Unit {0} × ℕ\naxiom n0 : ℕ\ndata G : Type 0 where\n  leaf : G\n  guard : G → G → G\n\
        abbrev mutual\n  ev : G → ℕ\n  ev leaf = n0\n  ev (guard x y) = pick (test x) (ev y)\n  \
        test : G → Unit {0} × ℕ\n  test leaf = p\n  test (guard x y) = too (test x) (test y)\n\
        q : (e : G) × Path ℕ (ev e) (pick p n0)\nq = reify",
    );
    assert_eq!(said, "");
}

/// The ends of `rp e` name `e`, and at a `V` type conversion looks at them. An atom that is met under a dimension is made anew outside it.
#[test]
fn an_evaluator_may_end_in_a_path_at_a_dimension() {
    let text = "data H : Type 0 where
  hp : Two → Two → H
mod _ (A B : Type 0) (eq : Equiv A B) (i : 𝕀) (g : Two → V i A B eq) (lp : (x : V i A B eq) → Path (V i A B eq) x x) where
  abbrev rp : (e : Two) → Path (V i A B eq) (g e) (g e)
  rp one = lp (g one)
  rp two = lp (g two)
  rp (under a) = lp (g (under a))
  abbrev rh : H → V i A B eq
  rh (hp a b) = any (rp a i) (rp b i)
  it : (e : H) × Path (V i A B eq) (rh e) (any (lp (g two) i) (lp (g two) i))
  it = reify";
    assert_eq!(told(text), "");
    let text = "data Z : Type 0 where
  zv : ℕ → Z
  zl : Z → Z
mod _ (along : (𝕀 → ℕ) → ℕ) (p : Path ℕ 0 0) (x : ℕ) where
  abbrev ez : List ℕ → Z → ℕ
  ez vs (zv n) = nth 0 vs n
  ez vs (zl a) = along (λ j. plus (p j) (ez vs a))
  it : (vs : List ℕ) × (e : Z) × Path ℕ (ez vs e) (along (λ j. plus (p j) (hcom 0 1 x [ ])))
  it = reify zv";
    assert_eq!(told(text), "");
}

#[test]
fn levels_dimensions_and_a_type_with_one_element() {
    let text = "abbrev level : (e : Two) × Path (Type 0) (at_levels e) (K {1})\nlevel = reify\n
is_two : Path Two level.0 two\nis_two = λ _. two\n
mod _ (along : (𝕀 → ℕ) → ℕ) (n : ℕ) (p : Path ℕ n n) (i : 𝕀) where
  abbrev line : (e : Two) × Path ℕ (on_a_line along p i e) (along (λ j. plus (p j) (p i)))\n  line = reify
  is_under : Path Two line.0 (under one)\n  is_under = λ _. under one\n
abbrev to_one : Two → ℕ\nto_one one = of_top (to_top (con 0))\nto_one two = 0\nto_one (under a) = 1\n
unit : (e : Two) × Path ℕ (to_one e) (of_top (to_top (con 1)))\nunit = reify";
    assert_eq!(told(text), "");
}

#[test]
fn what_is_refused_says_why() {
    for (goal, list, says) in [
        ("One nat x", "add", "`add` is no name of"),
        ("One nat x", "(← var)", "`← var` is no name of"),
        ("One nat x", "(var, con)", "`con` is no name of"),
        ("One nat x", "zero", "`zero` is no name of"),
        (
            "(e : E) × Path ℕ (last (of_top (to_top e)) nil e) x",
            "var",
            "names its expression more than once",
        ),
        (
            "(vs : List ℕ) × Path (List ℕ) vs vs",
            "var",
            "names another field",
        ),
        (
            "One alike (plus x x)",
            "var",
            "`add` and `sub` both read `plus x x`",
        ),
        (
            "(e : E) × Path ℕ (run nat nil e) (minus x)",
            "var",
            "reads `x`, and it is not among the values",
        ),
        (
            "(e : E) × Path ℕ (run nat nil e) x",
            "var",
            "not used: `same`",
        ),
        (
            "(e : E) × Path ℕ (shut nil e) x",
            "var",
            "is stuck on the field of type `E`",
        ),
        (
            "(vs : List ℕ) × (s : S) × Path (Type 0) (says_shut vs s) (Le x 1)",
            "var",
            "`le` hands an expression to no evaluator that unfolds here",
        ),
        (
            "(vs : List ℕ) × (e : Op) × Path ℕ (by_shut vs e) x",
            "ov",
            "name the look-up in the `unfolding` line",
        ),
        (
            "(e : E) × Path ℕ x (run nat nil e)",
            "var",
            "the right end of a path",
        ),
        (
            "(e : E) × Path ℕ (run nat nil e) 1 × Path ℕ (run nat nil e) 1",
            "var",
            "two paths",
        ),
        (
            "(l : List ℕ) × Path ℕ (nth 0 l 0) x",
            "var",
            "names no constructor of `List ℕ`",
        ),
        (
            "(r : ℕ → ℕ) × (e : E) × Path ℕ (by_function r e) x",
            "var",
            "which is no type of lists",
        ),
        (
            "One nat 1 × Path ℕ x 1",
            "var",
            "`Path ℕ x 1` does not hold by `refl`",
        ),
        (
            "(vs : List ℕ) × (e : E) × Path (List ℕ) (of_numbers vs e) (cons x nil)",
            "var",
            "no type of lists of the evaluator's values",
        ),
        (
            "(p : Path (Type 0) ℕ E) → (e : E) × ((i : 𝕀) → p i [ i = 0 ↦ run nat nil e | i = 1 ↦ con x ])",
            "var",
            "a line of types that varies",
        ),
        (
            "(e : E) × Path ℕ (run nat nil e) (of_top (to_top e))",
            "var",
            "names another field",
        ),
        (
            "(t : Tree) × (e : E) × Path ℕ (at_the_root t e) x",
            "var",
            "`Tree`, which is no type of lists",
        ),
        (
            "(b : Box) × Path ℕ (elim b as (λ _. ℕ) [ box l ↦ nth 0 l 0 ]) x",
            "box",
            "`box` is no name of",
        ),
        (
            "(vs : Snoc ℕ) × (e : Op) × Path ℕ (from_the_start vs e) x",
            "ov",
            "does not give atom 0 the outermost element",
        ),
        (
            "(a b : E) × Path ℕ (run nat nil a) x × Path ℕ (run alike nil b) (plus 1 1)",
            "var",
            "`add` and `sub` both read",
        ),
        ("(e : Two) × Path ℕ (two_ways e) x", "", "not used: `under`"),
        (
            "Said ((n : ℕ) → Le n x)",
            "var",
            "reads `ℕ`, and the list names no constructor of `S`",
        ),
    ] {
        let p = if goal.starts_with("(p ") { "p" } else { "" };
        let said = told(&format!("it : (x : ℕ) → {goal}\nit x {p} = reify {list}"));
        assert!(said.contains(says), "{goal}: {said}");
    }
}

#[test]
fn a_goal_that_is_too_wide_says_so() {
    let goal = format!("{}ℕ{}", "D (".repeat(20), ")".repeat(20));
    let said = told(&format!(
        "abbrev D : Type 0 → Type 0\nD A = A × A\n\nit : {goal}\nit = reify"
    ));
    assert!(said.contains("more than 1000000 fields"), "{said}");
}

#[test]
fn a_universe_tells_two_clauses_apart() {
    let text = "data Low : Type 0 where
  le : E → E → Low

data High : Type 0 where
  eq : E → E → High
  low_high : Low → High → High
  high_high : High → High → High

mod _ (R : Ring) (Le : R.C → R.C → Type 0) (Eq : R.C → R.C → Type 1) where
  abbrev low : List R.C → Low → Type 0
  low ρ (le a b) = Le (run R ρ a) (run R ρ b)

  abbrev high : List R.C → High → Type 1
  high ρ (eq a b) = Eq (run R ρ a) (run R ρ b)
  high ρ (low_high p q) = low ρ p → high ρ q
  high ρ (high_high p q) = high ρ p → high ρ q

  t : (x y : R.C) → (ρ : List R.C) × (s : High) × Path (Type 1) (high ρ s) (Le x y → Eq x y → Eq y x)
  t x y = reify var
";
    assert_eq!(told(text), "");
}

#[test]
fn it_waits_for_its_goal() {
    let by = "axiom by : {t : ℕ} → One nat t → Path ℕ t t\n\n";
    let said = told(&format!("{by}it : Path ℕ 1 1\nit = by (reify var)"));
    assert_eq!(said, "");
    let said = told(&format!("{by}it : ℕ\nit = by (reify var) 0"));
    assert!(said.contains("waits until that is known"), "{said}");
    let text = "axiom later : {A : Type 0} → ((A → ℕ) → A → A → ℕ) → A → ℕ\n
it : Top → ℕ\nit a = later (λ h y z. let q : (e : E) × Path ℕ (run nat (cons (h y) nil) e) (h z) = reify var in 0) a";
    assert_eq!(told(text), "");
    let text = "axiom later : {A : Type 0} → (A → One nat 1) → ℕ\n\nit : ℕ\nit = later {A = _} (λ h. reify var)";
    assert!(!told(text).contains("was called while"));
    let text = "axiom later {ℓ} : (Type ℓ → ℕ) → Type ℓ → ℕ\n
it : Type 1 → ℕ\nit P = later (λ Q. let q : (vs : Snoc (Type 1)) × (e : Op) × Path (Type 1) (arrows P vs e) (Q → P) = reify ov in 0) ℕ";
    assert_eq!(told(text), "");
}

#[test]
fn the_atoms_are_told_unless_all_goes_well() {
    let by = "axiom by : {t : ℕ} (q : One nat t) → Path E q.1 (neg (var 0)) → Path ℕ t t\n\n";
    let it = |t: &str| {
        format!("{by}it : (x : ℕ) → Path ℕ ({t}) ({t})\nit x = by (reify var) (λ _. neg (var 0))")
    };
    let said = told(&it("plus (suc x) x"));
    assert!(said.contains("took as atoms 0: `suc x`, 1: `x`."), "{said}");
    assert!(said.contains("not used: `same`"), "{said}");
    let src = format!("{PRE}\n{}\n", it("minus x"));
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&src, stack);
        let last = c.decls.last().expect("declared");
        assert_eq!((last.status, last.notes.len()), (Status::Admitted, 0));
    });
}

#[test]
fn an_operation_that_has_computed_is_told_beside_the_refusal() {
    let rings = "abbrev pairs : Ring\npairs = record { C = ℕ × ℕ; lit = λ n. (n, n); add = λ a b. (plus a.0 b.0, plus a.1 b.1); neg = λ a. a }\n
abbrev each : Ring\neach = record { C = ℕ → ℕ; lit = λ n m. n; add = λ a b m. plus (a m) (b m); neg = λ a. a }\n
axiom by : (R : Ring) {t : R.C} (q : One R t) → Path E q.1 (con 0) → Path R.C t t\n\naxiom no : Path E (con 1) (con 1)\n\n";
    for (ring, t, body, times) in [
        ("pairs", "pairs.add x y", "(by pairs (reify var) no, 0)", 1),
        ("each", "each.add x y", "(by each (reify var) cc, 0)", 1),
        (
            "each",
            "each.add x y",
            "(let q : One each (each.add x y) × One each (each.add x y) = (reify var, reify var) in by each q.0 no, 0)",
            1,
        ),
        (
            "pairs",
            "pairs.add x y",
            "(let q : One pairs (pairs.add x y) = reify var in by pairs q no, 0)",
            1,
        ),
        // (it is written so; no operation is there; the refusal is of another term, or of another kind)
        ("pairs", "(y.1, x.0)", "(by pairs (reify var) no, 0)", 0),
        ("pairs", "any x y", "(by pairs (reify var) no, 0)", 0),
        (
            "pairs",
            "pairs.add x y",
            "(let q : One pairs (pairs.add x y) = reify var in λ _. pairs.add x y, x)",
            0,
        ),
        (
            "pairs",
            "pairs.add x y",
            "(by pairs (reify var) (no, no), 0)",
            0,
        ),
    ] {
        let said = told(&format!(
            "{rings}it : (x y : {ring}.C) → Path {ring}.C ({t}) ({t}) × ℕ\nit x y = {body}"
        ));
        let told = format!(
            "`reify` read `{t}` as one atom; if an operation computes there, first rewrite it to a copy that does not unfold, as in `simp L (reify …)`"
        );
        assert!(said.contains("took as atoms 0"), "{said}");
        let both = [&*told, "as one atom"].map(|it| said.matches(it).count());
        assert_eq!(both, [times; 2], "{said}");
    }
}

/// A part is read once, however often it stands in the term or in a clause and however many clauses go under a binder to it, and is asked once whether it is a constant.
#[test]
fn the_cost_follows_the_nodes_of_the_term() {
    let nest = |with: &str, deep| (0..deep).fold("x".to_string(), |t, _| format!("{with} ({t})"));
    let src = format!(
        "{PRE}\nabbrev dup : ℕ → ℕ\ndup x = plus x x\n\nabbrev up : Ring\nup = record {{ C = ℕ; lit = λ n. n; add = plus; neg = suc }}\n
parameter : (x : ℕ) → (vs : List ℕ) × (e : E) × Path ℕ (deeper ({0}) vs e) x\nparameter x = reify var\n
shared : (x : ℕ) → One nat ({0})\nshared x = reify var\n\nlong : (x : ℕ) → One up ({1})\nlong x = reify var\n
bound : (x : ℕ) (D : Le x x → Type 0) → Held ((h : Le x x) → {2}D h)\nbound x D = reify (var, atom)\n
abbrev wide : Ring\nwide = record {{ C = ℕ; lit = λ n. n; add = λ a b. any (any (plus a b) 300) 300; neg = minus }}\n
nest : (x : ℕ) → One wide (any (any (plus x (minus x)) 300) 300)\nnest x = reify var\n
lets : (y0 : ℕ) → E\nlets y0 = {3}let q : One nat (plus (any y0 y30) y30) = reify var in q.1\n",
        nest("dup", 12),
        nest("suc", 400),
        "Le x 1 → ".repeat(12),
        String::from_iter((0..30).map(|n| format!("let y{} : ℕ = plus y{n} y{n} in ", n + 1)))
    );
    antt_terms::with_large_stack(move |stack| {
        let c = check_file(&src, stack);
        for d in &c.decls[c.decls.len() - 7..] {
            assert_eq!(d.status, Status::Admitted);
            assert!(d.steps.elaboration < 45_000, "{}", d.steps.elaboration);
        }
    });
}

/// An argument with a large normal form is not computed: in a record with a path, beside a bound variable, in a call that is refused. Nor is one that a call drops. A nest of stuck matches is read once.
/// A function can name a variable by its type alone.
#[test]
fn what_names_no_variable_in_question_is_not_normalized() {
    let text = "abbrev big : {A : Type 0} → ℕ → (A → A) → A → A
big zero s = s
big (suc n) s = big n (λ x. s (s x))

record Laws : Type 0 where
  step : ℕ → ℕ
  law : Path ℕ zero zero

abbrev laws : (ℕ → ℕ) → (Path ℕ zero zero → Path ℕ zero zero) → Laws
laws s r = record { step = big 24 s; law = λ i. big 24 r (λ _. zero) i }

abbrev over : (Laws → ℕ → ℕ → ℕ) → Laws → Ring
over f l = record { C = ℕ; lit = λ n. n; add = f (record { step = l.step; law = λ i. l.law i }); neg = minus }

abbrev law : Laws → Path ℕ zero zero
law l = l.law

abbrev grown : ℕ → Laws → (Path ℕ zero zero → ℕ → ℕ → ℕ) → ℕ → ℕ → ℕ
grown zero l h a b = h (law l) a b
grown (suc n) l h a b = grown n (record { step = λ x. l.step (l.step x); law = l.law }) h a b

abbrev by_grown : Laws → (Path ℕ zero zero → ℕ → ℕ → ℕ) → List ℕ → Op → ℕ
by_grown l h env (ov i) = nth 0 env i
by_grown l h env (oo a b) = grown 24 l h (by_grown l h env a) (by_grown l h env b)

axiom weigh : Two → ℕ

abbrev at_ends : (e : Two) → (Path ℕ (weigh e) (weigh e) → ℕ) → ℕ
at_ends one k = k (λ _. weigh one)
at_ends two k = 0
at_ends (under a) k = 0

abbrev pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n

abbrev preds : ℕ → ℕ → ℕ
preds zero x = x
preds (suc n) x = preds n (pred x)

mod _ (f : Laws → ℕ → ℕ → ℕ) (g : Laws → ℕ) (s : ℕ → ℕ) (r : Path ℕ zero zero → Path ℕ zero zero) (x : ℕ) (D : Laws → Le x x → Type 0) (N : ℕ → Type 0) (l : Laws) (h : Path ℕ zero zero → ℕ → ℕ → ℕ) where
";
    for (goal, says) in [
        (
            "One (over f (laws s r)) (f (laws s r) x (g (laws s r)))",
            "",
        ),
        ("Held ((h : Le x x) → D (laws s r) h)", ""),
        (
            "(vs : List ℕ) × (e : Op) × Path ℕ (by_grown l h vs e) (h l.law x x)",
            "",
        ),
        ("Held ((n : ℕ) → N (grown 24 l h n n))", ""),
        ("Held ((n : ℕ) → N (preds 400 n))", ""),
        (
            "(e : E) × Path ℕ (last (f (laws s r) 0 (of_top (to_top e))) nil e) x",
            "names its expression more than once",
        ),
        (
            "(e : Two) × Path ℕ (at_ends e (λ p. p 0)) 0",
            "names its expression more than once",
        ),
    ] {
        let src = format!("{PRE}\n{text}  it : {goal}\n  it = reify (var, atom, ov)\n");
        antt_terms::with_large_stack(move |stack| {
            let c = check_file(&src, stack);
            let it = c.decls.last().expect("declared");
            let said = String::from_iter(it.errors.iter().map(|e| e.message.to_string()));
            assert_eq!(said.is_empty(), says.is_empty(), "{goal}: {said}");
            assert!(said.contains(says), "{goal}: {said}");
            assert!(it.steps.elaboration < 60_000, "{}", it.steps.elaboration);
        });
    }
}
