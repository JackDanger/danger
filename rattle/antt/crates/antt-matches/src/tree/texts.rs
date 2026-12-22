// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whole functions in antt's own surface text, read by the model's reader and compiled by the whole
//! crate: the texts by which section 4 was attacked (the specification's L/…), each with what it must
//! give. A clause "holds" where its statement's two sides convert at open arguments.

use std::rc::Rc;

use super::compile;
use crate::judge;
use crate::model::read::{Program, Serve};
use crate::model::{M, Model};
use crate::rec;
use crate::text::Function;
use crate::why::Ended;

/// Reads a text into the program, with this crate for the compiler. `Err` has the refusal's variant, or
/// what the reader could not read.
fn read(p: &mut Program, text: &str) -> Result<(), String> {
    let serve: Serve = Rc::new(rec::serve::<Model>);
    let mut compile = |m: &mut Model, f: &Function<M>| {
        compile(m, f).map_err(|ended| match ended {
            Ended::Refused(failed) => failed.into_parts().0.name().to_owned(),
            Ended::Stopped(_) => "stopped".to_owned(),
        })
    };
    let read = p.read(text, &serve, &mut compile);
    // what the reader itself said of a body that it could not read, or of a call that was refused
    match (read, p.m.said_outside.take(), p.m.refused_call.take()) {
        (Err(_), _, Some(call)) => Err(format!("a call: {}", call.into_parts().0.name())),
        (Err(_), Some(said), None) => Err(format!("a body: {said}")),
        (read, _, _) => read,
    }
}

/// A program with these declarations.
fn program(declarations: &str) -> Program {
    let mut p = Program::new();
    read(&mut p, declarations).expect("the declarations are read");
    p
}

/// The statements read so far that do not hold.
fn failing(p: &Program) -> Vec<&str> {
    let failing = p.statements.iter().filter(|(_, holds)| !holds);
    failing.map(|(name, _)| name.as_str()).collect()
}

const NAT: &str = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Fin : ℕ → Type 0 where
  fz : (n : ℕ) → Fin (suc n)
  fs : (n : ℕ) → Fin n → Fin (suc n)
data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
data D : ℕ → Type 0 where
  c0 : (m : ℕ) → D m
  c : (m : ℕ) → D m → D m
data E : ℕ → ℕ → Type 0 where
  e : (k : ℕ) → E k k
  e2 : (a b : ℕ) → E a b → E a b
";

#[test]
fn a_call_in_a_body_moves_the_column_and_the_verdict() {
    // 4.3; L/F1a. With the call: `ind` on column 3 with a reach; in `c`, n° ≔ m; n's patterns go to m's
    // slot by row 5; column 2 is taken.
    let mut p = program(NAT);
    let with_the_call = "
f : (n : ℕ) → (b : Fin n) → D n → ℕ
f n b (c0 m) = zero
f (suc n) (fz k) (c m r) = f (suc n) (fz k) r
f (suc n) (fs k i) (c m r) = zero
cl-0 : (n : ℕ) (b : Fin n) → Id ℕ (f n b (c0 n)) zero
cl-0 n b = refl
cl-1 : (n : ℕ) (r : D (suc n)) → Id ℕ (f (suc n) (fz n) (c (suc n) r)) (f (suc n) (fz n) r)
cl-1 n r = refl
cl-2 : (n : ℕ) (i : Fin n) (r : D (suc n)) → Id ℕ (f (suc n) (fs n i) (c (suc n) r)) zero
cl-2 n i r = refl
";
    assert_eq!(read(&mut p, with_the_call), Ok(()));
    assert!(
        p.statements.len() == 3 && failing(&p).is_empty(),
        "{:?}",
        failing(&p)
    );
    // L/F1b. With `zero` for the call there is no node: m ≔ n, column 1 is taken, and its case `zero`
    // has no clause.
    let without = "
g : (n : ℕ) → (b : Fin n) → D n → ℕ
g n b (c0 m) = zero
g (suc n) (fz k) (c m r) = zero
g (suc n) (fs k i) (c m r) = zero
";
    assert_eq!(read(&mut p, without), Err("MissingCase".to_owned()));
}

#[test]
fn one_set_of_clauses_in_two_orders_gives_terms_that_convert() {
    // L/O3, L/O4, L/O34: `rec` on the last column at the root, so n° ≔ ȳ; beneath the split at `e`, k's
    // slot and m's slot both hold ȳ, which has no slot of its own.
    let mut p = program(
        "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data E2 : ℕ → ℕ → Type 0 where
  e : (k : ℕ) → E2 k k
  e' : (a b : ℕ) → E2 a b
data L : ℕ → Type 0 where
  l0 : L zero
  l1 : (k : ℕ) → L k → L (suc k)
",
    );
    let two_orders = "
f : (n m x : ℕ) → E2 n m → L n → ℕ
f n m zero (e (suc k)) (l1 j v) = f j j zero (e j) v
f n m zero (e zero) l0 = zero
f n (suc c) (suc b) (e k) (l1 j v) = zero
f n zero (suc b) (e k) l0 = zero
f n m x (e' a b) v = zero
g : (n m x : ℕ) → E2 n m → L n → ℕ
g n (suc c) (suc b) (e k) (l1 j v) = zero
g n zero (suc b) (e k) l0 = zero
g n m zero (e (suc k)) (l1 j v) = g j j zero (e j) v
g n m zero (e zero) l0 = zero
g n m x (e' a b) v = zero
cl-0 : (j : ℕ) (v : L j) → Id ℕ (f (suc j) (suc j) zero (e (suc j)) (l1 j v)) (f j j zero (e j) v)
cl-0 j v = refl
cl-2 : (j b : ℕ) (v : L j) → Id ℕ (f (suc j) (suc j) (suc b) (e (suc j)) (l1 j v)) zero
cl-2 j b v = refl
same : (n m x : ℕ) (t : E2 n m) (v : L n) → Id ℕ (f n m x t v) (g n m x t v)
same n m x t v = refl
";
    assert_eq!(read(&mut p, two_orders), Ok(()));
    assert!(
        p.statements.len() == 3 && failing(&p).is_empty(),
        "{:?}",
        failing(&p)
    );
}

const HL: &str = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data ⊤ : Type 0 where
  tt : ⊤
data Fin : ℕ → Type 0 where
  fz : (n : ℕ) → Fin (suc n)
  fs : (n : ℕ) → Fin n → Fin (suc n)
the : (A : Type 0) → A → A
the A x = x
HL : ℕ → Type 0
HL n = elim n as (λ _. Type 0) [ zero ↦ ⊤ | suc (k → h) ↦ ℕ × h ]
";

#[test]
fn a_family_of_types_by_clauses() {
    // L/hl3's own HL: clauses at the goal `Type 0`, with a call in a body
    let mut p = program(HL);
    let by_clauses = "
HL' : ℕ → Type 0
HL' zero = ⊤
HL' (suc n) = ℕ × HL' n
";
    assert_eq!(read(&mut p, by_clauses), Ok(()));
}

#[test]
fn a_tuple_at_a_type_with_no_head_form_is_refused_and_its_two_remedies_are_admitted() {
    // 4.5. Column 2 is the leftmost that qualifies by the text, and its type `HL n` has no head form.
    let mut p = program(HL);
    let get = "
get : (n : ℕ) → HL n → Fin n → ℕ
get n (x , xs) (fz k) = x
get n (x , xs) (fs k i) = get k xs i
";
    assert_eq!(read(&mut p, get), Err("ExpectedRecord".to_owned()));
    // The column that shows n stands first.
    let exchanged = "
get' : (n : ℕ) → Fin n → HL n → ℕ
get' n (fz k) (x , xs) = x
get' n (fs k i) (x , xs) = get' k i xs
cl-1 : (k x : ℕ) (xs : HL k) → Id ℕ (get' (suc k) (fz k) (x , xs)) x
cl-1 k x xs = refl
cl-2 : (k x : ℕ) (xs : HL k) (i : Fin k) → Id ℕ (get' (suc k) (fs k i) (x , xs)) (get' k i xs)
cl-2 k x xs i = refl
false : (k x : ℕ) (xs : HL k) → Id ℕ (get' (suc k) (fz k) (x , xs)) k
false k x xs = refl
";
    assert_eq!(read(&mut p, exchanged), Ok(()));
    assert_eq!(failing(&p), ["false"]);
    // Or n is matched, with an absurd clause at zero.
    let matched = "
get'' : (n : ℕ) → HL n → Fin n → ℕ
get'' zero h i = elim i [ ]
get'' (suc n) (x , xs) (fz k) = x
get'' (suc n) (x , xs) (fs k i) = get'' n xs i
cl-1'' : (k x : ℕ) (xs : HL k) → Id ℕ (get'' (suc k) (x , xs) (fz k)) x
cl-1'' k x xs = refl
cl-2'' : (k x : ℕ) (xs : HL k) (i : Fin k) → Id ℕ (get'' (suc k) (x , xs) (fs k i)) (get'' k xs i)
cl-2'' k x xs i = refl
";
    assert_eq!(read(&mut p, matched), Ok(()));
    assert_eq!(failing(&p), ["false"]);
}

#[test]
fn patterns_that_row_5_sends_on() {
    // L/R5, with the constructors' implicit fields written. r8 and r11 are rightly refused.
    let admitted = [
        "
r1 : (n : ℕ) → D n → ℕ
r1 n (c0 zero) = zero
r1 n (c0 (suc k)) = k
r1 n (c m r) = r1 m r
r1-1 : (k : ℕ) → Id ℕ (r1 (suc k) (c0 (suc k))) k
r1-1 k = refl
r1-2 : (m : ℕ) (r : D m) → Id ℕ (r1 m (c m r)) (r1 m r)
r1-2 m r = refl
",
        "
r2 : (n : ℕ) → D n → ℕ
r2 zero (c0 zero) = zero
r2 (suc a) (c0 (suc b)) = b
r2 n (c m r) = zero
r2-1 : (b : ℕ) → Id ℕ (r2 (suc b) (c0 (suc b))) b
r2-1 b = refl
",
        "
r3 : (n : ℕ) → D n → ℕ
r3 zero (c zero r) = r3 zero r
r3 (suc a) (c (suc b) r) = r3 (suc a) r
r3 n (c0 m) = m
r3-1 : (a : ℕ) (r : D (suc a)) → Id ℕ (r3 (suc a) (c (suc a) r)) (r3 (suc a) r)
r3-1 a r = refl
",
        "
r4 : (n : ℕ) → Fin n → D n → ℕ
r4 n i (c0 zero) = elim i [ ]
r4 n i (c0 (suc k)) = k
r4 n i (c m r) = zero
r4-1 : (k : ℕ) (i : Fin (suc k)) → Id ℕ (r4 (suc k) i (c0 (suc k))) k
r4-1 k i = refl
",
        "
r6 : (a b : ℕ) → E a b → ℕ
r6 a b (e zero) = zero
r6 a b (e (suc k)) = k
r6 a b (e2 a2 b2 t) = zero
r6-1 : (k : ℕ) → Id ℕ (r6 (suc k) (suc k) (e (suc k))) k
r6-1 k = refl
",
        "
r7 : (a b : ℕ) → E a b → ℕ
r7 (suc x) (suc y) (e k) = x
r7 zero zero (e k) = zero
r7 a b (e2 a2 b2 t) = zero
r7-0 : (x : ℕ) → Id ℕ (r7 (suc x) (suc x) (e (suc x))) x
r7-0 x = refl
",
        "
r10 : (a b : ℕ) → E a b → Fin a → ℕ
r10 a b (e k) (fz j) = k
r10 a b (e k) (fs j i) = k
r10 zero b (e2 a2 b2 t) i = elim i [ ]
r10 (suc a) b (e2 a2 b2 t) i = zero
r10-0 : (j : ℕ) → Id ℕ (r10 (suc j) (suc j) (e (suc j)) (fz j)) (suc j)
r10-0 j = refl
",
    ];
    for text in admitted {
        let mut p = program(NAT);
        assert_eq!(read(&mut p, text), Ok(()), "{text}");
        assert!(
            !p.statements.is_empty() && failing(&p).is_empty(),
            "{text} {:?}",
            failing(&p)
        );
    }
    let refused = [
        "
r8 : (n : ℕ) → Vec ℕ n → D n → ℕ
r8 n v (c0 zero) = zero
r8 n nil (c0 (suc k)) = k
r8 n (cons j x t) (c0 (suc k)) = x
r8 n v (c m r) = zero
",
        "
r11 : (a b : ℕ) → E a b → ℕ
r11 (suc x) y (e zero) = x
r11 zero y (e k) = zero
r11 a b (e2 a2 b2 t) = zero
",
    ];
    for text in refused {
        let mut p = program(NAT);
        assert_eq!(read(&mut p, text), Err("Unreachable".to_owned()), "{text}");
    }
}

#[test]
fn the_worked_example_of_section_4() {
    let mut p = program(NAT);
    let lookup = "
lookup : (A : Type 0) (n : ℕ) → Vec A n → Fin n → A
lookup A n (cons m x xs) (fz k) = x
lookup A n (cons m x xs) (fs k i) = lookup A m xs i
";
    assert_eq!(read(&mut p, lookup), Err("MissingCase".to_owned()));
    let with_the_absurd_clause = "
lookup' : (A : Type 0) (n : ℕ) → Vec A n → Fin n → A
lookup' A n nil i = elim i [ ]
lookup' A n (cons m x xs) (fz k) = x
lookup' A n (cons m x xs) (fs k i) = lookup' A m xs i
cl-1 : (A : Type 0) (m : ℕ) (x : A) (xs : Vec A m) → Id A (lookup' A (suc m) (cons m x xs) (fz m)) x
cl-1 A m x xs = refl
cl-2 : (A : Type 0) (m : ℕ) (x : A) (xs : Vec A m) (i : Fin m) → Id A (lookup' A (suc m) (cons m x xs) (fs m i)) (lookup' A m xs i)
cl-2 A m x xs i = refl
";
    assert_eq!(read(&mut p, with_the_absurd_clause), Ok(()));
    assert!(
        p.statements.len() == 2 && failing(&p).is_empty(),
        "{:?}",
        failing(&p)
    );
}

#[test]
fn row_6_a_constructor_pattern_at_a_component_opens_the_variable() {
    // `a ≔ p.0` by Field; the patterns on a meet a component of the live p: p is opened as a node of the
    // tree, the patterns go to the component's slot, and it is split.
    let mut p = program(NAT);
    let text = "
data At : ℕ → ℕ → Type 0 where
  atp : (a b : ℕ) → At a b
ap4 : (p : ℕ × ℕ) → At (p.0) (p.1) → ℕ
ap4 p (atp zero b) = b
ap4 p (atp (suc a) b) = a
cl-0 : (b : ℕ) → Id ℕ (ap4 (zero , b) (atp zero b)) b
cl-0 b = refl
cl-1 : (a b : ℕ) → Id ℕ (ap4 (suc a , b) (atp (suc a) b)) a
cl-1 a b = refl
";
    assert_eq!(read(&mut p, text), Ok(()));
    assert!(
        p.statements.len() == 2 && failing(&p).is_empty(),
        "{:?}",
        failing(&p)
    );
}

#[test]
fn law_2_at_a_tuple_pattern_whose_slot_becomes_a_live_variable_at_the_instance() {
    // 4.7's run text L2-law: t n z (c (p , r)) fz = p at W (h a z), a in Γ. At the base the field's value
    // `h a z` is no variable; at a := zero it IS z. Row 1 opens nothing at either, so the later
    // `n ≔ zero` binds (z) at both, and the base's term at the instance converts with the instance's.
    let mut p = program(
        "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data W : (ℕ × ℕ) → Type 0 where
  c : (w : ℕ × ℕ) → W w
data Fz : ℕ → Type 0 where
  fz : Fz zero
h : ℕ → (ℕ × ℕ) → (ℕ × ℕ)
h a p = elim a as (λ _. ℕ × ℕ) [ zero ↦ p | suc (k → hk) ↦ (p.1 , p.0) ]
",
    );
    let text = "
ti : (n : ℕ) (z : ℕ × ℕ) → W (h zero z) → Fz n → ℕ
ti n z (c (p , r)) fz = p
ti-cl : (z : ℕ × ℕ) → Id ℕ (ti zero z (c z) fz) (z.0)
ti-cl z = refl
mod _ (a : ℕ) where
  tb : (n : ℕ) (z : ℕ × ℕ) → W (h a z) → Fz n → ℕ
  tb n z (c (p , r)) fz = p
  tb-cl : (z : ℕ × ℕ) → Id ℕ (tb zero z (c (h a z)) fz) ((h a z).0)
  tb-cl z = refl
";
    assert_eq!(read(&mut p, text), Ok(()));
    assert!(
        p.statements.len() == 2 && failing(&p).is_empty(),
        "{:?}",
        failing(&p)
    );
    let (base, instance) = (p.value("tb").unwrap(), p.value("ti").unwrap());
    let (a, zero) = (p.outer("a").unwrap(), p.term("zero", None).unwrap());
    let ty = p
        .functions
        .iter()
        .find(|(name, _)| name == "ti")
        .unwrap()
        .1
        .ty;
    let Ok(at_sigma) = p.m.instance(base, &[(a, zero)]) else {
        panic!("stopped")
    };
    let Ok(law) = judge::converts(&mut p.m, at_sigma, instance, ty) else {
        panic!("stopped")
    };
    assert!(law.is_ok());
}

#[test]
fn what_the_text_owes_at_a_tuple_and_at_a_split() {
    let refusals = [
        // L/tup, p1 has a flat type of three parts; here the arity differs the other way
        ("p3 : (ℕ × ℕ) → ℕ\np3 (a , b , c) = c\n", "TupleArity"),
        ("p5 : ℕ → ℕ\np5 (a , b) = a\n", "ExpectedRecord"),
        ("p6 : (ℕ × ℕ) → ℕ\np6 zero = zero\n", "NotData"),
        // L/tup, q2
        (
            "q2 : ℕ → ℕ\nq2 zero = zero\nq2 (suc a b) = a\n",
            "ConstructorArity",
        ),
        // L/d2, a4
        ("a4 : ℕ → ℕ\na4 x = zero\na4 y = zero\n", "Overlap"),
        (
            "n1 : ℕ → ℕ\nn1 zero = zero\nn1 (a , b) = zero\n",
            "NotExactSplit",
        ),
        (
            "n2 : ℕ → ℕ\nn2 zero = zero\nn2 (suc n) = n\nn2 x = x\n",
            "CoversNothing",
        ),
        ("m1 : ℕ → ℕ\nm1 zero = zero\n", "MissingCase"),
    ];
    for (text, refusal) in refusals {
        let mut p = program(NAT);
        assert_eq!(read(&mut p, text), Err(refusal.to_owned()), "{text}");
    }
}

#[test]
fn law_2_where_a_slot_further_left_becomes_the_variable_that_row_5_seeks_a_slot_for() {
    // `rec` on the last column, so m° ≔ ȳ, which has no slot of its own. In the case `c`: n° ≔ g k, then
    // k ≔ ȳ. So n's slot holds `g ȳ`, and m's and k's hold ȳ. The patterns on k go to ȳ by row 5. At
    // g := λ x. x, n's slot IS ȳ too. Were ȳ given the leftmost slot that holds it, it would stand after
    // b's column at the base and before it at the instance, and the two trees would split in two orders.
    let mut p = program(
        "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data Bool : Type 0 where
  true : Bool
  false : Bool
data E (g : ℕ → ℕ) : ℕ → ℕ → Type 0 where
  c : (k : ℕ) → E g (g k) k
  c' : (a b : ℕ) → E g a b
data L : ℕ → Type 0 where
  l0 : L zero
  l1 : (k : ℕ) → L k → L (suc k)
idn : ℕ → ℕ
idn x = x
",
    );
    let text = "
fi : (n : ℕ) (b : Bool) (m : ℕ) → E idn n m → L m → ℕ
fi n true m (c (suc j)) (l1 i v) = fi (idn i) true i (c i) v
fi n true m (c zero) l0 = zero
fi n false m (c (suc j)) (l1 i v) = i
fi n false m (c zero) l0 = zero
fi n b m (c' x y) v = zero
mod _ (g : ℕ → ℕ) where
  fb : (n : ℕ) (b : Bool) (m : ℕ) → E g n m → L m → ℕ
  fb n true m (c (suc j)) (l1 i v) = fb (g i) true i (c i) v
  fb n true m (c zero) l0 = zero
  fb n false m (c (suc j)) (l1 i v) = i
  fb n false m (c zero) l0 = zero
  fb n b m (c' x y) v = zero
  cl-0 : (i : ℕ) (v : L i) → Id ℕ (fb (g (suc i)) true (suc i) (c (suc i)) (l1 i v)) (fb (g i) true i (c i) v)
  cl-0 i v = refl
  cl-2 : (i : ℕ) (v : L i) → Id ℕ (fb (g (suc i)) false (suc i) (c (suc i)) (l1 i v)) i
  cl-2 i v = refl
";
    assert_eq!(read(&mut p, text), Ok(()));
    assert!(
        p.statements.len() == 2 && failing(&p).is_empty(),
        "{:?}",
        failing(&p)
    );
    let (base, instance) = (p.value("fb").unwrap(), p.value("fi").unwrap());
    let (g, idn) = (p.outer("g").unwrap(), p.value("idn").unwrap());
    let ty = p
        .functions
        .iter()
        .find(|(name, _)| name == "fi")
        .unwrap()
        .1
        .ty;
    let Ok(at_sigma) = p.m.instance(base, &[(g, idn)]) else {
        panic!("stopped")
    };
    let Ok(law) = judge::converts(&mut p.m, at_sigma, instance, ty) else {
        panic!("stopped")
    };
    assert!(law.is_ok());
}

#[test]
fn a_tuple_and_a_constructor_on_one_slot_lose_no_clause() {
    // In the case `c3`, m ≔ n, and the first clause's `zero` goes by row 5 to n's slot, at which that
    // clause wrote a tuple. The other clauses fill every case, so nothing else would notice.
    let mut p = program(NAT);
    let text = "
data D3 : ℕ → Type 0 where
  c3 : (m : ℕ) → D3 m
  c4 : (m : ℕ) → D3 m
f : (n : ℕ) → D3 n → ℕ
f (a , b) (c3 zero) = zero
f zero (c3 m) = zero
f (suc k) (c3 m) = k
f n (c4 m) = m
";
    assert_eq!(read(&mut p, text), Err("ExpectedRecord".to_owned()));
}

#[test]
fn a_name_beside_a_tuple_reads_the_record() {
    // 8.1: "one that writes a name or a blank there has blanks at them, and its name's slot reads ⟨c̄⟩"
    let mut p = program(NAT);
    let text = "
g : (ℕ × ℕ) → ℕ → (ℕ × ℕ)
g q zero = q
g (a , b) (suc k) = (b , a)
cl-0 : (q : ℕ × ℕ) → Id (ℕ × ℕ) (g q zero) q
cl-0 q = refl
cl-1 : (a b k : ℕ) → Id (ℕ × ℕ) (g (a , b) (suc k)) (b , a)
cl-1 a b k = refl
";
    assert_eq!(read(&mut p, text), Ok(()));
    assert!(
        p.statements.len() == 2 && failing(&p).is_empty(),
        "{:?}",
        failing(&p)
    );
}

#[test]
fn row_6_holds_at_an_open_variable() {
    let mut p = program(NAT);
    let text = "
data E1 : ℕ → Type 0 where
  c1 : (m : ℕ) → E1 m
f : (z : ℕ × ℕ) → E1 (z.0) → ℕ
f z (c1 zero) = zero
f z (c1 (suc k)) = k
cl-0 : (b : ℕ) → Id ℕ (f (zero , b) (c1 zero)) zero
cl-0 b = refl
cl-1 : (k b : ℕ) → Id ℕ (f (suc k , b) (c1 (suc k))) k
cl-1 k b = refl
";
    assert_eq!(read(&mut p, text), Ok(()));
    assert!(
        p.statements.len() == 2 && failing(&p).is_empty(),
        "{:?}",
        failing(&p)
    );
}

#[test]
fn the_cycles_search_passes_over_another_live_variable() {
    // 7.4. In `t ≃ nd u t` the field u stands after t, so it does not live before t; it IS a live variable other than
    // t, and is passed over; the next field IS t.
    let mut p = program(NAT);
    let by_an_argument = "
data ⊥ : Type 0 where
data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a
data T : Type 0 where
  lf : T
  nd : T → T → T
ne : (t u : T) → Eq T t (nd u t) → ⊥
ne t u w = elim w [ ]
";
    assert_eq!(read(&mut p, by_an_argument), Ok(()));
    // Where the other variable is the constructor's own field, no order of the arguments would help.
    let by_a_field = "
data Sub : T → T → Type 0 where
  sub : (x y : T) → Sub x (nd y x)
ne' : (t : T) → Sub t t → ⊥
ne' t s = elim s [ ]
";
    assert_eq!(read(&mut p, by_a_field), Ok(()));
    // A field that is none of the kinds still ends the search.
    let stuck = "
ne'' : (g : T → T) (t : T) → Eq T t (nd (g t) t) → ⊥
ne'' g t w = elim w [ ]
";
    assert!(matches!(read(&mut p, stuck), Err(why) if why.starts_with("Stuck.")));
}

#[test]
fn a_column_at_which_no_call_can_descend_is_not_asked_for_its_type() {
    // 11.3, 1 before 3. At column 2 the call's text is a proper part of the pattern at no X (`λ x. x` against `suc q`;
    // `pt n` against `zero`), so the column is no candidate, and that its type has no head form at the root refuses
    // nothing. The recursion is on column 3.
    let mut p = program(NAT);
    let by_a_field = "
T : ℕ → Type 0
T zero = ℕ → ℕ
T (suc n) = ℕ
data P : Type 0 where
  mk : (n : ℕ) → T n → P
pn : P → ℕ
pn (mk n g) = n
f : (p : P) → T (pn p) → ℕ → ℕ
f (mk zero g) q zero = zero
f (mk zero g) q (suc k) = zero
f (mk (suc a) y) zero zero = zero
f (mk (suc a) y) (suc q) zero = zero
f (mk (suc a) y) zero (suc k) = zero
f (mk (suc a) y) (suc q) (suc k) = f (mk zero (λ x. x)) (λ x. x) k
cl-6 : (a y q k : ℕ) → Id ℕ (f (mk (suc a) y) (suc q) (suc k)) (f (mk zero (λ x. x)) (λ x. x) k)
cl-6 a y q k = refl
";
    assert_eq!(read(&mut p, by_a_field), Ok(()));
    let by_the_first_column = "
pt : (n : ℕ) → T (suc n)
pt n = zero
g : (n : ℕ) → T n → ℕ → ℕ
g zero h k = zero
g (suc n) zero zero = zero
g (suc n) zero (suc k) = g (suc n) (pt n) k
g (suc n) (suc y) k = zero
cl-3 : (n k : ℕ) → Id ℕ (g (suc n) zero (suc k)) (g (suc n) (pt n) k)
cl-3 n k = refl
";
    assert_eq!(read(&mut p, by_the_first_column), Ok(()));
    assert!(
        p.statements.len() == 2 && failing(&p).is_empty(),
        "{:?}",
        failing(&p)
    );
    // A column at which the call does descend by the text is asked, and is refused.
    let asked = "
h : (n : ℕ) → T n → ℕ
h zero g = zero
h (suc n) zero = zero
h (suc n) (suc y) = h (suc n) y
";
    assert_eq!(read(&mut p, asked), Err("NotData".to_owned()));
}

#[test]
fn columns_whose_types_a_later_column_would_show() {
    // f2 has a tuple in every clause, of another arity in each case; f3 a constructor in every clause. Column 2
    // qualifies by the text and has no head form: refused. With the column that shows n first: admitted.
    let mut p = program(NAT);
    let families = "
U : ℕ → Type 0
U n = elim n as (λ _. Type 0) [ zero ↦ ℕ × ℕ | suc (k → h) ↦ ℕ × ℕ × ℕ ]
W : ℕ → Type 0
W n = elim n as (λ _. Type 0) [ zero ↦ ℕ | suc (k → h) ↦ ℕ ]
";
    assert_eq!(read(&mut p, families), Ok(()));
    let f2 = "
f2 : (n : ℕ) → U n → Vec ℕ n → ℕ
f2 n (a , b) nil = a
f2 n (a , b , d) (cons k y t) = d
";
    assert_eq!(read(&mut p, f2), Err("ExpectedRecord".to_owned()));
    let f3 = "
f3 : (n : ℕ) → W n → Vec ℕ n → ℕ
f3 n zero nil = zero
f3 n (suc x) nil = x
f3 n zero (cons k y t) = y
f3 n (suc x) (cons k y t) = x
";
    assert_eq!(read(&mut p, f3), Err("NotData".to_owned()));
    let exchanged = "
f2' : (n : ℕ) → Vec ℕ n → U n → ℕ
f2' n nil (a , b) = a
f2' n (cons k y t) (a , b , d) = d
f2-0 : (a b : ℕ) → Id ℕ (f2' zero nil (a , b)) a
f2-0 a b = refl
f2-1 : (a b d k y : ℕ) (t : Vec ℕ k) → Id ℕ (f2' (suc k) (cons k y t) (a , b , d)) d
f2-1 a b d k y t = refl
f3' : (n : ℕ) → Vec ℕ n → W n → ℕ
f3' n nil zero = zero
f3' n nil (suc x) = x
f3' n (cons k y t) zero = y
f3' n (cons k y t) (suc x) = x
f3-1 : (x : ℕ) → Id ℕ (f3' zero nil (suc x)) x
f3-1 x = refl
f3-2 : (k y : ℕ) (t : Vec ℕ k) → Id ℕ (f3' (suc k) (cons k y t) zero) y
f3-2 k y t = refl
";
    assert_eq!(read(&mut p, exchanged), Ok(()));
    assert!(
        p.statements.len() == 4 && failing(&p).is_empty(),
        "{:?}",
        failing(&p)
    );
}

#[test]
fn absurd_clauses() {
    let mut p = program(NAT);
    // L/d2, a3: m ≔ x leaves x's slot direct: an absurd split of x, both of whose cases are refuted.
    // L/R5, r9: the one case of `Id ℕ n (suc n)` is refuted by a cycle. (The column at `One` is for the
    // reader's sake, which takes a definition whose one clause has variables alone for a λ.)
    let admitted = "
data G : Fin zero → Type 0 where
  g0 : (x : Fin zero) → G x
a3 : (x : Fin zero) → G x → ℕ
a3 x (g0 m) = elim x [ ]
data One : Type 0 where
  one : One
r9 : One → (n : ℕ) → Id ℕ n (suc n) → ℕ
r9 one n q = elim q [ ]
";
    assert_eq!(read(&mut p, admitted), Ok(()));
    // every case of an absurd split must be refuted
    let missing = "
b1 : One → (n : ℕ) → Fin n → ℕ
b1 one n i = elim i [ ]
";
    assert_eq!(read(&mut p, missing), Err("MissingCase".to_owned()));
}

#[test]
fn a_tuple_at_a_type_with_no_head_form_is_refused_at_a_direct_slot_and_at_an_indirect_one() {
    let mut p = program(HL);
    // 4.5: k's slot is direct.
    let direct = "
data Eq (A : Type 0) (a : A) : A → Type 0 where
  rfl : Eq A a a
w : (n : ℕ) (h k : HL n) → Eq (HL n) h k → ℕ
w n h (x , xs) rfl = x
";
    assert_eq!(read(&mut p, direct), Err("ExpectedRecord".to_owned()));
    // 4.7: the field h is solved by k, so its slot is indirect, and holds k : HL n.
    let indirect = "
data P (n : ℕ) : HL n → Type 0 where
  mk : (h : HL n) → P n h
v : (n : ℕ) (k : HL n) → P n k → ℕ
v n k (mk (x , xs)) = x
";
    assert_eq!(read(&mut p, indirect), Err("ExpectedRecord".to_owned()));
    // With n shown first both are admitted, and it does not matter on which of the two variables that `rfl` makes one
    // the author writes the tuple.
    let shown = "
f : (n : ℕ) → Fin n → (h k : HL n) → Eq (HL n) h k → ℕ
f n (fz j) (x , xs) k rfl = x
f n (fs j i) (x , xs) k rfl = x
g : (n : ℕ) → Fin n → (h k : HL n) → Eq (HL n) h k → ℕ
g n (fz j) h (x , xs) rfl = x
g n (fs j i) h (x , xs) rfl = x
cl-0 : (j x : ℕ) (xs : HL j) → Id ℕ (f (suc j) (fz j) (x , xs) (x , xs) rfl) x
cl-0 j x xs = refl
cl-0' : (j x : ℕ) (xs : HL j) → Id ℕ (g (suc j) (fz j) (x , xs) (x , xs) rfl) x
cl-0' j x xs = refl
";
    assert_eq!(read(&mut p, shown), Ok(()));
    assert!(
        p.statements.len() == 2 && failing(&p).is_empty(),
        "{:?}",
        failing(&p)
    );
}
