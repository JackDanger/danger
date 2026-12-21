// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Section 13 on the model, from antt's own surface text: the section's worked example, the examples of its notes, and
//! the texts by which the stand-in for this section was shown to flip.
//!
//! Each function is compiled by the whole crate with [`Model::states`] and [`Model::tests_leaves`] set. So at each leaf the
//! clause is checked twice: over the leaf itself (20.7), and, walked from its text, over a Λ of its own, which is then held
//! to the leaf (13.8). Once the function is compiled the reader asks each question of the compiled term
//! (`Program::leaves`, `Program::confirmed`); a question that fails is an `Err`. What a check could not make is in
//! `Model::silent`, and refuses nothing.

use std::rc::Rc;

use crate::model::read::{Program, Serve};
use crate::model::{M, Model};
use crate::rec;
use crate::sem::Check;
use crate::text::Function;
use crate::tree::compile;
use crate::why::Ended;

/// Reads a text into the program, every clause stated. `Err` has the refusal's variant, or what the reader could
/// not read.
fn read(p: &mut Program, text: &str) -> Result<(), String> {
    (p.m.states, p.m.tests_leaves) = (true, true);
    let serve: Serve = Rc::new(rec::serve::<Model>);
    let mut compile = |m: &mut Model, f: &Function<M>| {
        compile(m, f).map_err(|ended| match ended {
            Ended::Refused(failed) => failed.into_parts().0.name().to_owned(),
            Ended::Stopped(_) => "stopped".to_owned(),
        })
    };
    let read = p.read(text, &serve, &mut compile);
    match (read, p.m.said_outside.take(), p.m.refused_call.take()) {
        (Err(_), _, Some(call)) => Err(format!("a call: {}", call.into_parts().0.name())),
        (Err(_), Some(said), None) => Err(format!("a body: {said}")),
        (read, _, _) => read,
    }
}

const DECLARATIONS: &str = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data ⊤ : Type 0 where
  tt : ⊤
data Fin : ℕ → Type 0 where
  fz : (n : ℕ) → Fin (suc n)
  fs : (n : ℕ) → Fin n → Fin (suc n)
data Vec (A : Type 0) : ℕ → Type 0 where
  nil : Vec A zero
  cons : (n : ℕ) → A → Vec A n → Vec A (suc n)
data E : ℕ → ℕ → Type 0 where
  c : (m : ℕ) → E m m
";

/// The declarations, then `text`; what was said, and for each clause: its function, its number, whether its question
/// holds, and the length of its Λ.
fn stated(text: &str) -> (Result<(), String>, Vec<(String, u32, bool, usize)>) {
    let mut p = Program::new();
    read(&mut p, DECLARATIONS).expect("the declarations are read");
    let said = read(&mut p, text);
    assert!(p.m.silent.is_empty(), "{:?}", p.m.silent);
    (said, p.confirmed)
}

/// Every clause of `text` is stated and holds; the lengths of the Λs, clause by clause.
fn lengths(text: &str) -> Vec<usize> {
    let (said, confirmed) = stated(text);
    assert_eq!(said, Ok(()));
    assert!(confirmed.iter().all(|c| c.2), "{confirmed:?}");
    confirmed.iter().map(|c| c.3).collect()
}

#[test]
fn a_function_with_no_index_is_stated_clause_by_clause() {
    // x₀ ; and x₀ n: the field is appended, and nothing stands after x₀ to be copied.
    let text = "
pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n
";
    assert_eq!(lengths(text), [1, 2]);
}

#[test]
fn a_later_column_gets_a_copy_at_the_constructor() {
    // 13.3, "Without it R1 fails": `f (suc n) v` at `(x : ℕ) → Vec ℕ x → ℕ`: x₀ v₀ n v₁, v₁ : Vec ℕ (suc n).
    let text = "
f : (x : ℕ) → Vec ℕ x → ℕ
f zero v = zero
f (suc n) v = n
";
    assert_eq!(lengths(text), [3, 4]);
}

#[test]
fn the_sections_worked_example() {
    // Λ = x₀ b₀ e₀ y₀ b₁ e₁ n b₂ e₂ m₀ e₃ m₁.
    let text = "
k : (x b : ℕ) → E b x → ℕ
k zero b e = zero
k (suc zero) b e = zero
k (suc (suc n)) b (c m) = m
";
    assert_eq!(lengths(text)[2], 12);
}

#[test]
fn a_binder_before_the_scrutinee_is_solved() {
    // The notes' example 1: Λ = A n₀ b₀ v₀ m a₀ t₀ b₁ v₁ a₁ t₁.
    let text = "
keep : (A : Type 0) (n : ℕ) (b : Fin n) → Vec A n → Fin n
keep A n b nil = b
keep A n b (cons m a t) = b
";
    assert_eq!(lengths(text)[1], 11);
}

#[test]
fn a_recursive_function_is_stated_with_its_calls_opaque() {
    let text = "
plus : ℕ → ℕ → ℕ
plus zero m = m
plus (suc n) m = suc (plus n m)
";
    assert_eq!(lengths(text), [3, 4]);
}

const MORE: &str = "
data D : ℕ → Type 0 where
  d : (k : ℕ) → D (suc k)
data D2 : ℕ → ℕ → Type 0 where
  d0 : (m : ℕ) → D2 m m
  d1 : (m k : ℕ) → D2 m k → D2 m k
data E2 : ℕ × ℕ → Type 0 where
  c2 : (m : ℕ) → E2 (zero , m)
data E3 : ℕ → ℕ → ℕ → Type 0 where
  c3 : (m : ℕ) → E3 m m m
data Le : ℕ → ℕ → Type 0 where
  z≤ : (n : ℕ) → Le zero n
  s≤ : (m n : ℕ) → Le m n → Le (suc m) (suc n)
data Bool : Type 0 where
  true : Bool
  false : Bool
data S¹ : Type 0 where
  base : S¹
  loop : (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
cz : ℕ → ℕ
cz n = zero
kk : ℕ → ℕ → ℕ
kk a n = a
pr : ℕ → ℕ
pr zero = zero
pr (suc n) = n
";

/// The declarations and [`MORE`], then `text`, which is admitted with every question confirmed. The program, with what was
/// noted of `text` alone.
fn with_more(text: &str) -> Program {
    let mut p = Program::new();
    read(&mut p, DECLARATIONS).expect("the declarations are read");
    read(&mut p, MORE).expect("more declarations are read");
    p.confirmed.clear();
    p.leaves.clear();
    p.m.silent.clear();
    // (the model asks a question by putting the whole compiled value for the opaque variable: dear at a long Λ)
    p.m.fuel = 2_000_000_000;
    assert_eq!(read(&mut p, text), Ok(()), "{text}");
    p
}

/// No check is silent of `text`. For each clause that the oracle states: its number, and the length of its Λ.
fn held(text: &str) -> Vec<(u32, usize)> {
    let p = with_more(text);
    assert!(p.m.silent.is_empty(), "{text}: {:?}", p.m.silent);
    // 20.7's test is made of the same clauses.
    let at_the_leaves: Vec<u32> = p.leaves.iter().map(|c| c.1).collect();
    let stated: Vec<u32> = p.confirmed.iter().map(|c| c.1).collect();
    assert_eq!(at_the_leaves, stated, "{text}");
    p.confirmed.iter().map(|c| (c.1, c.3)).collect()
}

/// Of which clauses of `text` the oracle is silent, and why; 20.7's test is silent of none, and holds of every clause.
fn silent(text: &str) -> Vec<(u32, String)> {
    let p = with_more(text);
    assert!(p.m.silent.iter().all(|s| s.0 == Check::TheClause));
    assert!(!p.leaves.is_empty() && p.leaves.iter().all(|c| c.2));
    (p.m.silent.iter()).map(|s| (s.1.0, s.2.clone())).collect()
}

#[test]
fn a_solution_that_spells_its_own_variable_needs_no_witness() {
    // The notes' example 2: Λ = f g n₀ x₀ m₀ x₁ m₁, σ : n , m ↦ g (f n₀). The unit type has η.
    let text = "
t1 : (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E n (g (f n)) → ℕ
t1 f g n (c m) = m
";
    assert_eq!(held(text), [(0, 7)]);
}

/// Law 1 of a DECLARATION. The stand-in for this section asked of a normal form whether it MENTIONS a variable: it
/// refused the first of each pair ("an index equation is cyclic") and admitted the second, though the types convert.
#[test]
fn a_verdict_does_not_hang_on_how_an_index_is_spelled() {
    let pairs = [
        (
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E n (g (f n)) → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E n (g u) → ℕ",
            "t1 u f g n (c m) = m",
        ),
        (
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E (g (f n)) n → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n : ℕ) → E (g u) n → ℕ",
            "t1 u f g n (c m) = m",
        ),
        (
            "(n : ℕ) → E n (cz n) → ℕ",
            "(n : ℕ) → E n zero → ℕ",
            "t1 n (c m) = m",
        ),
        (
            "(b : ℕ) (n : ℕ) → E n (kk b n) → ℕ",
            "(b : ℕ) (n : ℕ) → E n b → ℕ",
            "t1 b n (c m) = m",
        ),
        (
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n k : ℕ) → E3 n k (g (f k)) → ℕ",
            "(u : Unit) (f : ℕ → Unit) (g : Unit → ℕ) (n k : ℕ) → E3 n k (g u) → ℕ",
            "t1 u f g n k (c3 m) = m",
        ),
    ];
    for (spelled, plain, clause) in pairs {
        let spelled = held(&format!("t1 : {spelled}\n{clause}\n"));
        let plain = held(&format!("t1 : {plain}\n{clause}\n"));
        // One path, and so one shape of Λ (13, "Stability").
        assert_eq!(spelled, plain, "{clause}");
    }
}

#[test]
fn the_walk_goes_in_the_trees_order() {
    // 13.3, "Why the tree's order": `suc k ≃ pr n` has no step until the later pattern gives `n ≔ suc j`; the tree
    // splits the vector first, because the first clause holds a variable at column 2.
    let text = "
l : (n : ℕ) → D (pr n) → Vec ℕ n → ℕ
l n x nil = zero
l n (d k) (cons j y zs) = k
";
    assert_eq!(held(text).len(), 2);
}

#[test]
fn at_a_reach_the_statement_passes_a_crossing_where_the_side_hangs_on_the_later_entry() {
    // 13's Open 2, as it stood until 6.3 had its third left-out. The tree: `n° ≔ m`, then Field with the copies left out. The
    // walk: `m ≔ n₀`; then `n₀ ≃ suc z₀` has Binder at n₀, and z₀ stands after it: a crossing. `suc z₀` hangs on z₀ at every
    // instance, so z₀ is left alone, and the oracle speaks.
    let text = "
f : (n z : ℕ) → D2 n (suc z) → ℕ
f n z (d0 m) = m
f n z (d1 m k t) = f n z t
";
    assert_eq!(silent(text), []);
    assert_eq!(held(text).len(), 2);
    // So it does with z declared before n.
    let text = "
f : (z n : ℕ) → D2 n (suc z) → ℕ
f z n (d0 m) = m
f z n (d1 m k t) = f z n t
";
    assert_eq!(held(text).len(), 2);
}

#[test]
fn a_second_text_at_which_the_statement_passes_a_crossing_at_a_reach() {
    // The harness's R.21.2.32, the remedy. The tree: `n° ≔ suc m`, then Field, `m ≔ suc k°`, with Σ° left out. The walk:
    // `n ≔ suc m₀` leaves its block m₀ out, and the copies k₁ x₁ v₁ stand after m₀; then `m₀ ≃ suc k₁` is Field's case 2, and
    // `suc k₁` does not live before m₀ (21.2.34's shape). It hangs on k₁ at every instance: Field leaves k₁ alone (7.5).
    let declarations = "
data D3 : ℕ → ℕ → Type 0 where
  e0 : (m : ℕ) → D3 (suc m) m
  e1 : (m j : ℕ) → D3 m (suc j) → D3 (suc m) (suc j)
tl : (m : ℕ) → Vec ℕ (suc m) → Vec ℕ m
tl m (cons n a t) = t
";
    let text = "
f : (n k : ℕ) (x : D3 n (suc k)) (v : Vec ℕ n) → ℕ
f n k (e0 m) v = zero
f n k (e1 m j r) v = f m j r (tl m v)
";
    assert_eq!(silent(&format!("{declarations}{text}")), []);
    assert_eq!(held(&format!("{declarations}{text}")).len(), 3);
    // With k declared before n it is not copied, and Field passes as it always did.
    let text = "
f : (k n : ℕ) (x : D3 n (suc k)) (v : Vec ℕ n) → ℕ
f k n (e0 m) v = zero
f k n (e1 m j r) v = f j m r (tl m v)
";
    assert_eq!(held(&format!("{declarations}{text}")).len(), 3);
}

#[test]
fn records_and_tuples() {
    // A variable at a record type is solved whole: Binder at p.
    assert_eq!(
        held("r1 : (p : ℕ × ℕ) → E2 p → ℕ\nr1 p (c2 m) = m\n"),
        [(0, 4)]
    );
    // An opening in the equations (13.4, 6): Binder at the component `p.0`.
    assert_eq!(
        held("r2 : (p : ℕ × ℕ) → D (p.0) → ℕ\nr2 p (d k) = k\n"),
        [(0, 9)]
    );
    // 13.3, 4: p₀ a b.
    assert_eq!(held("sw : ℕ × ℕ → ℕ\nsw (a , b) = b\n"), [(0, 3)]);
    let nested = "
sw : ℕ × ℕ → ℕ
sw (zero , b) = b
sw (suc a , b) = a
";
    assert_eq!(held(nested), [(0, 4), (1, 5)]);
}

#[test]
fn dimensions_are_binders_that_are_never_solved() {
    // The notes' example 4: Λ = x₀ , i. The faces are no part of the statement.
    let circle = "
id : S¹ → S¹
id base = base
id (loop i) = loop i
";
    assert_eq!(held(circle), [(0, 1), (1, 2)]);
    // A dimension argument is a column.
    let column = "
pf : Bool → (i : 𝕀) → ℕ
pf true i = zero
pf false i = suc zero
";
    assert_eq!(held(column), [(0, 3), (1, 3)]);
}

#[test]
fn the_dimensions_of_the_declared_types_own_extension_type_are_columns() {
    // 14.1 (b): the clauses write a pattern for i. Λ = b₀ i i' (the later column gets its copy); the faces are no part of
    // the statement; the left side applies the function to i by the extension type's own application.
    let text = "
pth : Bool → (i : 𝕀) → ℕ [ i = 0 ↦ zero | i = 1 ↦ zero ]
pth true i = zero
pth false i = zero
";
    assert_eq!(held(text), [(0, 3), (1, 3)]);
    // Into a higher inductive type, with a split beneath the cube's column.
    let text = "
sq : (b : Bool) → (i : 𝕀) → S¹ [ i = 0 ↦ base | i = 1 ↦ base ]
sq true i = loop i
sq false i = base
";
    assert_eq!(held(text), [(0, 3), (1, 3)]);
}

#[test]
fn at_a_pretype_goal_both_sides_are_applied() {
    // 13.7: `Id` cannot be formed at `(i : 𝕀) → ℕ`. Λᵍ = i; asked: `pf true i ≡ (λ i. zero) i : ℕ`.
    let text = "
pf : Bool → (i : 𝕀) → ℕ
pf true = λ i. zero
pf false = λ i. suc zero
";
    assert_eq!(held(text), [(0, 3), (1, 3)]);
}

#[test]
fn an_absurd_clause_is_walked_and_states_nothing() {
    let text = "
lookup : (A : Type 0) (n : ℕ) → Vec A n → Fin n → A
lookup A n nil i = elim i [ ]
lookup A n (cons m x xs) (fz k) = x
lookup A n (cons m x xs) (fs k i) = lookup A m xs i
";
    let clauses: Vec<u32> = held(text).iter().map(|c| c.0).collect();
    assert_eq!(clauses, [1, 2]);
}

#[test]
fn beneath_a_reach_the_bridge_holds() {
    // 13.3, "At a node with a reach they part"; δ̂ is the bridge (13.8), and its conversions are asked at each leaf.
    let zip = "
zip : (A B : Type 0) (n : ℕ) → Vec A n → Vec B n → Vec (A × B) n
zip A B n nil nil = nil
zip A B n (cons m a t) (cons k b u) = cons m (a , b) (zip A B m t u)
";
    assert_eq!(held(zip).len(), 2);
    let le_trans = "
le-trans : (a b e : ℕ) → Le a b → Le b e → Le a e
le-trans a b e (z≤ n) q = z≤ e
le-trans a b e (s≤ m n p) (s≤ m₂ n₂ r) = s≤ m n₂ (le-trans m n n₂ p r)
";
    assert_eq!(held(le_trans).len(), 2);
}

#[test]
fn met_from_right_to_left_lambda_doubles() {
    // 13.4, "What copying by position costs": k columns give 2^(k+1) − 2 binders.
    let three = "
f : ℕ → ℕ → ℕ → ℕ
f a b zero = zero
f a zero (suc x) = zero
f zero (suc b) (suc x) = zero
f (suc a) (suc b) (suc x) = zero
";
    assert_eq!(held(three).last(), Some(&(3, 14)));
    let four = "
f : ℕ → ℕ → ℕ → ℕ → ℕ
f a b x zero = zero
f a b zero (suc y) = zero
f a zero (suc x) (suc y) = zero
f zero (suc b) (suc x) (suc y) = zero
f (suc a) (suc b) (suc x) (suc y) = zero
";
    assert_eq!(held(four).last(), Some(&(4, 30)));
}

#[test]
fn a_walk_whose_lambda_grows_too_long_is_given_up() {
    // Ten columns would give 2,046 binders. The oracle says nothing of such a clause; the text is admitted, and 20.7's test,
    // which has no Λ, confirms every clause.
    let k = 10;
    let names: Vec<String> = (0..k).map(|i| format!("x{i}")).collect();
    let mut text = format!("f : {}ℕ\n", "ℕ → ".repeat(k));
    for zero_at in (0..k).rev() {
        let row: Vec<String> = (0..k)
            .map(|i| match i.cmp(&zero_at) {
                std::cmp::Ordering::Less => names[i].clone(),
                std::cmp::Ordering::Equal => "zero".to_owned(),
                std::cmp::Ordering::Greater => format!("(suc {})", names[i]),
            })
            .collect();
        text.push_str(&format!("f {} = zero\n", row.join(" ")));
    }
    let all: Vec<String> = names.iter().map(|n| format!("(suc {n})")).collect();
    text.push_str(&format!("f {} = zero\n", all.join(" ")));
    let said = silent(&text);
    assert!(
        !said.is_empty() && said.iter().all(|s| s.1 == "TooLong"),
        "{said:?}"
    );
}

/// Law 2 of a declaration's verdict, and 13's "Stability": "Which binders a solution copies goes by position, so Λ has one
/// shape at every instance at which the steps are the same." Each text stands under outer variables; beside it
/// stands the same text at an instance of them.
#[test]
fn at_an_instance_of_the_outer_variables_the_statement_has_the_same_shape() {
    let pairs = [
        // an index over Γ: Binder solves n by a neutral, and by a constructor form
        (
            "mod _ (g : ℕ → ℕ) where\n  t : (n : ℕ) → E (g zero) n → ℕ\n  t n (c m) = m\n",
            "t : (n : ℕ) → E (suc zero) n → ℕ\nt n (c m) = m\n",
        ),
        // a parameter of Γ's
        (
            "mod _ (A : Type 0) where\n  h : (n : ℕ) → Vec A (suc n) → A\n  h n (cons m a v) = a\n",
            "h : (n : ℕ) → Vec ℕ (suc n) → ℕ\nh n (cons m a v) = a\n",
        ),
        // a solution that spells its variable, through functions of Γ's
        (
            "mod _ (f : ℕ → Unit) (g : Unit → ℕ) where\n  t : (n : ℕ) → E n (g (f n)) → ℕ\n  t n (c m) = m\n",
            "mod _ (u : Unit) where\n  t : (n : ℕ) → E n (cz (kk zero n)) → ℕ\n  t n (c m) = m\n",
        ),
    ];
    for (base, instance) in pairs {
        assert_eq!(held(base), held(instance), "{base}");
    }
}
// ---- 13.11: the cases of a local `elim`, made by hand: the reader reads no such form

mod local {
    use std::rc::Rc;

    use crate::elim::{LocalForm, local};
    use crate::judge;
    use crate::model::prelude::Prelude;
    use crate::model::{ConId, M, Model, Span, Val};
    use crate::sem::{Ask, Dom, Leaf, Sem, TypeHead, Typed};
    use crate::text::{
        Body, Call, CallArg, CallId, Clause, ClauseId, Function, FunctionId, Pat, PatVar, Plicity,
    };
    fn ok<R>(answer: Ask<R>) -> R {
        answer.unwrap_or_else(|_| panic!("a judgment stopped"))
    }

    fn v(n: u32) -> Pat<M> {
        Pat::Variable {
            name: PatVar(n),
            at: Span(n),
        }
    }

    fn c(con: ConId, explicit: Vec<Pat<M>>) -> Pat<M> {
        Pat::Con {
            cons: vec![con],
            explicit: explicit.into(),
            named: Vec::new().into(),
            at: Span(0),
        }
    }

    fn case(id: u32, pattern: Pat<M>, calls: Vec<Call<M>>) -> Clause<M> {
        Clause {
            id: ClauseId(id),
            at: Span(0),
            explicit: vec![pattern],
            named: Vec::new(),
            body: Body::Term,
            calls,
        }
    }

    fn name(leaf: &Leaf<M>, n: u32) -> Val {
        let row = leaf.names.iter().find(|row| row.name == PatVar(n));
        row.expect("the case binds the name").value
    }

    /// Whether `(x̄ : Ā) → Id T a b` holds by `refl`, at variables of Γ for its binders.
    fn holds(m: &mut Model, mut ty: Val) -> bool {
        loop {
            match ok(judge::type_head_or_none(m, ty)).0 {
                TypeHead::Pi {
                    dom: Dom::Term(dom),
                    cod,
                } => {
                    let (_, x) = m.outer("x", dom);
                    ty = ok(m.inst(cod, x));
                }
                TypeHead::Data { ps, indices, .. } => {
                    let (a, b, at) = (ps[1].value, indices[0].value, ps[0].value);
                    return ok(judge::converts(m, a, b, at)).is_ok();
                }
                _ => panic!("a question is a Π of an Id"),
            }
        }
    }

    /// `elim e as (λ _. ℕ) [ zero ↦ a | … ]`: flat, the cases are the kernel's own methods, and nothing is stated. With a nested
    /// pattern, `suc zero ↦ a | suc (suc k) ↦ k`, what is stated is suc's method, a function of the field and its hypothesis:
    /// `m zero h ≡ a` and `m (suc k) h ≡ k` (13.11). No function stands opaque: the questions hold as they are handed over.
    #[test]
    fn under_a_written_motive_a_flat_case_states_nothing_and_of_a_nested_one_the_method_is_stated()
    {
        for nested in [false, true] {
            let mut p = Prelude::new();
            (p.m.states, p.m.tests_leaves) = (true, false);
            let nat = p.nat;
            let (_, a) = p.m.outer("a", nat);
            for id in [0, 1] {
                p.m.bodies
                    .push((ClauseId(id), Rc::new(move |m, _| m.quote(a))));
            }
            (p.m.bodies).push((ClauseId(2), Rc::new(|m, leaf| m.quote(name(leaf, 0)))));
            let clauses = match nested {
                false => vec![
                    case(0, c(p.zero, vec![]), vec![]),
                    case(1, c(p.suc, vec![v(0)]), vec![]),
                ],
                true => vec![
                    case(0, c(p.zero, vec![]), vec![]),
                    case(1, c(p.suc, vec![c(p.zero, vec![])]), vec![]),
                    case(2, c(p.suc, vec![c(p.suc, vec![v(0)])]), vec![]),
                ],
            };
            let cases = Function {
                id: FunctionId(0),
                at: Span(0),
                ty: nat,
                binders: vec![Plicity::Explicit],
                explicit: 1,
                clauses,
            };
            let (_, e) = p.m.outer("e", nat);
            let (x, _) = p.m.generic("_", nat);
            let motive = Typed {
                value: p.m.lam_value(x, nat),
                ty: p.m.arrow(nat, p.type0),
            };
            let form = LocalForm::Motive {
                scrutinee: Typed { value: e, ty: nat },
                motive,
                others: Vec::new(),
            };
            assert!(local(&mut p.m, form, &cases).is_ok(), "nested: {nested}");
            let questions = std::mem::take(&mut p.m.questions);
            let stated: Vec<(u32, usize)> = questions.iter().map(|q| (q.0.0, q.2)).collect();
            match nested {
                false => assert!(stated.is_empty()),
                // Λ = x₀ h₀ h₁ ; and x₀ h₀ k h₁: the later column gets its copy.
                true => assert_eq!(stated, [(1, 3), (2, 4)]),
            }
            for (clause, stated, ..) in questions {
                let stated = ok(p.m.eval(&stated));
                assert!(holds(&mut p.m, stated), "case {}", clause.0);
            }
        }
    }

    /// A name on a field whose own pattern is a constructor's: `suc ((suc k) → h) ↦ h`: h reads as the hypothesis's binder.
    #[test]
    fn under_a_written_motive_a_named_hypothesis_reads_as_its_binder() {
        let mut p = Prelude::new();
        (p.m.states, p.m.tests_leaves) = (true, false);
        let nat = p.nat;
        let (_, a) = p.m.outer("a", nat);
        p.m.bodies
            .push((ClauseId(0), Rc::new(move |m, _| m.quote(a))));
        (p.m.bodies).push((ClauseId(1), Rc::new(|m, leaf| m.quote(name(leaf, 0)))));
        (p.m.bodies).push((ClauseId(2), Rc::new(|m, leaf| m.quote(name(leaf, 1)))));
        let with = |field: Pat<M>, h: u32| Pat::WithHypothesis {
            field: Rc::new(field),
            hypothesis: Some(PatVar(h)),
            at: Span(50),
        };
        let (at_zero, at_suc) = (c(p.zero, vec![]), c(p.suc, vec![v(0)]));
        let cases = Function {
            id: FunctionId(0),
            at: Span(0),
            ty: nat,
            binders: vec![Plicity::Explicit],
            explicit: 1,
            clauses: vec![
                case(0, c(p.zero, vec![]), vec![]),
                case(1, c(p.suc, vec![with(at_zero, 0)]), vec![]),
                case(2, c(p.suc, vec![with(at_suc, 1)]), vec![]),
            ],
        };
        let (_, e) = p.m.outer("e", nat);
        let (x, _) = p.m.generic("_", nat);
        let motive = Typed {
            value: p.m.lam_value(x, nat),
            ty: p.m.arrow(nat, p.type0),
        };
        let form = LocalForm::Motive {
            scrutinee: Typed { value: e, ty: nat },
            motive,
            others: Vec::new(),
        };
        assert!(local(&mut p.m, form, &cases).is_ok());
        let questions = std::mem::take(&mut p.m.questions);
        assert_eq!(questions.len(), 2);
        for (clause, stated, ..) in questions {
            let stated = ok(p.m.eval(&stated));
            assert!(holds(&mut p.m, stated), "case {}", clause.0);
        }
    }

    /// Two other ways to write `elim e as (λ _. ℕ) [ zero ↦ a | suc zero ↦ a | suc (suc k) ↦ k ]`.
    #[test]
    fn a_nested_case_with_the_motive_left_out_and_with_the_match_moved_into_the_body() {
        // "leave the motive out": `elim e [ zero ↦ a | suc zero ↦ a | suc (suc k) ↦ k ] ⇐ ℕ` (12.3): three questions of N.
        let mut p = Prelude::new();
        (p.m.states, p.m.tests_leaves) = (true, false);
        let nat = p.nat;
        let to_nat = p.m.arrow(nat, nat);
        let (_, a) = p.m.outer("a", nat);
        for id in [0, 1] {
            p.m.bodies
                .push((ClauseId(id), Rc::new(move |m, _| m.quote(a))));
        }
        (p.m.bodies).push((ClauseId(2), Rc::new(|m, leaf| m.quote(name(leaf, 0)))));
        let function = |clauses| Function {
            id: FunctionId(0),
            at: Span(0),
            ty: nat,
            binders: vec![Plicity::Explicit],
            explicit: 1,
            clauses,
        };
        let cases = function(vec![
            case(0, c(p.zero, vec![]), vec![]),
            case(1, c(p.suc, vec![c(p.zero, vec![])]), vec![]),
            case(2, c(p.suc, vec![c(p.suc, vec![v(0)])]), vec![]),
        ]);
        let (_, e) = p.m.outer("e", nat);
        let opaque = p.m.outer("N", to_nat);
        p.m.opaque = vec![opaque];
        // (the questions are of `λ x. N[x]`, so the λ form is what is asked for here: 12.3 is that form at e)
        let form = LocalForm::Lambda {
            expected: Some(to_nat),
        };
        let Ok(term) = local(&mut p.m, form, &cases) else {
            panic!("12.2 admits the nested patterns")
        };
        let compiled = ok(p.m.eval(&term));
        let questions = std::mem::take(&mut p.m.questions);
        assert_eq!(questions.len(), 3);
        for (clause, stated, ..) in questions {
            let stated = ok(p.m.eval(&stated));
            let stated = ok(p.m.instance(stated, &[(opaque.0, compiled)]));
            assert!(holds(&mut p.m, stated), "case {}", clause.0);
        }
        let form = LocalForm::NoMotive {
            scrutinee: Typed { value: e, ty: nat },
            expected: Some(nat),
        };
        assert!(local(&mut p.m, form, &cases).is_ok());

        // "match on the field inside the case's body": `elim e as (λ _. ℕ) [ zero ↦ a | suc m ↦ elim m [ zero ↦ a | suc k ↦ k ] ]`:
        // the outer cases are flat and state nothing; the inner form's two are stated.
        let mut p = Prelude::new();
        (p.m.states, p.m.tests_leaves) = (true, false);
        let nat = p.nat;
        let to_nat = p.m.arrow(nat, nat);
        let (_, a) = p.m.outer("a", nat);
        for id in [0, 10] {
            p.m.bodies
                .push((ClauseId(id), Rc::new(move |m, _| m.quote(a))));
        }
        (p.m.bodies).push((ClauseId(11), Rc::new(|m, leaf| m.quote(name(leaf, 1)))));
        let inner = function(vec![
            case(10, c(p.zero, vec![]), vec![]),
            case(11, c(p.suc, vec![v(1)]), vec![]),
        ]);
        p.m.bodies.push((
            ClauseId(1),
            Rc::new(move |m: &mut Model, leaf: &Leaf<M>| {
                let form = LocalForm::NoMotive {
                    scrutinee: Typed {
                        value: name(leaf, 0),
                        ty: nat,
                    },
                    expected: Some(nat),
                };
                match local(m, form, &inner) {
                    Ok(term) => Ok(term),
                    Err(_) => panic!("12.3 admits the inner form"),
                }
            }),
        ));
        let outer = function(vec![
            case(0, c(p.zero, vec![]), vec![]),
            case(1, c(p.suc, vec![v(0)]), vec![]),
        ]);
        let (_, e) = p.m.outer("e", nat);
        let (x, _) = p.m.generic("_", nat);
        let motive = Typed {
            value: p.m.lam_value(x, nat),
            ty: p.m.arrow(nat, p.type0),
        };
        p.m.opaque = vec![p.m.outer("N", to_nat)];
        let form = LocalForm::Motive {
            scrutinee: Typed { value: e, ty: nat },
            motive,
            others: Vec::new(),
        };
        assert!(local(&mut p.m, form, &outer).is_ok());
        let stated: Vec<u32> = p.m.questions.iter().map(|q| q.0.0).collect();
        assert_eq!(stated, [10, 11]);
    }

    /// Γ⁺ = a : ℕ , s : ℕ → ℕ → ℕ; `elim [ zero ↦ a | suc (m → h) ↦ s m h ]`. In the case's statement h reads as the call
    /// `N m`, N opaque; so what is asked is `N (suc m) ≡ s m (N m)`, of the form's own term.
    #[test]
    fn the_cases_of_the_lambda_form_are_the_clauses_of_the_function_that_it_defines() {
        let mut p = Prelude::new();
        (p.m.states, p.m.tests_leaves) = (true, false);
        let nat = p.nat;
        let (_, a) = p.m.outer("a", nat);
        let to_nat = p.m.arrow(nat, nat);
        let binary = p.m.arrow(nat, to_nat);
        let (_, step) = p.m.outer("s", binary);
        p.m.bodies
            .push((ClauseId(0), Rc::new(move |m, _| m.quote(a))));
        p.m.bodies.push((
            ClauseId(1),
            Rc::new(move |m: &mut Model, leaf: &Leaf<M>| {
                let (f, x, h) = (
                    m.quote(step)?,
                    m.quote(name(leaf, 0))?,
                    m.quote(name(leaf, 1))?,
                );
                Ok(Sem::app(m, f, vec![x, h]))
            }),
        ));
        let the_name = Call {
            id: CallId(0),
            at: Span(50),
            of: FunctionId(0),
            args: vec![CallArg::Variable(PatVar(0), 0)],
        };
        let with_a_name = Pat::WithHypothesis {
            field: Rc::new(v(0)),
            hypothesis: Some(PatVar(1)),
            at: Span(50),
        };
        let cases = Function {
            id: FunctionId(0),
            at: Span(0),
            ty: nat,
            binders: vec![Plicity::Explicit],
            explicit: 1,
            clauses: vec![
                case(0, c(p.zero, vec![]), vec![]),
                case(1, c(p.suc, vec![with_a_name]), vec![the_name]),
            ],
        };
        let opaque = p.m.outer("N", to_nat);
        p.m.opaque = vec![opaque];
        let form = LocalForm::Lambda {
            expected: Some(to_nat),
        };
        let Ok(term) = local(&mut p.m, form, &cases) else {
            panic!("12.2 admits the form")
        };
        let compiled = ok(p.m.eval(&term));
        let questions = std::mem::take(&mut p.m.questions);
        assert_eq!(questions.len(), 2);
        for (clause, stated, ..) in questions {
            let stated = ok(p.m.eval(&stated));
            // With N opaque the second case's two sides are `N (suc m)` and `s m (N m)`: they do not convert.
            assert!(!holds(&mut p.m, stated));
            let stated = ok(p.m.instance(stated, &[(opaque.0, compiled)]));
            assert!(holds(&mut p.m, stated), "case {}", clause.0);
        }
    }
}

/// What the two checks cost in the crate's own steps, beside the compile that they check: five clauses, two of them beneath a
/// reach. 20.7's test has no walk: some tens of steps a clause. The oracle walks each clause's whole path again, over a Λ that
/// keeps what is solved. (The second reading of a body and the kernel's answer are not in these figures: the model reads a
/// body for one step, and asks its questions after the compile.)
#[test]
fn what_the_two_checks_cost_beside_the_compile() {
    let declarations = "
data ℕ : Type 0 where
  zero : ℕ
  suc : ℕ → ℕ
data E2 : ℕ → ℕ → Type 0 where
  e : (k : ℕ) → E2 k k
  e' : (a b : ℕ) → E2 a b
data L : ℕ → Type 0 where
  l0 : L zero
  l1 : (k : ℕ) → L k → L (suc k)
";
    let text = "
f : (n m x : ℕ) → E2 n m → L n → ℕ
f n m zero (e (suc k)) (l1 j v) = f j j zero (e j) v
f n m zero (e zero) l0 = zero
f n (suc c) (suc b) (e k) (l1 j v) = zero
f n zero (suc b) (e k) l0 = zero
f n m x (e' a b) v = zero
";
    let mut steps = Vec::new();
    for (states, leaves) in [(false, false), (false, true), (true, false)] {
        let mut p = Program::new();
        read(&mut p, declarations).expect("the declarations are read");
        p.m.fuel = 100_000_000;
        let serve: Serve = Rc::new(rec::serve::<Model>);
        let mut compiled = 0;
        let mut compile = |m: &mut Model, f: &Function<M>| {
            let term = compile(m, f).map_err(|ended| match ended {
                Ended::Refused(failed) => failed.into_parts().0.name().to_owned(),
                Ended::Stopped(_) => "stopped".to_owned(),
            });
            compiled = 100_000_000 - m.fuel;
            term
        };
        (p.m.states, p.m.tests_leaves) = (states, leaves);
        assert_eq!(p.read(text, &serve, &mut compile), Ok(()));
        assert!(p.m.silent.is_empty());
        assert_eq!(
            (p.confirmed.len(), p.leaves.len()),
            match (states, leaves) {
                (true, _) => (5, 0),
                (_, true) => (0, 5),
                _ => (0, 0),
            }
        );
        steps.push(compiled);
    }
    let [alone, with_the_test, with_the_oracle] = steps[..] else {
        unreachable!("three runs")
    };
    // (a statement brings every slot up to date at every step, where the compile carries a slot's value until it is read: [`crate::state::Carried`])
    assert!(
        with_the_test - alone < alone / 20,
        "{alone} {with_the_test}"
    );
    assert!(with_the_oracle - alone < alone, "{alone} {with_the_oracle}");
}
