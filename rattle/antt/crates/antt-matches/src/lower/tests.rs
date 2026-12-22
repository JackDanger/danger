// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lowering's and the split's tests, on the model. Each emitted form is compared with the rule's term
//! written out by hand, and each clause is then checked to hold by `refl` of the emitted term (section 13).
//!
//! How the model names a binder: a pattern variable `var(k)` gives `p100k`; a binder that is bound again,
//! or a motive's own copy, is its original with a prime; an equation is `q`, a coherence `α`, and what
//! nothing names is `x`.

use std::rc::Rc;

use crate::judge;
use crate::lower::carry::{self, Family};
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, Model, Span, Term, Val, VarId};
use crate::sem::{Leaf, Sem, TypeHead, Typed, ValueHead};
use crate::text::{Body, Clause, ClauseId, Function, FunctionId, Pat, PatVar};
use crate::tree::compile;
use crate::why::Made;

fn ok<R>(answer: Result<R, crate::stop::Stop>) -> R {
    answer.unwrap_or_else(|_| panic!("the operation was expected to finish, but it stopped"))
}

fn made<R>(made: Made<Model, R>) -> R {
    made.unwrap_or_else(|ended| match ended {
        crate::why::Ended::Refused(failed) => {
            let why = failed.into_parts().0;
            panic!("expected to be made, but it was refused: {}", word(&why))
        }
        crate::why::Ended::Stopped(_) => panic!("expected to be made, but the work stopped"),
    })
}

// ---- the text

fn var(name: u32) -> Pat<M> {
    Pat::Variable {
        name: PatVar(name),
        at: Span(1000 + name),
    }
}

fn con(c: ConId, explicit: Vec<Pat<M>>) -> Pat<M> {
    Pat::Con {
        cons: vec![c],
        explicit: explicit.into(),
        named: Vec::new().into(),
        at: Span(50),
    }
}

fn clause(id: u32, explicit: Vec<Pat<M>>) -> Clause<M> {
    Clause {
        id: ClauseId(id),
        at: Span(id),
        explicit,
        named: Vec::new(),
        body: Body::Term,
        calls: Vec::new(),
    }
}

fn absurd(id: u32, explicit: Vec<Pat<M>>, y: u32) -> Clause<M> {
    Clause {
        body: Body::ElimOfNoCase(PatVar(y)),
        ..clause(id, explicit)
    }
}

fn function(ty: Val, clauses: Vec<Clause<M>>) -> Function<M> {
    Function {
        id: FunctionId(0),
        at: Span(900),
        ty,
        binders: Vec::new(),
        explicit: clauses[0].explicit.len(),
        clauses,
    }
}

type Over<'a> = &'a dyn Fn(&mut Prelude, &[Val]) -> Val;

/// `(x₁ : A₁) … (xₙ : Aₙ) → C`, each type made from the values of the earlier binders.
fn pi(p: &mut Prelude, binders: Vec<(&str, Over)>, cod: Over) -> Val {
    let (mut vars, mut values) = (Vec::new(), Vec::new());
    for (name, ty) in binders {
        let ty = ty(p, &values);
        let (x, value) = p.m.generic(name, ty);
        vars.push(x);
        values.push(value);
    }
    let cod = cod(p, &values);
    vars.into_iter()
        .rev()
        .fold(cod, |cod, x| p.m.pi_value(x, cod))
}

fn nat(p: &mut Prelude, _: &[Val]) -> Val {
    p.nat
}

fn type0(p: &mut Prelude, _: &[Val]) -> Val {
    p.type0
}

fn apply(p: &mut Prelude, f: Val, args: &[Val]) -> Val {
    args.iter().fold(f, |f, a| ok(p.m.apply(f, *a)))
}

/// What a pattern variable stands for at a leaf.
fn named(leaf: &Leaf<M>, name: u32) -> Val {
    let found = leaf.names.iter().find(|n| n.name == PatVar(name));
    found.expect("the clause binds the name").value
}

/// Gives clause `id` the body `head names…`; with no head, the one name itself.
fn body(p: &mut Prelude, id: u32, head: Option<Val>, names: &'static [u32]) {
    let of = move |m: &mut Model, leaf: &Leaf<M>| {
        let mut args = Vec::new();
        for name in names {
            args.push(m.quote(named(leaf, *name))?);
        }
        Ok(match head {
            Some(head) => {
                let head = m.quote(head)?;
                Sem::app(m, head, args)
            }
            None => args.remove(0),
        })
    };
    p.m.bodies.push((ClauseId(id), Rc::new(of)));
}

/// `term args ≡ expected : ty`: the clause holds by `refl`.
fn holds(p: &mut Prelude, term: &Rc<Term>, args: &[Val], expected: Val, ty: Val) -> bool {
    let f = ok(p.m.eval(term));
    let value = apply(p, f, args);
    ok(judge::converts(&mut p.m, value, expected, ty)).is_ok()
}

// ---- 9.2

/// `Vec A`, as 9.2 sees it.
fn vec_family(p: &Prelude, a: Val) -> Family<M> {
    Family {
        sort: p.vec,
        levels: vec![],
        ps: vec![a],
        level: 0,
        index_levels: vec![0],
        rests_on: vec![vec![]],
    }
}

#[test]
fn one_index_is_carried_by_one_j() {
    // 9.2: x̂ = J I y (λ k _. X ps k) x' e q   (X/TR1-tail)
    let mut p = Prelude::new();
    let (_, a) = p.m.outer("A", p.type0);
    let (_, y) = p.m.outer("y", p.nat);
    let (_, m) = p.m.outer("m", p.nat);
    let vec_y = p.vec_ty(a, y);
    let (_, x) = p.m.outer("x'", vec_y);
    let suc_m = p.suc_value(m);
    let family = vec_family(&p, a);
    let eqs = ok(carry::equations(&mut p.m, &family, &[y], &[suc_m]));
    assert_eq!(eqs.len(), 1);
    assert_eq!(p.m.show(eqs[0].q.ty), "(Id ℕ y (suc m))");
    let along = [eqs[0].q.value];
    let hat = ok(carry::carried(&mut p.m, &family, x, &[y], &[suc_m], &along));
    assert_eq!(
        p.m.show(hat),
        "(J ℕ y (λ n. (λ q. (Vec A n))) x' (suc m) q)"
    );
}

#[test]
fn two_plain_indices_are_nested_the_first_equation_outermost() {
    // 9.2: x̂ = J I₁ y₁ (λ k _. X ps k e₂) (J I₂ y₂ (λ k _. X ps y₁ k) x' e₂ q₂) e₁ q₁
    let mut p = Prelude::new();
    let names = ["y₁", "y₂", "e₁", "e₂"];
    let [y1, y2, e1, e2] = names.map(|name| p.m.outer(name, p.nat).1);
    let le = p.m.data_value(p.le, vec![], vec![y1, y2]);
    let (_, x) = p.m.outer("x'", le);
    let family = Family {
        sort: p.le,
        levels: vec![],
        ps: vec![],
        level: 0,
        index_levels: vec![0, 0],
        rests_on: vec![vec![], vec![]],
    };
    let eqs = ok(carry::equations(&mut p.m, &family, &[y1, y2], &[e1, e2]));
    assert_eq!(p.m.show(eqs[0].q.ty), "(Id ℕ y₁ e₁)");
    assert_eq!(p.m.show(eqs[1].q.ty), "(Id ℕ y₂ e₂)");
    let along = [eqs[0].q.value, eqs[1].q.value];
    let hat = ok(carry::carried(
        &mut p.m,
        &family,
        x,
        &[y1, y2],
        &[e1, e2],
        &along,
    ));
    assert_eq!(
        p.m.show(hat),
        "(J ℕ y₁ (λ m. (λ q. (Le m e₂))) (J ℕ y₂ (λ n. (λ q. (Le y₁ n))) x' e₂ q) e₁ q)"
    );
}

#[test]
fn a_position_that_is_not_plain_is_carried_and_the_motive_takes_the_later_ones() {
    // X/TR8-dependent-index: data P : (n : ℕ) → Fin n → Type 0
    let mut p = Prelude::new();
    let (n, n_value) = p.m.generic("n", p.nat);
    let fin_n = p.m.data_value(p.fin, vec![], vec![n_value]);
    let (i, _) = p.m.generic("i", fin_n);
    let sort = p.m.declare_data("P", 0, vec![], vec![n, i]);
    let (_, y1) = p.m.outer("y₁", p.nat);
    let fin_y1 = p.m.data_value(p.fin, vec![], vec![y1]);
    let (_, y2) = p.m.outer("y₂", fin_y1);
    let (_, e1) = p.m.outer("e₁", p.nat);
    let fin_e1 = p.m.data_value(p.fin, vec![], vec![e1]);
    let (_, e2) = p.m.outer("e₂", fin_e1);
    let at_y = p.m.data_value(sort, vec![], vec![y1, y2]);
    let (_, x) = p.m.outer("x'", at_y);
    let family = Family {
        sort,
        levels: vec![],
        ps: vec![],
        level: 0,
        index_levels: vec![0, 0],
        rests_on: vec![vec![], vec![0]],
    };
    let eqs = ok(carry::equations(&mut p.m, &family, &[y1, y2], &[e1, e2]));
    assert_eq!(p.m.show(eqs[0].q.ty), "(Id ℕ y₁ e₁)");
    // q₂ : Id (Fin e₁) (J ℕ y₁ (λ k _. Fin k) y₂ e₁ q₁) e₂
    assert_eq!(
        p.m.show(eqs[1].q.ty),
        "(Id (Fin e₁) (J ℕ y₁ (λ n. (λ q. (Fin n))) y₂ e₁ q) e₂)"
    );
    let along = [eqs[0].q.value, eqs[1].q.value];
    let hat = ok(carry::carried(
        &mut p.m,
        &family,
        x,
        &[y1, y2],
        &[e1, e2],
        &along,
    ));
    // hat = J ℕ y₁ (λ a e. (z : Fin a) → Id (Fin a) (J ℕ y₁ (λ k _. Fin k) y₂ a e) z → P a z)
    //        (λ z ε. J (Fin y₁) y₂ (λ z' _. P y₁ z') x' z ε) e₁ q₁ e₂ q₂
    assert_eq!(
        p.m.show(hat),
        "(((J ℕ y₁ \
         (λ n. (λ q. ((i : (Fin n)) → ((q : (Id (Fin n) (J ℕ y₁ (λ n. (λ q. (Fin n))) y₂ n q) i)) → (P n i))))) \
         (λ i. (λ q. (J (Fin y₁) y₂ (λ i. (λ q. (P y₁ i))) x' i q))) e₁ q) e₂) q)"
    );
}

#[test]
fn a_position_is_carried_only_along_those_on_which_it_rests() {
    // data Q : (n : ℕ) → Fin n → Fin n → Type 0
    let mut p = Prelude::new();
    let three = |m: &mut Model, names: [&str; 3], outer: bool| {
        let made = |m: &mut Model, name, ty| match outer {
            true => m.outer(name, ty),
            false => m.generic(name, ty),
        };
        let n = made(m, names[0], p.nat);
        let fin = m.data_value(p.fin, vec![], vec![n.1]);
        [n, made(m, names[1], fin), made(m, names[2], fin)]
    };
    let declared = three(&mut p.m, ["n", "i", "j"], false).map(|x| x.0);
    let from = three(&mut p.m, ["y₁", "y₂", "y₃"], true).map(|x| x.1);
    let to = three(&mut p.m, ["e₁", "e₂", "e₃"], true).map(|x| x.1);
    let family = Family {
        sort: p.m.declare_data("Q", 0, vec![], declared.into()),
        levels: vec![],
        ps: vec![],
        level: 0,
        index_levels: vec![0, 0, 0],
        rests_on: crate::sem::rests_on(3, |_, j| j == 0),
    };
    let eqs = ok(carry::equations(&mut p.m, &family, &from, &to));
    assert_eq!(
        p.m.show(eqs[2].q.ty),
        "(Id (Fin e₁) (J ℕ y₁ (λ n. (λ q. (Fin n))) y₃ e₁ q) e₃)"
    );
}

#[test]
fn a_position_rests_on_what_those_that_it_names_rest_on() {
    let each_names_the_one_before = crate::sem::rests_on(4, |k, j| k < 3 && j + 1 == k);
    let wanted: [&[usize]; 4] = [&[], &[0], &[0, 1], &[]];
    assert_eq!(each_names_the_one_before, wanted);
}

// ---- whole functions

#[test]
fn keep() {
    // Section 9's worked example, whole (X/TR12-keep).
    let mut p = Prelude::new();
    let fin_n: Over = &|p, v| p.m.data_value(p.fin, vec![], vec![v[1]]);
    let vec_a_n: Over = &|p, v| p.vec_ty(v[0], v[1]);
    let binders = vec![
        ("A", &type0 as Over),
        ("n", &nat),
        ("b", fin_n),
        ("v", vec_a_n),
    ];
    let ty = pi(&mut p, binders, fin_n);
    let (nil, cons) = (p.nil, p.cons);
    let f = function(
        ty,
        vec![
            clause(0, vec![var(0), var(1), var(2), con(nil, vec![])]),
            clause(
                1,
                vec![
                    var(0),
                    var(1),
                    var(2),
                    con(cons, vec![var(3), var(4), var(5)]),
                ],
            ),
        ],
    );
    body(&mut p, 0, None, &[2]);
    body(&mut p, 1, None, &[2]);
    let term = made(compile(&mut p.m, &f));
    // keep A n b v = (elim v as (λ y x'. Id ℕ y n → Fin n)
    //   [ nil        ↦ λ q. J ℕ zero    (λ n' q'. (b' : Fin n') → Fin n') (λ b'. b') n q b
    //   | cons m a t ↦ λ q. J ℕ (suc m) (λ n' q'. (b' : Fin n') (a' : A) (t' : Vec A m) → Fin n')
    //                         (λ b' a' t'. b') n q b a t ]) refl
    // (The motive's y prints as n, the declaration's name for the index; the kernel's method binds a
    // hypothesis after t, which the surface form does not show.)
    // (9.4: the root's eliminator is bound by a `let`, which the model states by a β-redex at `λ ȳ x'. elim_X … ȳ x'`.)
    assert_eq!(
        p.m.show_term(&term),
        "(λ A. (λ n. (λ b. ((λ elim. (λ v. ((elim n v) refl))) (λ y. (λ y. \
         (elim_Vec A (λ n. (λ v'. ((q : (Id ℕ n n)) → (Fin n)))) \
         (λ q. ((J ℕ zero (λ n'. (λ q'. ((b' : (Fin n')) → (Fin n')))) (λ b'. b') n q) b)) \
         (λ p1003. (λ p1004. (λ p1005. (λ p1005'. (λ q. ((J ℕ (suc p1003) \
         (λ n'. (λ q'. ((b' : (Fin n')) → ((p1004' : A) → ((p1005' : (Vec A p1003)) → (Fin n')))))) \
         (λ b'. (λ p1004'. (λ p1005'. b'))) n q) b p1004 p1005)))))) y y)))))))"
    );
    // both clauses by refl
    let (_, a) = p.m.outer("A", p.type0);
    let zero = p.zero_value();
    let fin_zero = p.m.data_value(p.fin, vec![], vec![zero]);
    let (_, b) = p.m.outer("b", fin_zero);
    let nil = p.m.con_value(p.nil, vec![]);
    assert!(holds(&mut p, &term, &[a, zero, b, nil], b, fin_zero));
    let (_, m) = p.m.outer("m", p.nat);
    let (_, x) = p.m.outer("x", a);
    let vec_m = p.vec_ty(a, m);
    let (_, t) = p.m.outer("t", vec_m);
    let suc_m = p.suc_value(m);
    let fin_suc = p.m.data_value(p.fin, vec![], vec![suc_m]);
    let (_, b) = p.m.outer("b", fin_suc);
    let cons = p.m.con_value(p.cons, vec![m, x, t]);
    assert!(holds(&mut p, &term, &[a, suc_m, b, cons], b, fin_suc));
}

#[test]
fn tail() {
    // Section 5's worked example (X/TR1-tail): Refute at nil; Heads, then Field by J', at cons.
    let mut p = Prelude::new();
    let (_, a) = p.m.outer("A", p.type0);
    let vec_suc: Over = &move |p, v| {
        let suc = p.suc_value(v[0]);
        p.vec_ty(a, suc)
    };
    let r_ty = pi(
        &mut p,
        vec![("m", &nat), ("x", vec_suc), ("b", &nat)],
        &type0,
    );
    let (_, r) = p.m.outer("R", r_ty);
    let a_ty: Over = &move |_, _| a;
    let vec_n: Over = &move |p, v| p.vec_ty(a, v[0]);
    let r_at_cons: Over = &move |p, v| {
        let cons = p.m.con_value(p.cons, vec![v[0], v[1], v[2]]);
        apply(p, r, &[v[0], cons, v[3]])
    };
    let rc_binders = vec![("n", &nat as Over), ("a", a_ty), ("v", vec_n), ("b", &nat)];
    let rc_ty = pi(&mut p, rc_binders, r_at_cons);
    let (_, rc) = p.m.outer("rc", rc_ty);
    let goal: Over = &move |p, v| apply(p, r, &[v[0], v[1], v[2]]);
    let ty = pi(&mut p, vec![("m", &nat), ("x", vec_suc), ("b", &nat)], goal);
    let cons = p.cons;
    let f = function(
        ty,
        vec![clause(
            0,
            vec![var(0), con(cons, vec![var(1), var(2), var(3)]), var(4)],
        )],
    );
    body(&mut p, 0, Some(rc), &[0, 2, 3, 4]);
    let term = made(compile(&mut p.m, &f));
    // X/TR1-tail, binder for binder: e₁ prints as q, e' as q', n a v as p1001 p1002 p1003.
    // (9.4: the root's eliminator is bound by a `let`, which the model states by a β-redex at `λ ȳ x'. elim_X … ȳ x'`.)
    assert_eq!(
        p.m.show_term(&term),
        "(λ m. ((λ elim. (λ x. (λ b. ((elim (suc m) x) refl b)))) (λ y. (λ y. (elim_Vec A \
         (λ n. (λ x'. ((q : (Id ℕ n (suc m))) → ((b' : ℕ) → \
         (((R m) (J ℕ n (λ n. (λ q. (Vec A n))) x' (suc m) q)) b'))))) \
         (λ q. (λ b'. (ℕ.no_confusion \
         ((b'' : ℕ) → (((R m) (J ℕ zero (λ n. (λ q. (Vec A n))) nil (suc m) q)) b'')) \
         zero (suc m) q b'))) \
         (λ p1001. (λ p1002. (λ p1003. (λ p1003'. (λ q. (λ b'. (ℕ.no_confusion \
         ((b'' : ℕ) → (((R m) (J ℕ (suc p1001) (λ n. (λ q. (Vec A n))) \
         (cons p1001 p1002 p1003) (suc m) q)) b'')) \
         (suc p1001) (suc m) q \
         (λ q. (λ α. (J' (Id ℕ (suc p1001) (suc m)) (ℕ.ap_suc p1001 m q) \
         (λ q'. (λ x. ((b'' : ℕ) → (((R m) (J ℕ (suc p1001) (λ n. (λ q. (Vec A n))) \
         (cons p1001 p1002 p1003) (suc m) q')) b'')))) \
         (λ b''. ((J' ℕ m \
         (λ p1001'. (λ q'. ((p1002' : A) → ((p1003' : (Vec A p1001')) → ((b''' : ℕ) → \
         (((R m) (J ℕ (suc p1001') (λ n. (λ q. (Vec A n))) (cons p1001' p1002' p1003') (suc m) \
         (ℕ.ap_suc p1001' m q'))) b''')))))) \
         (λ p1002'. (λ p1003'. (λ b'''. (rc m p1002' p1003' b''')))) p1001 q) p1002 p1003 b'')) \
         q α))) b'))))))) y y)))))"
    );
    // the clause by refl
    let (_, m) = p.m.outer("m", p.nat);
    let (_, x) = p.m.outer("a", a);
    let vec_m = p.vec_ty(a, m);
    let (_, v) = p.m.outer("v", vec_m);
    let (_, b) = p.m.outer("b", p.nat);
    let cons = p.m.con_value(p.cons, vec![m, x, v]);
    let expected = apply(&mut p, rc, &[m, x, v, b]);
    let at = apply(&mut p, r, &[m, cons, b]);
    assert!(holds(&mut p, &term, &[m, cons, b], expected, at));
}

#[test]
fn one_element() {
    // X/TR5-one-element: data D : ⊤ → Type 0 ; d : (t : ⊤) → ℕ → D t
    let mut p = Prelude::new();
    let (i, _) = p.m.generic("s", p.top);
    let sort = p.m.declare_data("D", 0, vec![], vec![i]);
    let (t, t_value) = p.m.generic("t", p.top);
    let (n, _) = p.m.generic("n", p.nat);
    let d =
        p.m.declare_con(sort, "d", vec![(t, false), (n, false)], vec![t_value]);
    let top: Over = &|p, _| p.top;
    let d_s: Over = &move |p, v| p.m.data_value(sort, vec![], vec![v[0]]);
    let g_ty = pi(&mut p, vec![("s", top), ("x", d_s), ("b", &nat)], &type0);
    let (_, g) = p.m.outer("G", g_ty);
    let g_at_d: Over = &move |p, v| {
        let whole = p.m.con_value(d, vec![v[0], v[1]]);
        apply(p, g, &[v[0], whole, v[2]])
    };
    let r_ty = pi(&mut p, vec![("t", top), ("n", &nat), ("b", &nat)], g_at_d);
    let (_, r) = p.m.outer("r", r_ty);
    let goal: Over = &move |p, v| apply(p, g, &[v[0], v[1], v[2]]);
    let ty = pi(&mut p, vec![("s", top), ("x", d_s), ("b", &nat)], goal);
    let f = function(
        ty,
        vec![clause(
            0,
            vec![var(0), con(d, vec![var(1), var(2)]), var(3)],
        )],
    );
    body(&mut p, 0, Some(r), &[1, 2, 3]);
    let term = made(compile(&mut p.m, &f));
    // f s x b = (elim x as (λ y x'. (q : Id ⊤ y s) (b' : ℕ) → G s (J ⊤ y (λ k _. D k) x' s q) b')
    //   [ d t n ↦ λ q b'. J ⊤ t (λ _ q'. (b'' : ℕ) → G s (J ⊤ t (λ k _. D k) (d t n) s q') b'')
    //                       (λ b''. r t n b'') s q b' ]) refl b
    // (9.4: the root's eliminator is bound by a `let`, which the model states by a β-redex at `λ ȳ x'. elim_X … ȳ x'`.)
    assert_eq!(
        p.m.show_term(&term),
        "(λ s. ((λ elim. (λ x. (λ b. ((elim s x) refl b)))) (λ y. (λ y. (elim_D \
         (λ s. (λ x'. ((q : (Id ⊤ s s)) → ((b' : ℕ) → \
         (((G s) (J ⊤ s (λ s. (λ q. (D s))) x' s q)) b'))))) \
         (λ p1001. (λ p1002. (λ q. (λ b'. ((J ⊤ p1001 \
         (λ x. (λ q'. ((b'' : ℕ) → \
         (((G s) (J ⊤ p1001 (λ s. (λ q. (D s))) (d p1001 p1002) s q')) b'')))) \
         (λ b''. (r p1001 p1002 b'')) s q) b'))))) y y)))))"
    );
    let [(_, s), (_, t)] = ["s", "t"].map(|name| p.m.outer(name, p.top));
    let [(_, n), (_, b)] = ["n", "b"].map(|name| p.m.outer(name, p.nat));
    let whole = p.m.con_value(d, vec![t, n]);
    let expected = apply(&mut p, r, &[t, n, b]);
    let at = apply(&mut p, g, &[s, whole, b]);
    assert!(holds(&mut p, &term, &[s, whole, b], expected, at));
}

/// `ℕ × ℕ`.
fn nats(p: &mut Prelude, _: &[Val]) -> Val {
    p.pair_ty(p.nat, p.nat)
}

#[test]
fn record() {
    // X/TR4-record: data D : ℕ × ℕ → Type 0 ; d : (a b : ℕ) → D (a , suc b)
    let mut p = Prelude::new();
    let pair = nats(&mut p, &[]);
    let (i, _) = p.m.generic("i", pair);
    let sort = p.m.declare_data("D", 0, vec![], vec![i]);
    let (a, a_value) = p.m.generic("a", p.nat);
    let (b, b_value) = p.m.generic("b", p.nat);
    let suc_b = p.suc_value(b_value);
    let target = p.m.tuple_value(vec![a_value, suc_b]);
    let d =
        p.m.declare_con(sort, "d", vec![(a, false), (b, false)], vec![target]);
    let d_at: Over = &move |p, v| {
        let suc = p.suc_value(v[1]);
        let index = p.m.tuple_value(vec![v[0], suc]);
        p.m.data_value(sort, vec![], vec![index])
    };
    let binders = || vec![("m", &nat as Over), ("n", &nat), ("x", d_at), ("k", &nat)];
    let r_ty = pi(&mut p, binders(), &type0);
    let (_, r) = p.m.outer("R", r_ty);
    let r_at_d: Over = &move |p, v| {
        let whole = p.m.con_value(d, vec![v[0], v[1]]);
        apply(p, r, &[v[0], v[1], whole, v[2]])
    };
    let leaf_ty = pi(&mut p, vec![("a", &nat), ("b", &nat), ("k", &nat)], r_at_d);
    let (_, leaf) = p.m.outer("r", leaf_ty);
    let goal: Over = &move |p, v| apply(p, r, v);
    let ty = pi(&mut p, binders(), goal);
    let f = function(
        ty,
        vec![clause(
            0,
            vec![var(0), var(1), con(d, vec![var(2), var(3)]), var(4)],
        )],
    );
    body(&mut p, 0, Some(leaf), &[2, 3, 4]);
    let term = made(compile(&mut p.m, &f));
    // Record; Field a ≔ m by J'; Heads; Field b ≔ n by J'. 7.2's own term, piece by piece (X/TR4's apQ, ncQ):
    let print = p.m.show_term(&term);
    let v = "⟨p1002 , (suc p1003)⟩";
    // Q₂(b, r, e) = Id L[b] (J A₁ v₁ (λ k _. L[k]) v⁺ b e) r
    let q2 =
        |b: &str, r: &str| format!("(Id ℕ (J ℕ p1002 (λ c0. (λ x. ℕ)) (suc p1003) {b} q) {r})");
    // ap's J: J A₁ v₁ (λ b e. (r : L[b]) → Q₂(b, r, e) → Id T v ⟨b , r⟩)
    //           (λ r e₂. J L[v₁] v⁺ (λ r' _. Id T v ⟨v₁ , r'⟩) refl r e₂)
    let ap = format!(
        "J ℕ p1002 (λ c0. (λ q. ((x : ℕ) → ((q : {}) → (Id ⟪ℕ × ℕ⟫ {v} ⟨c0 , x⟩))))) \
         (λ x. (λ q. (J ℕ (suc p1003) (λ x. (λ x. (Id ⟪ℕ × ℕ⟫ {v} ⟨p1002 , x⟩))) refl x q)))",
        q2("c0", "x")
    );
    let r_goal = "((k'' : ℕ) → ((((R m) n) \
                  (J ⟪ℕ × ℕ⟫ ⟨p1002 , (suc p1003)⟩ (λ i. (λ q. (D i))) (d p1002 p1003) ⟨m , (suc n)⟩ q)) k''))";
    // J T v (λ u' e'. ((q₁ : Id A₁ v₁ u'₁) (q₂ : Q₂(u'₁, u'⁺, q₁)) (α : Id (Id T v u') e' ap) → R) → R)
    //       (λ k. k refl refl refl) u q
    let outer = format!(
        "(J ⟪ℕ × ℕ⟫ {v} (λ x. (λ q'. ((x : ((q : (Id ℕ p1002 x.0)) → ((q : {}) → \
         ((α : (Id (Id ⟪ℕ × ℕ⟫ {v} x) q' ((({ap} x.0 q) x.1) q))) → {r_goal})))) → {r_goal}))) \
         (λ x. (x refl refl refl)) ⟨m , (suc n)⟩ q)",
        q2("x.0", "x.1")
    );
    assert!(print.contains(&outer), "{print}");
    // (λ q₁ q₂ α. J' (Id T v u) (ap(u, q₁, q₂)) (λ e' _. Π Ξ[e'/q]. G[e'/q]) …
    let continuation = format!(
        "(λ q. (λ q. (λ α. (J' (Id ⟪ℕ × ℕ⟫ {v} ⟨m , (suc n)⟩) (({ap} m q) (suc n) q) (λ q'. (λ x. ((k'' : ℕ) → "
    );
    assert!(print.contains(&continuation), "{print}");
    // The clause by refl:
    let [a, b, k] = ["a", "b", "k"].map(|name| p.m.outer(name, p.nat).1);
    let whole = p.m.con_value(d, vec![a, b]);
    let expected = apply(&mut p, leaf, &[a, b, k]);
    let at = apply(&mut p, r, &[a, b, whole, k]);
    assert!(holds(&mut p, &term, &[a, b, whole, k], expected, at));
}

#[test]
fn an_opening_in_the_equations() {
    // After X/OD: c1 : (m : ℕ) → E1 (suc m) ; r1 : (p : ℕ × ℕ) → E1 (p.0) → ℕ ; r1 p (c1 m) = m
    let mut p = Prelude::new();
    let (i, _) = p.m.generic("i", p.nat);
    let sort = p.m.declare_data("E1", 0, vec![], vec![i]);
    let (m, m_value) = p.m.generic("m", p.nat);
    let target = p.suc_value(m_value);
    let c1 = p.m.declare_con(sort, "c1", vec![(m, false)], vec![target]);
    let e1_p: Over = &move |p, v| {
        let first = p.m.field(p.pair, 0);
        let p0 = ok(p.m.project(v[0], first));
        p.m.data_value(sort, vec![], vec![p0])
    };
    let ty = pi(&mut p, vec![("p", &nats), ("x", e1_p)], &nat);
    let f = function(ty, vec![clause(0, vec![var(0), con(c1, vec![var(1)])])]);
    body(&mut p, 0, None, &[1]);
    let term = made(compile(&mut p.m, &f));
    // Binder at the component p.0: p is opened where it stands; p₀ ≔ suc m by J, with the block m left out.
    // 8.1's term, as it stands in the print:
    let print = p.m.show_term(&term);
    let stated = "(the ((c0 : ℕ) → ((c1 : ℕ) → ((p1001' : ℕ) → ((q' : (Id ℕ (suc p1001') c0)) → ";
    assert!(print.contains(stated), "{print}");
    assert!(print.contains(" p.0 p.1 p1001 q)"), "{print}");
    let [m, n] = ["m", "n"].map(|name| p.m.outer(name, p.nat).1);
    let suc_m = p.suc_value(m);
    let pair = p.m.tuple_value(vec![suc_m, n]);
    let whole = p.m.con_value(c1, vec![m]);
    let nat = p.nat;
    assert!(holds(&mut p, &term, &[pair, whole], m, nat));
}

#[test]
fn a_variable_at_a_record_type_is_solved_by_one_j() {
    // X/TR13-r1-opening's text: c2 : (m : ℕ) → E2 (zero , m) ; r1 p (c2 m) = m
    let mut p = Prelude::new();
    let pair = nats(&mut p, &[]);
    let (i, _) = p.m.generic("i", pair);
    let sort = p.m.declare_data("E2", 0, vec![], vec![i]);
    let (m, m_value) = p.m.generic("m", p.nat);
    let zero = p.zero_value();
    let target = p.m.tuple_value(vec![zero, m_value]);
    let c2 = p.m.declare_con(sort, "c2", vec![(m, false)], vec![target]);
    let e2_p: Over = &move |p, v| p.m.data_value(sort, vec![], vec![v[0]]);
    let ty = pi(&mut p, vec![("p", &nats), ("x", e2_p)], &nat);
    let f = function(ty, vec![clause(0, vec![var(0), con(c2, vec![var(1)])])]);
    body(&mut p, 0, None, &[1]);
    let term = made(compile(&mut p.m, &f));
    // Binder at ℕ × ℕ: p ≔ (zero , m) by J, with the block m left out; p is not opened. 7.9's term is the whole case:
    let print = p.m.show_term(&term);
    let case = "(λ p1001. (λ q. (J ⟪ℕ × ℕ⟫ ⟨zero , p1001⟩ (λ p'. (λ q'. ℕ)) p1001 p q)))";
    assert!(print.contains(case), "{print}");
    let (_, m) = p.m.outer("m", p.nat);
    let pair = p.m.tuple_value(vec![zero, m]);
    let whole = p.m.con_value(c2, vec![m]);
    let nat = p.nat;
    assert!(holds(&mut p, &term, &[pair, whole], m, nat));
}

#[test]
fn a_cycle() {
    // X/TR9-cycle's term, in a case: cy n q b = elim q [ ] at q : Id ℕ (suc n) n
    let mut p = Prelude::new();
    let id: Over = &|p, v| {
        let suc = p.suc_value(v[0]);
        p.m.id_type(0, p.nat, suc, v[0])
    };
    let g_ty = pi(&mut p, vec![("n", &nat), ("q", id), ("b", &nat)], &type0);
    let (_, g) = p.m.outer("G", g_ty);
    let goal: Over = &move |p, v| apply(p, g, v);
    let ty = pi(&mut p, vec![("n", &nat), ("q", id), ("b", &nat)], goal);
    let f = function(ty, vec![absurd(0, vec![var(0), var(1), var(2)], 1)]);
    let term = made(compile(&mut p.m, &f));
    // refl ↦ λ e b'. ℕ.rec_below {0} (λ z. Id ℕ (suc z) z → (b'' : ℕ) → G n x̂ b'')
    //   (λ z H q'. (J' ℕ z (λ y _. ℕ.Below {0} P y) H (suc z) q').0 q') n e b'
    // Π Ξ. G is not generalized: the q in x̂ is the case's own equation, not P's binder of that name.
    let goal = "((b'' : ℕ) → (((G n) (J ℕ (suc n) (λ b. (λ q. (Id ℕ (suc n) b))) refl n q)) b''))";
    let motive = format!("(λ n'. ((q : (Id ℕ (suc n') n')) → {goal}))");
    let method = format!(
        "(λ q. (λ b'. (ℕ.rec_below {motive} (λ n'. (λ H. (λ q. \
         ((J' ℕ n' (λ x. (λ x. (ℕ.Below {motive} x))) H (suc n') q).0 q)))) n q b')))"
    );
    let print = p.m.show_term(&term);
    assert!(print.contains(&method), "{print}");
}

#[test]
fn no_confusion_is_padded_at_a_type_that_is_not_declared_in_type_zero() {
    // 9.5: data Big : Type 1 ; data Hb : Big → Type 1 ; hb : (a : Big) → Hb (bs a)
    let mut p = Prelude::new();
    let big_sort = p.m.declare_data("Big", 1, vec![], vec![]);
    let big = p.m.data_value(big_sort, vec![], vec![]);
    let bz = p.m.declare_con(big_sort, "bz", vec![], vec![]);
    let (n, _) = p.m.generic("n", big);
    let bs = p.m.declare_con(big_sort, "bs", vec![(n, false)], vec![]);
    let (i, _) = p.m.generic("i", big);
    let hb_sort = p.m.declare_data("Hb", 1, vec![], vec![i]);
    let (a, a_value) = p.m.generic("a", big);
    let bs_a = p.m.con_value(bs, vec![a_value]);
    let hb = p.m.declare_con(hb_sort, "hb", vec![(a, false)], vec![bs_a]);
    let big_ty: Over = &move |_, _| big;

    // Heads: f a (hb c) = zero, at Hb (bs a)
    let at_bs: Over = &move |p, v| {
        let index = p.m.con_value(bs, vec![v[0]]);
        p.m.data_value(hb_sort, vec![], vec![index])
    };
    let ty = pi(&mut p, vec![("a", big_ty), ("x", at_bs)], &nat);
    let f = function(ty, vec![clause(0, vec![var(0), con(hb, vec![var(1)])])]);
    let zero = p.zero_value();
    body(&mut p, 0, Some(zero), &[]);
    let term = made(compile(&mut p.m, &f));
    // hb c ↦ λ e. Big.no_confusion {0} (Unit {1} → ℕ) (bs c) (bs a) e (λ q α _. J' …) (record {})
    let print = p.m.show_term(&term);
    assert!(
        print.contains(
            "(Big.no_confusion ((x : Unit {1}) → ℕ) (bs p1001) (bs a) q (λ q. (λ α. (λ x. (J' "
        ),
        "{print}"
    );
    assert!(print.contains(" q α)))) ⟨⟩)"), "{print}");
    let (_, c) = p.m.outer("c", big);
    let whole = p.m.con_value(hb, vec![c]);
    let nat = p.nat;
    assert!(holds(&mut p, &term, &[c, whole], zero, nat));

    // a conflict: g x = elim x [ ], at Hb bz
    let at_bz: Over = &move |p, _| {
        let index = p.m.con_value(bz, vec![]);
        p.m.data_value(hb_sort, vec![], vec![index])
    };
    let ty = pi(&mut p, vec![("x", at_bz)], &|p, _| p.nat);
    let g = function(ty, vec![absurd(0, vec![var(0)], 0)]);
    let term = made(compile(&mut p.m, &g));
    let print = p.m.show_term(&term);
    assert!(
        print.contains("(Big.no_confusion ((x : Unit {1}) → ℕ) (bs a) bz q ⟨⟩)"),
        "{print}"
    );
}

#[test]
fn last_where_the_pattern_names_an_implicit_field_and_the_call_leaves_it_out() {
    // last : {A : Type 0} {n : ℕ} → Vec A (suc n) → A
    //   last (cons x nil) = x ; last (cons x (cons {n = k} y ys)) = last (cons y ys)
    use crate::text::{Call, CallArg, CallId, Named, Plicity};
    let mut p = Prelude::new();
    let (pa, pa_value) = p.m.generic("A", p.type0);
    let (pn, _) = p.m.generic("n", p.nat);
    let vec = p.m.declare_data("Vec", 0, vec![pa], vec![pn]);
    let zero = p.zero_value();
    let nil = p.m.declare_con(vec, "nil", vec![], vec![zero]);
    let (n, n_value) = p.m.generic("n", p.nat);
    let (x, _) = p.m.generic("x", pa_value);
    let tail = p.m.data_value(vec, vec![pa_value], vec![n_value]);
    let (xs, _) = p.m.generic("xs", tail);
    let suc_n = p.suc_value(n_value);
    let fields = vec![(n, true), (x, false), (xs, false)];
    let cons = p.m.declare_con(vec, "cons", fields, vec![suc_n]);

    let at_suc: Over = &move |p, v| {
        let suc = p.suc_value(v[1]);
        p.m.data_value(vec, vec![v[0]], vec![suc])
    };
    let ty = pi(
        &mut p,
        vec![("A", &type0), ("n", &nat), ("v", at_suc)],
        &|_, v| v[0],
    );
    let inner = Pat::Con {
        cons: vec![cons],
        explicit: vec![var(2), var(3)].into(),
        named: vec![Named {
            positions: vec![Some(0)],
            name_at: Span(70),
            after: 0,
            passed_over: false,
            pat: var(1),
        }]
        .into(),
        at: Span(51),
    };
    let call = Call {
        id: CallId(0),
        at: Span(80),
        of: FunctionId(0),
        args: vec![
            CallArg::Blank,
            CallArg::Blank,
            CallArg::Con {
                cons: vec![cons],
                explicit: vec![
                    CallArg::Variable(PatVar(2), 0),
                    CallArg::Variable(PatVar(3), 0),
                ]
                .into(),
                named: Vec::new().into(),
            },
        ],
    };
    let f = Function {
        binders: vec![Plicity::Implicit, Plicity::Implicit, Plicity::Explicit],
        explicit: 1,
        ..function(
            ty,
            vec![
                clause(0, vec![con(cons, vec![var(0), con(nil, vec![])])]),
                Clause {
                    calls: vec![call.clone()],
                    ..clause(1, vec![con(cons, vec![var(0), inner])])
                },
            ],
        )
    };
    body(&mut p, 0, None, &[0]);
    // the second body is the call: its blanks' values are A, which the label's first column holds, and k
    let served = move |m: &mut Model, leaf: &Leaf<M>| {
        let type0 = m.universe_value(0);
        let nat = leaf
            .names
            .iter()
            .find(|n| n.name == PatVar(1))
            .unwrap()
            .ty
            .unwrap();
        let a = leaf.nodes.label.read(m, leaf.nodes.label.columns[0])?.0;
        let (k, y, ys) = (named(leaf, 1), named(leaf, 2), named(leaf, 3));
        let whole = m.con_value(cons, vec![k, y, ys]);
        let suc_k = {
            let (_, ty) = leaf.nodes.label.read(m, leaf.nodes.label.columns[2])?;
            let TypeHead::Data { indices, .. } =
                crate::judge::type_head_or_none(m, ty.unwrap()).map(|h| h.0)?
            else {
                panic!("the third column is at Vec")
            };
            let ValueHead::Con { fields, .. } = {
                let asked_of = indices[0];
                crate::judge::elements(m, asked_of.ty).and_then(|e| match e {
                    Ok(_) => Ok(ValueHead::Other),
                    Err(more) => crate::judge::value_head_for_a_call(m, asked_of.value, &more),
                })
            }?
            else {
                panic!("suc (suc k)")
            };
            fields[0].value
        };
        let whole_ty = m.data_value(vec, vec![a], vec![suc_k]);
        let typed = |value, ty| Typed { value, ty };
        let args = [typed(a, type0), typed(k, nat), typed(whole, whole_ty)];
        match m
            .aside(|m| crate::rec::serve(m, &leaf.nodes, &call, &args, &[]))
            .0?
        {
            Ok(term) => Ok(term),
            Err(failed) => panic!("the call is refused: {}", failed.into_parts().0.name()),
        }
    };
    p.m.bodies.push((ClauseId(1), Rc::new(served)));
    let term = made(compile(&mut p.m, &f));
    let print = p.m.show_term(&term);
    // The call descends at depth one, so the split of v is `ind`, with the reach n:
    let motive = "(elim_Vec A (λ n. (λ v'. ((n' : ℕ) → ((q : (Id ℕ n (suc n'))) → A))))";
    assert!(print.contains(motive), "{print}");
    // cons: Heads; the bare field against the copy, which stands after it, goes to Binder, by J, Ξ empty:
    assert!(
        print.contains("(J ℕ n (λ n''. (λ q'. A)) ((elim_Vec A "),
        "{print}"
    );
    // the inner cons: Binder n ≔ suc k, the block k left out, Ξ = x , y , ys , h; the call is h k refl:
    let leaf = "(λ p1000'. (λ p1002'. (λ p1003'. (λ xs'''. (xs''' p1001 refl)))))";
    assert!(print.contains(leaf), "{print}");
    // both clauses by refl
    let (_, a) = p.m.outer("A", p.type0);
    let [x, y] = ["x", "y"].map(|name| p.m.outer(name, a).1);
    let (_, k) = p.m.outer("k", p.nat);
    let vec_k = p.m.data_value(vec, vec![a], vec![k]);
    let (_, ys) = p.m.outer("ys", vec_k);
    let empty = p.m.con_value(nil, vec![]);
    let one = p.m.con_value(cons, vec![zero, x, empty]);
    assert!(holds(&mut p, &term, &[a, zero, one], x, a));
    let shorter = p.m.con_value(cons, vec![k, y, ys]);
    let suc_k = p.suc_value(k);
    let longer = p.m.con_value(cons, vec![suc_k, x, shorter]);
    let whole = ok(p.m.eval(&term));
    let expected = apply(&mut p, whole, &[a, k, shorter]);
    assert!(holds(&mut p, &term, &[a, suc_k, longer], expected, a));
}

// ---- Law 2

/// `M' ≡ M[σ]` (1.3): the term emitted at the base, under σ, converts with the term emitted at the instance.
fn law_2(p: &mut Prelude, base: &Rc<Term>, at_sigma: &Rc<Term>, sigma: &[(VarId, Val)], ty: Val) {
    let base = ok(p.m.eval(base));
    let base = ok(p.m.instance(base, sigma));
    let at_sigma = ok(p.m.eval(at_sigma));
    let ty = ok(p.m.instance(ty, sigma));
    assert!(ok(judge::converts(&mut p.m, at_sigma, base, ty)).is_ok());
}

#[test]
fn law_2_where_a_goal_stops_depending() {
    // tl's text (X/TR1-tail) at an open R, and at R := λ _ _ _. ℕ, where nothing names x̂, q or b any more:
    // every motive still binds all of Ξ, every equation is still stated, and the J' on α still stands.
    let mut p = Prelude::new();
    let (_, a) = p.m.outer("A", p.type0);
    let vec_suc: Over = &move |p, v| {
        let suc = p.suc_value(v[0]);
        p.vec_ty(a, suc)
    };
    let r_ty = pi(
        &mut p,
        vec![("m", &nat), ("x", vec_suc), ("b", &nat)],
        &type0,
    );
    let (r_var, r) = p.m.outer("R", r_ty);
    let goal: Over = &move |p, v| apply(p, r, v);
    let ty = pi(&mut p, vec![("m", &nat), ("x", vec_suc), ("b", &nat)], goal);
    let leaf_ty = pi(&mut p, vec![("m", &nat), ("x", vec_suc), ("b", &nat)], goal);
    let (_, leaf) = p.m.outer("leaf", leaf_ty);
    let cons = p.cons;
    let patterns = || vec![var(0), con(cons, vec![var(1), var(2), var(3)]), var(4)];
    // the body is 'leaf m (cons m a v) b' at both; it is built from the leaf's own values
    let of = move |m: &mut Model, at: &Leaf<M>| {
        let whole = m.con_value(cons, vec![named(at, 0), named(at, 2), named(at, 3)]);
        let args = [named(at, 0), whole, named(at, 4)];
        let args = args.iter().map(|v| m.quote(*v)).collect::<Result<_, _>>()?;
        let head = m.quote(leaf)?;
        Ok(Sem::app(m, head, args))
    };
    for id in [0, 1] {
        p.m.bodies.push((ClauseId(id), Rc::new(of)));
    }
    let base = made(compile(
        &mut p.m,
        &function(ty, vec![clause(0, patterns())]),
    ));
    let constant = {
        let binders: Vec<VarId> = ["m", "x", "b"].map(|n| p.m.generic(n, p.nat).0).to_vec();
        binders
            .into_iter()
            .rev()
            .fold(p.nat, |body, x| p.m.lam_value(x, body))
    };
    let sigma = [(r_var, constant)];
    let ty_at_sigma = ok(p.m.instance(ty, &sigma));
    let at_sigma = made(compile(
        &mut p.m,
        &function(ty_at_sigma, vec![clause(1, patterns())]),
    ));
    law_2(&mut p, &base, &at_sigma, &sigma, ty);
}

#[test]
fn law_2_where_a_side_becomes_a_variable() {
    // Section 2's worked example (X/TR6-law2): c : (m : ℕ) → E m ; f : (n : ℕ) → E (h n) → ℕ ; f n (c m) = m.
    // The scrutinee's side 'h n' is *other* at the base and IS n at h := λ z. z. Field fires on m's bare place.
    let mut p = Prelude::new();
    let (i, _) = p.m.generic("i", p.nat);
    let sort = p.m.declare_data("E", 0, vec![], vec![i]);
    let (m, m_value) = p.m.generic("m", p.nat);
    let c = p.m.declare_con(sort, "c", vec![(m, false)], vec![m_value]);
    let endo = p.m.arrow(p.nat, p.nat);
    let (h_var, h) = p.m.outer("h", endo);
    let e_at: Over = &move |p, v| {
        let index = apply(p, h, &[v[0]]);
        p.m.data_value(sort, vec![], vec![index])
    };
    let ty = pi(&mut p, vec![("n", &nat), ("x", e_at)], &nat);
    let patterns = || vec![var(0), con(c, vec![var(1)])];
    body(&mut p, 0, None, &[1]);
    body(&mut p, 1, None, &[1]);
    let base = made(compile(
        &mut p.m,
        &function(ty, vec![clause(0, patterns())]),
    ));
    let (z, z_value) = p.m.generic("z", p.nat);
    let sigma = [(h_var, p.m.lam_value(z, z_value))];
    let ty_at_sigma = ok(p.m.instance(ty, &sigma));
    let at_sigma = made(compile(
        &mut p.m,
        &function(ty_at_sigma, vec![clause(1, patterns())]),
    ));
    law_2(&mut p, &base, &at_sigma, &sigma, ty);
}

// ---- the specification's own texts: the clauses against the term written by hand

/// Reads a text in which a function by clauses stands beside the term written by hand by the rules, with
/// each clause stated of both, and `agree : … → Id _ (f x̄) (f·hand x̄)`. The clauses are compiled by this
/// crate; every statement must hold by `refl`, at open arguments. Two stuck eliminators convert only if
/// their motives, methods and spines do, so `agree` holds the emitted term to the hand's, binder for binder.
fn agrees(text: &str) {
    use crate::model::read::{Program, Serve};
    let mut p = Program::new();
    let serve: Serve = Rc::new(crate::rec::serve);
    let mut compile = |m: &mut Model, f: &Function<M>| {
        compile(m, f).map_err(|ended| match ended {
            crate::why::Ended::Refused(failed) => word(&failed.into_parts().0).to_owned(),
            crate::why::Ended::Stopped(_) => "stopped".to_owned(),
        })
    };
    p.read(text, &serve, &mut compile).unwrap();
    assert!(p.statements.iter().any(|s| s.0.starts_with("agree")));
    let failed: Vec<&str> = (p.statements.iter().filter(|s| !s.1).map(|s| s.0.as_str())).collect();
    assert!(failed.is_empty(), "{failed:?}");
}

#[test]
fn tr1_tail() {
    agrees(include_str!("../../tests/fx/tr1-tail.antt"));
}

#[test]
fn tr8_a_dependent_index() {
    agrees(include_str!("../../tests/fx/tr8-dependent-index.antt"));
}

#[test]
fn tr12_keep() {
    agrees(include_str!("../../tests/fx/tr12-keep.antt"));
}

#[test]
fn tr20_zip_an_ind_node_with_a_reach() {
    agrees(include_str!("../../tests/fx/tr20-zip.antt"));
}

#[test]
fn tr25_le_trans_two_indices_and_a_reach_of_three() {
    agrees(include_str!("../../tests/fx/tr25-le-trans.antt"));
}

// ---- the night's fixtures: clauses against the term written by hand by the rules

/// A refusal, in a word.
fn word(why: &crate::why::Why<M>) -> &'static str {
    use crate::why::Why;
    match why {
        Why::Stuck(_) => "Stuck",
        Why::MissingCase { .. } => "MissingCase",
        Why::Unreachable { .. } => "Unreachable",
        Why::NotExactSplit { .. } => "NotExactSplit",
        Why::NotData { .. } => "NotData",
        Why::Inaccessible { .. } => "Inaccessible",
        Why::NotStructural { .. } => "NotStructural",
        Why::StaysOver { .. } => "StaysOver",
        Why::Internal(_) => "Internal",
        Why::WaitsOn { .. } => "WaitsOn",
        Why::Limit { .. } => "Limit",
        Why::RefusedOutside => "RefusedOutside",
        Why::CallDiffers { .. } => "CallDiffers",
        Why::CallsEquationFails { .. } => "CallsEquationFails",
        Why::CallHasNoHead { .. } => "CallHasNoHead",
        Why::IndexLeaf { .. } => "IndexLeaf",
        Why::ParametersInTheReach { .. } => "ParametersInTheReach",
        Why::ReachNotMovable { .. } => "ReachNotMovable",
        Why::NoBelow { .. } => "NoBelow",
        Why::Overlap { .. } => "Overlap",
        Why::Arity { .. } => "Arity",
        _ => "another refusal",
    }
}

/// One fixture: Prelude, src (compiled by this crate), hand, stated, agree. What it ends in, in a line.
fn run_fixture(dir: &std::path::Path) -> String {
    use crate::model::read::{Program, Serve};
    let mut p = Program::new();
    let serve: Serve = Rc::new(crate::rec::serve);
    let mut compile = |m: &mut Model, f: &Function<M>| {
        compile(m, f).map_err(|ended| match ended {
            crate::why::Ended::Refused(failed) => match failed.into_parts().0 {
                crate::why::Why::RefusedOutside => {
                    format!("OUTSIDE {}", m.said_outside.clone().unwrap_or_default())
                }
                why => format!("REFUSED {}", word(&why)),
            },
            crate::why::Ended::Stopped(_) => "STOPPED".to_owned(),
        })
    };
    for file in ["Prelude", "src", "hand", "stated", "agree"] {
        let Ok(text) = std::fs::read_to_string(dir.join(format!("{file}.antt"))) else {
            continue;
        };
        if let Err(why) = p.read(&text, &serve, &mut compile) {
            let why: String = why.chars().take(90).collect();
            let ours = ["REFUSED", "STOPPED", "OUTSIDE"];
            return if ours.iter().any(|word| why.starts_with(word)) {
                why
            } else {
                format!("UNREAD {file}: {why}")
            };
        }
    }
    let failed: Vec<&str> = (p.statements.iter().filter(|s| !s.1).map(|s| s.0.as_str())).collect();
    if failed.is_empty() {
        "PASS".to_owned()
    } else {
        format!("DIFFERS {}", failed.join(" "))
    }
}

/// Runs every fixture under `fx-local`, a folder beside `src` that is not part of the crate: a copy of the
/// texts of harness/terms/fx. It prints a line for each that does not pass, and the counts. With no such
/// folder it does nothing.
#[test]
#[ignore = "wants the fixtures' folder; run by name"]
fn the_nights_fixtures() {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("fx-local");
    let Ok(dirs) = std::fs::read_dir(root) else {
        return;
    };
    let mut dirs: Vec<_> = dirs.flatten().map(|d| d.path()).collect();
    dirs.sort();
    std::panic::set_hook(Box::new(|_| {}));
    let mut counts = std::collections::BTreeMap::new();
    for dir in dirs {
        let name = dir.file_name().unwrap().to_string_lossy().into_owned();
        let line = std::panic::catch_unwind(|| run_fixture(&dir)).unwrap_or_else(|panic| {
            let said = panic.downcast_ref::<String>().cloned();
            let said = said.or(panic.downcast_ref::<&str>().map(|s| (*s).to_owned()));
            let said: String = said.unwrap_or_default().chars().take(90).collect();
            format!("PANIC {said}")
        });
        let kind = line.split(' ').next().unwrap_or("").to_owned();
        *counts.entry(kind).or_insert(0) += 1;
        if line != "PASS" {
            println!("FX {name}: {line}");
        }
    }
    println!("FX COUNTS {counts:?}");
}
