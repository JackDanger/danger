// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The tree's tests, on the model: each rule by its own function, and then whole functions. Where a
//! test has the shape of one of the specification's run texts, it cites that text by the name that the
//! rule's own [RUN …] mark gives it.

use super::column::{self, Next};
use super::indirect::indirect;
use super::{Alive, at_the_root, beneath, cases, compile, every_clause_has_its_leaf, sort};
use crate::deriv::Outcome;
use crate::judge;
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, Model, Span, Val, VarId};
use crate::sem::{Asked, Bound, ElimHead, Hint, Leaf, Premise, Rule, Sem, SortOf, Typed};
use crate::state::{Entry, NodeId, Parts, Role, Slot, State, Variable};
use crate::text::{
    Body, Clause, ClauseId, Form, Function, FunctionId, Named, Pat, PatPlace, PatVar, Unserved,
};
use crate::unify;
use crate::why::{Ended, HeadKind, Made, Why};
use std::rc::Rc;

const BY: Asked = Asked {
    rule: Rule::Binder,
    premise: Premise::Carrying,
};

fn ok<R>(answer: Result<R, crate::stop::Stop>) -> R {
    answer.unwrap_or_else(|_| panic!("a judgment stopped"))
}

fn made<R>(made: Made<Model, R>) -> R {
    made.unwrap_or_else(|_| panic!("expected an answer, and it was refused or stopped"))
}

fn why<R>(made: Made<Model, R>) -> Why<M> {
    match made {
        Err(Ended::Refused(failed)) => failed.into_parts().0,
        Err(Ended::Stopped(_)) => panic!("expected a refusal, and the judgment stopped"),
        Ok(_) => panic!("expected a refusal, and it was admitted"),
    }
}

// ---- the text

fn var(name: u32) -> Pat<M> {
    Pat::Variable {
        name: PatVar(name),
        at: Span(1000 + name),
    }
}

fn blank() -> Pat<M> {
    Pat::blank(Span(999))
}

/// `c p̄`, at the span `at`.
fn con(c: ConId, explicit: Vec<Pat<M>>, at: u32) -> Pat<M> {
    Pat::Con {
        cons: vec![c],
        explicit: explicit.into(),
        named: Vec::new().into(),
        at: Span(at),
    }
}

fn tuple(parts: Vec<Pat<M>>, at: u32) -> Pat<M> {
    Pat::Tuple {
        parts: parts.into(),
        labels: crate::text::Labels::places(),
        at: Span(at),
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

/// `(x₁ : A₁) … (xₙ : Aₙ) → ℕ`, each type made from the values of the earlier binders.
fn telescope(p: &mut Prelude, binders: Vec<(&str, &dyn Fn(&mut Prelude, &[Val]) -> Val)>) -> Val {
    let mut vars = Vec::new();
    let mut values = Vec::new();
    for (name, ty) in binders {
        let ty = ty(p, &values);
        let (x, value) = p.m.generic(name, ty);
        vars.push(x);
        values.push(value);
    }
    vars.into_iter()
        .rev()
        .fold(p.nat, |cod, x| p.m.pi_value(x, cod))
}

fn nat(p: &mut Prelude, _: &[Val]) -> Val {
    p.nat
}

fn pair_of_nats(p: &mut Prelude, _: &[Val]) -> Val {
    p.pair_ty(p.nat, p.nat)
}

/// The root's state and clauses.
fn root(p: &mut Prelude, f: &Function<M>) -> (State<M>, Vec<Alive<M>>) {
    let st = made(State::initial(&mut p.m, Form::Clauses, f));
    let alive = at_the_root(&st, f);
    (st, alive)
}

fn bound(st: &State<M>, position: usize) -> Bound<M> {
    st.delta[position].as_variable().unwrap().bound
}

/// `x ≔ value`, as a solution leaves the state (7.9): x leaves, what stands after it is bound again.
fn solve(p: &mut Prelude, st: &mut State<M>, x: VarId, value: Val) {
    let xi = st.movable_after(st.position(x).unwrap(), &[]);
    ok(st.bind_again(&mut p.m, vec![(x, value)], &[x], &xi, BY));
}

fn shown(p: &mut Prelude, st: &State<M>, slot: Slot) -> String {
    let (value, _) = ok(st.label.read(&mut p.m, slot));
    p.m.show(value)
}

fn delta(p: &Prelude, st: &State<M>) -> Vec<String> {
    st.delta
        .iter()
        .map(|e| p.m.show(e.as_variable().unwrap().bound.ty))
        .collect()
}

// ---- 4.1

#[test]
fn a_variable_occurs_once_and_a_clause_names_no_hypothesis() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat), ("b", &nat)]);
    let suc = p.suc;
    let f = function(
        ty,
        vec![clause(0, vec![var(7), con(suc, vec![var(7)], 50)])],
    );
    let Why::NonLinear { variable, places } = why(compile(&mut p.m, &f)) else {
        panic!("another refusal")
    };
    assert!(variable == PatVar(7) && places.len() == 2);

    let named = Pat::WithHypothesis {
        field: Rc::new(var(1)),
        hypothesis: Some(PatVar(2)),
        at: Span(60),
    };
    let f = function(ty, vec![clause(0, vec![var(0), con(suc, vec![named], 50)])]);
    assert!(matches!(
        why(compile(&mut p.m, &f)),
        Why::Scope {
            named: Some(PatVar(2)),
            place: Span(60)
        }
    ));
}

// ---- 4.2: the root

#[test]
fn at_the_root_every_clause_is_alive_with_a_constraint_for_each_argument() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat), ("b", &nat)]);
    let (zero, suc) = (p.zero, p.suc);
    let f = function(
        ty,
        vec![
            clause(0, vec![con(zero, vec![], 50), var(0)]),
            clause(1, vec![con(suc, vec![var(0)], 51), blank()]),
        ],
    );
    let (st, alive) = root(&mut p, &f);
    assert_eq!(st.label.columns, [Slot(0), Slot(1)]);
    assert!(alive.len() == 2 && alive[0].open.len() == 1 && alive[0].open[0].0 == Slot(0));
    assert_eq!(alive[0].names, [(PatVar(0), Slot(1))]);
    assert!(alive[1].names.is_empty() && alive[1].open.len() == 1);
}

// ---- 4.4

#[test]
fn two_clauses_alive_and_solved_overlap() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat)]);
    let f = function(ty, vec![clause(0, vec![var(0)]), clause(1, vec![blank()])]);
    let (st, alive) = root(&mut p, &f);
    let both = column::first_match(&mut p.m, &f, &st, &mut alive.clone());
    let Why::Overlap { clauses, .. } = why(both) else {
        panic!("another refusal")
    };
    assert_eq!(clauses.len(), 2);
    // one alone is a leaf
    assert!(matches!(
        made(column::next(&mut p.m, &f, &st, &alive[..1])),
        Next::Leaf(one) if one.clause == ClauseId(0)
    ));
}

// ---- 4.5

/// 4.5's own example: `f zero (suc m) ; f n zero ; f (suc n) (suc m)`.
fn the_three_clauses(p: &mut Prelude, order: [usize; 3]) -> Function<M> {
    let ty = telescope(p, vec![("a", &nat), ("b", &nat)]);
    let (zero, suc) = (p.zero, p.suc);
    let clauses = [
        clause(0, vec![con(zero, vec![], 50), con(suc, vec![var(0)], 51)]),
        clause(1, vec![var(0), con(zero, vec![], 52)]),
        clause(
            2,
            vec![con(suc, vec![var(0)], 53), con(suc, vec![var(1)], 54)],
        ),
    ];
    function(ty, order.iter().map(|&k| clauses[k].clone()).collect())
}

#[test]
fn the_leftmost_column_at_which_every_clause_has_a_constructor_is_split() {
    for order in [[0, 1, 2], [2, 1, 0], [1, 0, 2]] {
        let mut p = Prelude::new();
        let f = the_three_clauses(&mut p, order);
        let (st, alive) = root(&mut p, &f);
        let Next::Split { x, .. } = made(column::next(&mut p.m, &f, &st, &alive)) else {
            panic!("no split")
        };
        // column 2, whatever the order of the clauses
        assert!(x == bound(&st, 1).var);
    }
}

#[test]
fn with_no_column_of_constructors_the_first_clause_names_the_column() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat), ("b", &nat)]);
    let zero = p.zero;
    let f = function(
        ty,
        vec![
            clause(0, vec![var(0), con(zero, vec![], 50)]),
            clause(1, vec![var(0), var(1)]),
        ],
    );
    let (st, alive) = root(&mut p, &f);
    let Next::Split { x, .. } = made(column::next(&mut p.m, &f, &st, &alive)) else {
        panic!("no split")
    };
    assert!(x == bound(&st, 1).var);
}

/// `(n : ℕ) → HL n → Fin n → ℕ`, with `HL zero = ℕ ; HL (suc k) = ℕ × ℕ`: an eliminator stuck on n, so that `HL n` has
/// no head form.
fn get(p: &mut Prelude) -> Val {
    let hl_n = |p: &mut Prelude, v: &[Val]| {
        let (x, _) = p.m.generic("x", p.nat);
        let universe = ok(p.m.quote(p.type0));
        let head = ElimHead {
            sort: p.nat_sort,
            levels: Vec::new(),
            motive_level: 1,
            ps: Vec::new(),
            motive: p.m.lam(x, universe),
            siblings: Vec::new(),
        };
        let pair = p.pair_ty(p.nat, p.nat);
        let (at_zero, pair) = (ok(p.m.quote(p.nat)), ok(p.m.quote(pair)));
        let (k, _) = p.m.generic("k", p.nat);
        let (h, _) = p.m.generic("h", p.type0);
        let at_suc = p.m.lam(h, pair);
        let at_suc = p.m.lam(k, at_suc);
        let scrutinee = ok(p.m.quote(v[0]));
        let term =
            p.m.elim(&head, vec![at_zero, at_suc], Vec::new(), scrutinee);
        ok(p.m.eval(&term))
    };
    let fin_n = |p: &mut Prelude, v: &[Val]| p.m.data_value(p.fin, vec![], vec![v[0]]);
    telescope(p, vec![("n", &nat), ("h", &hl_n), ("i", &fin_n)])
}

#[test]
fn a_column_whose_type_has_no_head_form_is_refused_though_a_later_column_qualifies() {
    // 4.5: get (x , xs) (fz k) = x ; get (x , xs) (fs k i) = get xs i. The column is taken by the text: the leftmost
    // that qualifies is h's, and `HL n` has no head form.
    let mut p = Prelude::new();
    let ty = get(&mut p);
    let (fz, fs) = (p.fz, p.fs);
    let clause_at = |id: u32, later: Pat<M>| {
        clause(
            id,
            vec![blank(), tuple(vec![var(0), var(1)], 50 + id), later],
        )
    };
    let f = function(
        ty,
        vec![
            clause_at(0, con(fz, vec![var(2)], 60)),
            clause_at(1, con(fs, vec![var(2), var(3)], 61)),
        ],
    );
    let (st, alive) = root(&mut p, &f);
    assert!(matches!(
        why(column::next(&mut p.m, &f, &st, &alive)),
        Why::ExpectedRecord {
            x: Some(_),
            pattern: Span(50),
            head: HeadKind::Stuck,
            ..
        }
    ));
}

#[test]
fn at_a_type_with_no_head_form_a_tuple_is_told_as_no_record_and_a_constructor_as_no_data() {
    let mut p = Prelude::new();
    let ty = get(&mut p);
    let zero = p.zero;
    // a tuple there, and no other column open
    let f = function(
        ty,
        vec![clause(
            0,
            vec![blank(), tuple(vec![var(0), var(1)], 50), var(2)],
        )],
    );
    let (st, alive) = root(&mut p, &f);
    assert!(matches!(
        why(column::next(&mut p.m, &f, &st, &alive)),
        Why::ExpectedRecord {
            x: Some(_),
            pattern: Span(50),
            head: HeadKind::Stuck,
            ..
        }
    ));
    // a constructor there
    let f = function(
        ty,
        vec![clause(0, vec![blank(), con(zero, vec![], 50), var(2)])],
    );
    let (st, alive) = root(&mut p, &f);
    assert!(matches!(
        why(column::next(&mut p.m, &f, &st, &alive)),
        Why::NotData {
            x: Some(_),
            pattern: Span(50),
            head: HeadKind::Stuck,
            ..
        }
    ));
}

#[test]
fn a_column_is_opened_when_some_clause_writes_a_tuple_and_the_others_a_name() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("p", &pair_of_nats), ("b", &nat)]);
    let (zero, suc) = (p.zero, p.suc);
    let f = function(
        ty,
        vec![
            clause(0, vec![var(0), con(zero, vec![], 50)]),
            clause(
                1,
                vec![tuple(vec![var(0), var(1)], 51), con(suc, vec![var(2)], 52)],
            ),
        ],
    );
    let (st, alive) = root(&mut p, &f);
    let Next::Open { x, at } = made(column::next(&mut p.m, &f, &st, &alive)) else {
        panic!("no opening")
    };
    assert!(x == bound(&st, 0).var && at == Span(51));
}

// ---- 4.6, 18.7

#[test]
fn a_pattern_is_held_to_the_declaration_before_the_split_is_made() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat)]);
    let (suc, tt) = (p.suc, p.tt);
    let refusal = |p: &mut Prelude, pat: Pat<M>| {
        let f = function(ty, vec![clause(0, vec![pat])]);
        let (st, alive) = root(p, &f);
        why(column::next(&mut p.m, &f, &st, &alive))
    };
    assert!(matches!(
        refusal(&mut p, con(tt, vec![], 50)),
        Why::WrongConstructor {
            place: Span(50),
            ..
        }
    ));
    // q2 (suc a b) = a: two arguments, where `suc` has one field
    assert!(matches!(
        refusal(&mut p, con(suc, vec![var(0), var(1)], 50)),
        Why::ConstructorArity {
            found: 2,
            fields: 1,
            ..
        }
    ));
    let named = Pat::Con {
        cons: vec![suc],
        explicit: vec![var(0)].into(),
        named: vec![Named {
            positions: vec![None],
            name_at: Span(60),
            after: 0,
            passed_over: false,
            pat: var(1),
        }]
        .into(),
        at: Span(50),
    };
    assert!(matches!(
        refusal(&mut p, named),
        Why::NoSuchField { name: Span(60), .. }
    ));
    // an overloaded name is resolved by the type
    let either = Pat::Con {
        cons: vec![tt, suc],
        explicit: vec![var(0)].into(),
        named: Vec::new().into(),
        at: Span(50),
    };
    let f = function(ty, vec![clause(0, vec![either])]);
    let (st, alive) = root(&mut p, &f);
    assert!(matches!(
        made(column::next(&mut p.m, &f, &st, &alive)),
        Next::Split { .. }
    ));
}

#[test]
fn a_clause_goes_to_the_case_of_its_constructor_and_to_no_other() {
    let mut p = Prelude::new();
    let f = the_three_clauses(&mut p, [0, 1, 2]);
    let (mut st, alive) = root(&mut p, &f);
    // the case `suc` of the split of column 2
    let declared = ok(p.m.declared(p.nat_sort, Span(0)));
    let decl = declared.con(p.suc).unwrap().1;
    let field = Bound::fresh(&mut p.m, p.nat, Hint::Field(p.suc, 0));
    let here = made(sort(
        &mut p.m,
        &mut st,
        Slot(1),
        decl,
        &[field],
        &[],
        &alive,
    ));
    assert_eq!(here.iter().map(|a| a.clause.0).collect::<Vec<_>>(), [0, 2]);
    // the field has a new slot, direct, listed as the part of x's
    let Parts::Con(c, parts) = &st.label.row(Slot(1)).parts else {
        panic!("no parts")
    };
    let [of_the_field] = parts[..] else {
        panic!("suc has one field, so x's slot has one part")
    };
    assert!(*c == p.suc);
    assert!(st.label.row(of_the_field).own == Some(field.var));
    // clause 0's `suc m` is replaced by `z /? m`, which is solved
    assert_eq!(here[0].names, [(PatVar(0), of_the_field)]);
    assert!(here[0].open.len() == 1 && here[0].open[0].0 == Slot(0));
    // the order of columns: by the argument, then depth first
    assert_eq!(st.label.in_order(), [Slot(0), Slot(1), of_the_field]);
}

#[test]
fn two_constraints_on_one_slot_must_name_one_constructor() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat)]);
    let (zero, suc) = (p.zero, p.suc);
    let f = function(ty, vec![clause(0, vec![con(suc, vec![var(0)], 50)])]);
    let (st, mut alive) = root(&mut p, &f);
    let declared = ok(p.m.declared(p.nat_sort, Span(0)));
    let held = |p: &mut Prelude, alive: &[Alive<M>]| {
        let (family, ty) = (p.nat_sort, p.nat);
        cases::held_to_the_declaration(&mut p.m, &f, &st, Slot(0), family, ty, &declared, alive)
    };
    let sent = PatPlace::column(0);
    (alive[0].open).push((Slot(0), con(suc, vec![blank()], 51), sent.clone()));
    assert!(held(&mut p, &alive).is_ok());
    alive[0].open.push((Slot(0), con(zero, vec![], 52), sent));
    let Err(failed) = held(&mut p, &alive) else {
        panic!("admitted")
    };
    assert!(matches!(failed.into_parts().0, Why::Unreachable { .. }));
}

// ---- 4.7

/// `(m n : ℕ) → ℕ` with one clause `f _ pat` for each of `pats`, and then `n ≔ value(m)`: n's slot is indirect.
fn at_a_solved_slot(
    p: &mut Prelude,
    pats: Vec<Pat<M>>,
    value: impl Fn(&mut Prelude, Val) -> Val,
) -> (Function<M>, State<M>, Vec<Alive<M>>) {
    let ty = telescope(p, vec![("m", &nat), ("n", &nat)]);
    let clauses = pats.into_iter().enumerate();
    let f = function(
        ty,
        clauses
            .map(|(k, pat)| clause(k as u32, vec![blank(), pat]))
            .collect(),
    );
    let (mut st, alive) = root(p, &f);
    let (m, n) = (bound(&st, 0), bound(&st, 1));
    let value = value(p, m.value);
    solve(p, &mut st, n.var, value);
    assert!(st.label.row(Slot(1)).own.is_none());
    (f, st, alive)
}

#[test]
fn rows_3_and_5_a_constructor_goes_on_to_the_fields_and_a_variable_to_its_own_slot() {
    let mut p = Prelude::new();
    let suc = p.suc;
    let pat = con(suc, vec![con(suc, vec![var(0)], 51)], 50);
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
    // row 3 made a new, indirect slot that holds m; row 5 sent `suc k` on to m's own slot
    let Parts::Con(c, parts) = &st.label.row(Slot(1)).parts else {
        panic!("row 3 gives the slot its constructor's parts")
    };
    let [of_the_field] = parts[..] else {
        panic!("suc has one field")
    };
    assert!(*c == suc);
    assert!(st.label.row(of_the_field).own.is_none() && shown(&mut p, &st, of_the_field) == "m");
    assert!(alive[0].open.len() == 1 && alive[0].open[0].0 == Slot(0));
    assert!(alive[0].open[0].1.at() == Span(51));
    // and column 1 is then split
    let m = bound(&st, 0).var;
    assert!(matches!(
        made(column::next(&mut p.m, &f, &st, &alive)),
        Next::Split { x, at: Span(51) } if x == m
    ));
}

#[test]
fn row_4_another_constructor_drops_the_clause_which_then_reaches_no_leaf() {
    let mut p = Prelude::new();
    let zero = p.zero;
    let pat = con(zero, vec![], 50);
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    let Why::Unreachable {
        clause, dropped_by, ..
    } = why(indirect(&mut p.m, &f, &mut st, &mut alive))
    else {
        panic!("another refusal")
    };
    assert!(clause.id == ClauseId(0) && dropped_by.len() == 1);
    assert_eq!(p.m.show(dropped_by[0].value), "(suc m)");
}

#[test]
fn at_row_4_a_constructor_of_another_type_is_told_as_at_a_split() {
    let mut p = Prelude::new();
    let pat = con(p.tt, vec![], 50);
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    assert!(matches!(
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        Why::WrongConstructor {
            place: Span(50),
            ..
        }
    ));
}

#[test]
fn row_7_anything_else_is_inaccessible_and_an_instance_may_admit_it() {
    let mut p = Prelude::new();
    let endo = p.m.arrow(p.nat, p.nat);
    let (g, g_value) = p.m.outer("g", endo);
    let suc = p.suc;
    let pat = || con(suc, vec![var(0)], 50);
    let stuck = move |p: &mut Prelude, m| ok(p.m.apply(g_value, m));
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat()], stuck);
    assert!(matches!(
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        Why::Inaccessible {
            pattern: Span(50),
            ..
        }
    ));
    // at g := λ x. x the value IS m: row 5. The converse of Law 2 is not claimed (1.3).
    let (x, x_value) = p.m.generic("x", p.nat);
    let id = p.m.lam_value(x, x_value);
    let at_sigma = move |p: &mut Prelude, m| {
        let gm = ok(p.m.apply(g_value, m));
        ok(p.m.instance(gm, &[(g, id)]))
    };
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat()], at_sigma);
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
    assert!(alive[0].open[0].0 == Slot(0));
}

/// `(z p : ℕ × ℕ) → ℕ`, one clause `f _ pat`, and then `p ≔ value(z)`.
fn at_a_solved_pair(
    p: &mut Prelude,
    pat: Pat<M>,
    value: impl Fn(&mut Prelude, Val) -> Val,
) -> (Function<M>, State<M>, Vec<Alive<M>>) {
    let ty = telescope(p, vec![("z", &pair_of_nats), ("p", &pair_of_nats)]);
    let f = function(ty, vec![clause(0, vec![blank(), pat])]);
    let (mut st, alive) = root(p, &f);
    let (z, pair) = (bound(&st, 0), bound(&st, 1));
    let value = value(p, z.value);
    solve(p, &mut st, pair.var, value);
    (f, st, alive)
}

#[test]
fn row_1_a_tuple_reads_projections_and_opens_nothing_also_at_a_live_variable() {
    // 4.7's run text L2-law: the base's value is `h z`, no variable; at h := λ x. x it IS z. Row 1
    // asks no head form of the value, so base and instance do the same.
    let mut p = Prelude::new();
    let pair = p.pair_ty(p.nat, p.nat);
    let endo = p.m.arrow(pair, pair);
    let (h, h_value) = p.m.outer("h", endo);
    let (x, x_value) = p.m.generic("x", pair);
    let id = p.m.lam_value(x, x_value);
    let pat = || tuple(vec![var(0), var(1)], 50);
    let base = move |p: &mut Prelude, z| ok(p.m.apply(h_value, z));
    let instance = move |p: &mut Prelude, z| {
        let hz = ok(p.m.apply(h_value, z));
        ok(p.m.instance(hz, &[(h, id)]))
    };
    let mut seen = Vec::new();
    for value in [&base as &dyn Fn(&mut Prelude, Val) -> Val, &instance] {
        let (f, mut st, mut alive) = at_a_solved_pair(&mut p, pat(), value);
        assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
        assert!(alive[0].open.is_empty());
        let Parts::Tuple(parts, _) = &st.label.row(Slot(1)).parts else {
            panic!("row 1 gives the slot a tuple's parts")
        };
        let [first, second] = parts[..] else {
            panic!("the pair has two parts")
        };
        assert_eq!(alive[0].names, [(PatVar(0), first), (PatVar(1), second)]);
        assert!(st.label.row(first).own.is_none() && st.label.row(second).own.is_none());
        // z is still whole
        assert_eq!(st.delta.len(), 1);
        seen.push((shown(&mut p, &st, first), shown(&mut p, &st, second)));
    }
    assert_eq!(seen[0], ("(h z).0".to_owned(), "(h z).1".to_owned()));
    assert_eq!(seen[1], ("z.0".to_owned(), "z.1".to_owned()));
}

#[test]
fn row_2_a_tuple_at_no_record_type_or_of_another_arity_is_refused() {
    let mut p = Prelude::new();
    let pat = tuple(vec![var(0), var(1)], 50);
    let (f, mut st, mut alive) = at_a_solved_slot(&mut p, vec![pat], |p, m| p.suc_value(m));
    assert!(matches!(
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        Why::ExpectedRecord {
            x: None,
            pattern: Span(50),
            head: HeadKind::Data,
            ..
        }
    ));
    let pat = tuple(vec![var(0), var(1), var(2)], 50);
    let (f, mut st, mut alive) = at_a_solved_pair(&mut p, pat, |_, z| z);
    assert!(matches!(
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        Why::TupleArity {
            x: None,
            found: 3,
            wanted: 2,
            ..
        }
    ));
}

#[test]
fn row_6_a_constructor_at_a_component_asks_for_the_opening() {
    // (z : ℕ × ℕ) (n : ℕ), n ≔ z.0, and `suc k` at n's slot
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("z", &pair_of_nats), ("n", &nat)]);
    let suc = p.suc;
    let f = function(
        ty,
        vec![clause(0, vec![blank(), con(suc, vec![var(0)], 50)])],
    );
    let (mut st, mut alive) = root(&mut p, &f);
    let (z, n) = (bound(&st, 0), bound(&st, 1));
    let first = p.m.field(p.pair, 0);
    let z0 = ok(p.m.project(z.value, first));
    solve(&mut p, &mut st, n.var, z0);
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)) == Some((z.var, Span(50))));

    // the opening; then the constraint goes to the component's slot, which is direct
    let from = st.copy_from(z.var, None, &[]);
    let stays = ok(judge::what_stays(&mut p.m, &st, z.var, BY, &from))
        .unwrap_or_else(|_| panic!("what stays does not live before z"));
    made(unify::open(
        &mut p.m,
        &mut st,
        z.var,
        stays,
        true,
        BY,
        Span(50),
    ));
    assert_eq!(delta(&p, &st), ["ℕ", "ℕ"]);
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
    let Parts::Tuple(parts, _) = &st.label.row(Slot(0)).parts else {
        panic!("no parts")
    };
    assert!(alive[0].open[0].0 == parts[0]);
    assert!(st.label.row(parts[0]).own == Some(bound(&st, 0).var));
}

/// 4.7's run text L/O3: a variable with no slot of its own, which two slots hold. `(m n : ℕ) → ℕ`, y put in
/// front as a `rec` node's index variable is, `m ≔ y`, `n ≔ y`.
fn two_slots_hold_a_variable_with_none(
    p: &mut Prelude,
    clauses: Vec<Clause<M>>,
) -> (Function<M>, State<M>, Vec<Alive<M>>, VarId) {
    let ty = telescope(p, vec![("m", &nat), ("n", &nat)]);
    let f = function(ty, clauses);
    let (mut st, alive) = root(p, &f);
    let y = Bound::fresh(&mut p.m, p.nat, Hint::Nothing);
    let entry = Variable {
        bound: y,
        sort: SortOf::Kan(0),
        role: Role::Index {
            node: NodeId(0),
            position: 0,
        },
        place: None,
    };
    st.insert(0, vec![Entry::Variable(entry)]);
    for _ in 0..2 {
        let x = bound(&st, 1).var;
        solve(p, &mut st, x, y.value);
    }
    (f, st, alive, y.var)
}

#[test]
fn row_5_a_variable_with_no_slot_takes_the_leftmost_slot_with_such_a_pattern_in_either_order() {
    let mut p = Prelude::new();
    let (zero, suc) = (p.zero, p.suc);
    let at_n = clause(0, vec![var(0), con(suc, vec![var(1)], 50)]);
    let at_m = clause(1, vec![con(zero, vec![], 51), var(0)]);
    for clauses in [vec![at_n.clone(), at_m.clone()], vec![at_m, at_n]] {
        let (f, mut st, mut alive, y) = two_slots_hold_a_variable_with_none(&mut p, clauses);
        assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
        // m's slot, the leftmost, is y's own, whichever clause's constraint stands first
        assert!(st.label.row(Slot(0)).own == Some(y) && st.label.row(Slot(1)).own.is_none());
        assert!(
            alive
                .iter()
                .all(|a| a.open.len() == 1 && a.open[0].0 == Slot(0))
        );
        assert!(matches!(
            made(column::next(&mut p.m, &f, &st, &alive)),
            Next::Split { x, .. } if x == y
        ));
    }
}

#[test]
fn row_5_asks_no_slot_at_which_no_clause_has_a_pattern() {
    // m's slot holds y too, and stands further left; no clause writes a constructor there
    let mut p = Prelude::new();
    let suc = p.suc;
    let at_n = clause(0, vec![var(0), con(suc, vec![var(1)], 50)]);
    let (f, mut st, mut alive, y) = two_slots_hold_a_variable_with_none(&mut p, vec![at_n]);
    assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
    assert!(st.label.row(Slot(1)).own == Some(y) && alive[0].open[0].0 == Slot(1));
    assert!(st.label.row(Slot(0)).own.is_none());
}

/// Why row 5 asks no slot but those with a pattern. Here m's slot holds `g y`, which is *other* at the
/// base and IS y at g := λ x. x. A search for the leftmost slot that holds y would ask m's slot, pass
/// on at its no, and give y n's slot at the base and m's at the instance: two orders of columns.
#[test]
fn row_5_takes_the_same_slot_at_the_base_and_at_an_instance() {
    let mut p = Prelude::new();
    let endo = p.m.arrow(p.nat, p.nat);
    let (g, g_value) = p.m.outer("g", endo);
    let (x, x_value) = p.m.generic("x", p.nat);
    let id = p.m.lam_value(x, x_value);
    let suc = p.suc;
    let mut taken = Vec::new();
    for instance in [false, true] {
        // (m n : ℕ), y in front with no slot; m ≔ g y, n ≔ y; `suc k` at n's slot
        let ty = telescope(&mut p, vec![("m", &nat), ("n", &nat)]);
        let f = function(
            ty,
            vec![clause(0, vec![var(0), con(suc, vec![var(1)], 50)])],
        );
        let (mut st, mut alive) = root(&mut p, &f);
        let y = Bound::fresh(&mut p.m, p.nat, Hint::Nothing);
        let entry = Variable {
            bound: y,
            sort: SortOf::Kan(0),
            role: Role::Index {
                node: NodeId(0),
                position: 0,
            },
            place: None,
        };
        st.insert(0, vec![Entry::Variable(entry)]);
        let mut gy = ok(p.m.apply(g_value, y.value));
        if instance {
            gy = ok(p.m.instance(gy, &[(g, id)]));
        }
        let m = bound(&st, 1).var;
        solve(&mut p, &mut st, m, gy);
        let n = bound(&st, 1).var;
        solve(&mut p, &mut st, n, y.value);
        // what such a search would have been told of m's slot
        let (value, ty) = ok(st.label.read(&mut p.m, Slot(0)));
        let held = Typed {
            value,
            ty: ty.unwrap(),
        };
        let is_y = {
            let more = ok(crate::judge::elements(&mut p.m, held.ty))
                .err()
                .expect("more than one element");
            matches!(ok(crate::judge::value_head(&mut p.m, held.value, &more)), crate::judge::Head::Variable(x) if x == y.var)
        };
        assert_eq!(is_y, instance);
        assert!(made(indirect(&mut p.m, &f, &mut st, &mut alive)).is_none());
        taken.push(st.label.slot_of(y.var).unwrap());
    }
    assert_eq!(taken, [Slot(1), Slot(1)]);
}

// ---- 4.8, 4.9

#[test]
fn an_absurd_clause_is_an_absurd_split_at_a_direct_slot_and_a_leaf_at_an_indirect_one() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("m", &nat), ("n", &nat)]);
    let mut absurd = clause(0, vec![var(0), var(1)]);
    absurd.body = Body::ElimOfNoCase(PatVar(1));
    let f = function(ty, vec![absurd]);
    let (mut st, alive) = root(&mut p, &f);
    let (m, n) = (bound(&st, 0), bound(&st, 1));
    assert!(matches!(
        made(column::next(&mut p.m, &f, &st, &alive)),
        Next::Absurd { y, at: Span(0) } if y == n.var
    ));
    // 4.8's run text L3-law: once an equation has solved y the clause is a leaf, "also where that value
    // IS a live variable"
    solve(&mut p, &mut st, n.var, m.value);
    assert!(matches!(
        made(column::next(&mut p.m, &f, &st, &alive)),
        Next::Leaf(_)
    ));
}

#[test]
fn what_the_clauses_owe_beneath_a_case() {
    let mut p = Prelude::new();
    let ty = telescope(&mut p, vec![("a", &nat)]);
    let f = function(ty, vec![clause(0, vec![var(0)])]);
    let (st, alive) = root(&mut p, &f);
    let none = Unserved::default;
    // yes, and no clause: a missing case
    let yes = || Outcome::Yes {
        state: Box::new(st.clone()),
        steps: Vec::new(),
    };
    for absurd in [false, true] {
        let Why::MissingCase {
            state,
            absurd: told,
        } = why(beneath(
            &mut p.m,
            &f,
            yes(),
            Span(70),
            &st.label,
            Vec::new(),
            none(),
            absurd,
        ))
        else {
            panic!("another refusal")
        };
        assert!(state.len() == 1 && told == absurd);
    }
    // refuted, and no clause: closed, with no rest
    let refuted = || Outcome::Refuted { steps: Vec::new() };
    let (steps, rest) = made(beneath(
        &mut p.m,
        &f,
        refuted(),
        Span(70),
        &st.label,
        Vec::new(),
        none(),
        false,
    ));
    assert!(steps.is_empty() && rest.is_none());
    // refuted, and a clause: unreachable
    assert!(matches!(
        why(beneath(&mut p.m, &f, refuted(), Span(70), &st.label, alive, none(), false)),
        Why::Unreachable { clause, .. } if clause.id == ClauseId(0)
    ));
}

#[test]
#[should_panic(expected = "came to 0 leaves")]
fn a_clause_that_is_lost_is_a_panic() {
    let mut p = Prelude::new();
    let f = function(p.nat, vec![clause(3, Vec::new())]);
    let lost = [Alive::<M>::new(ClauseId(3))];
    _ = every_clause_has_its_leaf(&mut p.m, Form::Clauses, &f, &lost);
}

// ---- 8.1

#[test]
fn an_opening_puts_the_components_where_the_variable_stood() {
    // (a : ℕ) (p : ℕ × ℕ) (v : Vec ℕ (p.0)) → ℕ
    let mut p = Prelude::new();
    let vec_at = |p: &mut Prelude, v: &[Val]| {
        let first = p.m.field(p.pair, 0);
        let n = ok(p.m.project(v[1], first));
        p.vec_ty(p.nat, n)
    };
    let ty = telescope(
        &mut p,
        vec![("a", &nat), ("p", &pair_of_nats), ("v", &vec_at)],
    );
    let f = function(
        ty,
        vec![clause(
            0,
            vec![var(0), tuple(vec![var(1), var(2)], 50), var(3)],
        )],
    );
    let (mut st, _) = root(&mut p, &f);
    let (a, pair, v) = (bound(&st, 0), bound(&st, 1), bound(&st, 2));
    let from = st.copy_from(pair.var, None, &[]);
    let stays = ok(judge::what_stays(&mut p.m, &st, pair.var, BY, &from))
        .unwrap_or_else(|_| panic!("what stays does not live before p"));
    let opening = made(unify::open(
        &mut p.m,
        &mut st,
        pair.var,
        stays,
        true,
        BY,
        Span(50),
    ));
    // Δ = a , c₀ , c₁ , v' : Vec ℕ c₀
    assert_eq!(delta(&p, &st), ["ℕ", "ℕ", "ℕ", "(Vec ℕ c0)"]);
    assert!(bound(&st, 0).var == a.var && bound(&st, 3).var != v.var);
    let parts = opening.parts();
    assert!(parts.x.var == pair.var && parts.components.len() == 2);
    assert!(parts.frame.xi.len() == 1 && parts.frame.xi[0].key() == v.var);
    assert!(parts.rebound.len() == 1 && parts.rebound[0].key() == bound(&st, 3).var);
    // p's slot is indirect and reads ⟨c̄⟩; its parts are the components' slots, each direct; v's slot
    // follows its new binder
    assert!(st.label.row(Slot(1)).own.is_none());
    assert_eq!(shown(&mut p, &st, Slot(1)), "⟨c0 , c1⟩");
    let Parts::Tuple(slots, _) = &st.label.row(Slot(1)).parts else {
        panic!("no parts")
    };
    assert!(st.label.row(slots[0]).own == Some(bound(&st, 1).var));
    assert!(st.label.row(slots[1]).own == Some(bound(&st, 2).var));
    assert!(st.label.row(Slot(2)).own == Some(bound(&st, 3).var));
    assert_eq!(
        st.label.in_order(),
        [Slot(0), Slot(1), slots[0], slots[1], Slot(2)]
    );
}

// ---- whole functions: the tree with the split, the equations and the lowering beneath it

/// The clause's body is the value of one of its pattern variables.
fn gives(p: &mut Prelude, clause: u32, name: u32) {
    let body = move |m: &mut Model, leaf: &Leaf<M>| {
        let named = leaf.names.iter().find(|n| n.name == PatVar(name));
        m.quote(named.expect("the clause binds the name").value)
    };
    p.m.bodies.push((ClauseId(clause), Rc::new(body)));
}

/// The clause's body is `zero`.
fn gives_zero(p: &mut Prelude, clause: u32) {
    let zero = p.zero;
    let body = move |m: &mut Model, _: &Leaf<M>| Ok(m.con_tm(zero, &[], Vec::new(), Vec::new()));
    p.m.bodies.push((ClauseId(clause), Rc::new(body)));
}

/// The compiled function as a value.
fn compiled(p: &mut Prelude, f: &Function<M>) -> Val {
    let term = made(compile(&mut p.m, f));
    ok(p.m.eval(&term))
}

/// `f ā ≡ expected : ℕ`: that a clause holds by `refl`.
fn holds(p: &mut Prelude, f: Val, args: &[Val], expected: Val) -> bool {
    let value = args.iter().fold(f, |f, arg| ok(p.m.apply(f, *arg)));
    ok(judge::converts(&mut p.m, value, expected, p.nat)).is_ok()
}

fn open_nat(p: &mut Prelude, name: &str) -> Val {
    p.m.outer(name, p.nat).1
}

#[test]
fn the_three_clauses_compile_in_any_order_to_terms_that_convert() {
    // f zero (suc m) = m ; f n zero = n ; f (suc n) (suc m) = n
    let mut p = Prelude::new();
    gives(&mut p, 0, 0);
    gives(&mut p, 1, 0);
    gives(&mut p, 2, 0);
    let mut values = Vec::new();
    for order in [[0, 1, 2], [2, 0, 1]] {
        let f = the_three_clauses(&mut p, order);
        values.push((compiled(&mut p, &f), f.ty));
    }
    let (f, ty) = values[0];
    let (k, l) = (open_nat(&mut p, "k"), open_nat(&mut p, "l"));
    let (zero, suc_k, suc_l) = (p.zero_value(), p.suc_value(k), p.suc_value(l));
    assert!(holds(&mut p, f, &[zero, suc_k], k));
    assert!(holds(&mut p, f, &[k, zero], k));
    assert!(holds(&mut p, f, &[suc_k, suc_l], k));
    assert!(!holds(&mut p, f, &[suc_k, suc_l], l));
    // where no clause is copied, the tree does not see the order of the clauses (4.5)
    assert!(ok(judge::converts(&mut p.m, f, values[1].0, ty)).is_ok());
}

/// `(n : ℕ) → Vec ℕ n → Fin n → ℕ`.
fn lookup_type(p: &mut Prelude) -> Val {
    let vec_n = |p: &mut Prelude, v: &[Val]| p.vec_ty(p.nat, v[0]);
    let fin_n = |p: &mut Prelude, v: &[Val]| p.m.data_value(p.fin, vec![], vec![v[0]]);
    telescope(p, vec![("n", &nat), ("v", &vec_n), ("i", &fin_n)])
}

#[test]
fn a_case_that_no_clause_reaches_and_that_is_not_refuted_is_missing_until_the_absurd_clause_is_written()
 {
    // section 4's worked example, without its call:
    // lookup n (cons m x xs) (fz k) = x ; lookup n (cons m x xs) (fs k i) = x
    let mut p = Prelude::new();
    let ty = lookup_type(&mut p);
    let (nil, cons, fz, fs) = (p.nil, p.cons, p.fz, p.fs);
    let a_cons = |at| con(cons, vec![var(0), var(1), var(2)], at);
    let mut clauses = vec![
        clause(0, vec![blank(), a_cons(50), con(fz, vec![var(3)], 51)]),
        clause(
            1,
            vec![blank(), a_cons(52), con(fs, vec![var(3), var(4)], 53)],
        ),
    ];
    gives(&mut p, 0, 1);
    gives(&mut p, 1, 1);
    let f = function(ty, clauses.clone());
    assert!(matches!(
        why(compile(&mut p.m, &f)),
        Why::MissingCase { absurd: false, .. }
    ));
    // lookup n nil i = elim i [ ]
    let mut absurd = clause(2, vec![blank(), con(nil, vec![], 54), var(0)]);
    absurd.body = Body::ElimOfNoCase(PatVar(0));
    clauses.push(absurd);
    let f = function(ty, clauses);
    let lookup = compiled(&mut p, &f);
    let (m, x) = (open_nat(&mut p, "m"), open_nat(&mut p, "x"));
    let tail = p.vec_ty(p.nat, m);
    let xs = p.m.outer("xs", tail).1;
    let (suc_m, v) = (p.suc_value(m), p.m.con_value(cons, vec![m, x, xs]));
    let first = p.m.con_value(fz, vec![m]);
    assert!(holds(&mut p, lookup, &[suc_m, v, first], x));
}

/// `data D3 : ℕ → Type 0 ; c3 c4 : (m : ℕ) → D3 m`, and `(n : ℕ) → D3 n → ℕ`.
fn d3(p: &mut Prelude) -> (ConId, ConId, Val) {
    let (i, _) = p.m.generic("i", p.nat);
    let d3 = p.m.declare_data("D3", 0, vec![], vec![i]);
    let a_con = |p: &mut Prelude, name| {
        let (m, m_value) = p.m.generic("m", p.nat);
        p.m.declare_con(d3, name, vec![(m, false)], vec![m_value])
    };
    let (c3, c4) = (a_con(p, "c3"), a_con(p, "c4"));
    let d3_n = move |p: &mut Prelude, v: &[Val]| p.m.data_value(d3, vec![], vec![v[0]]);
    (c3, c4, telescope(p, vec![("n", &nat), ("x", &d3_n)]))
}

#[test]
fn row_5_sends_a_pattern_to_a_column_at_which_another_clause_writes_its_own() {
    // a5 n (c3 zero) = zero ; a5 (suc k) (c3 _) = k ; a5 n (c4 m) = m
    let mut p = Prelude::new();
    let (c3, c4, ty) = d3(&mut p);
    let (zero, suc) = (p.zero, p.suc);
    let f = function(
        ty,
        vec![
            clause(0, vec![var(0), con(c3, vec![con(zero, vec![], 50)], 51)]),
            clause(
                1,
                vec![con(suc, vec![var(0)], 52), con(c3, vec![blank()], 53)],
            ),
            clause(2, vec![var(0), con(c4, vec![var(1)], 54)]),
        ],
    );
    gives_zero(&mut p, 0);
    gives(&mut p, 1, 0);
    gives(&mut p, 2, 1);
    let a5 = compiled(&mut p, &f);
    let k = open_nat(&mut p, "k");
    let (zero, suc_k) = (p.zero_value(), p.suc_value(k));
    let (at_zero, at_suc, other) = (
        p.m.con_value(c3, vec![zero]),
        p.m.con_value(c3, vec![suc_k]),
        p.m.con_value(c4, vec![k]),
    );
    assert!(holds(&mut p, a5, &[zero, at_zero], zero));
    assert!(holds(&mut p, a5, &[suc_k, at_suc], k));
    assert!(holds(&mut p, a5, &[k, other], k));
}

#[test]
fn two_patterns_on_one_slot_are_admitted_if_they_agree_and_unreachable_if_they_do_not() {
    let mut p = Prelude::new();
    let (c3, c4, ty) = d3(&mut p);
    let (zero, suc) = (p.zero, p.suc);
    // a6 zero (c3 zero) = zero ; a6 (suc k) (c3 (suc j)) = j ; a6 n (c4 m) = m
    let good = vec![
        clause(
            0,
            vec![
                con(zero, vec![], 50),
                con(c3, vec![con(zero, vec![], 51)], 52),
            ],
        ),
        clause(
            1,
            vec![
                con(suc, vec![var(0)], 53),
                con(c3, vec![con(suc, vec![var(1)], 54)], 55),
            ],
        ),
        clause(2, vec![var(0), con(c4, vec![var(1)], 56)]),
    ];
    gives_zero(&mut p, 0);
    gives(&mut p, 1, 1);
    gives(&mut p, 2, 1);
    let a6 = compiled(&mut p, &function(ty, good.clone()));
    let k = open_nat(&mut p, "k");
    let suc_k = p.suc_value(k);
    let at_suc = p.m.con_value(c3, vec![suc_k]);
    assert!(holds(&mut p, a6, &[suc_k, at_suc], k));
    // beside them, a7 zero (c3 (suc j)) = j
    let mut bad = good;
    bad.push(clause(
        3,
        vec![
            con(zero, vec![], 57),
            con(c3, vec![con(suc, vec![var(0)], 58)], 59),
        ],
    ));
    assert!(matches!(
        why(compile(&mut p.m, &function(ty, bad))),
        Why::Unreachable { clause, .. } if clause.id == ClauseId(3)
    ));
}

#[test]
fn a_clause_at_a_refuted_case_is_unreachable() {
    // a1 nil i = elim i [ ] ; a1 (cons m a t) i = elim i [ ]   at  Vec ℕ zero → Fin zero → ℕ
    let mut p = Prelude::new();
    let vec_zero = |p: &mut Prelude, _: &[Val]| {
        let zero = p.zero_value();
        p.vec_ty(p.nat, zero)
    };
    let fin_zero = |p: &mut Prelude, _: &[Val]| {
        let zero = p.zero_value();
        p.m.data_value(p.fin, vec![], vec![zero])
    };
    let ty = telescope(&mut p, vec![("v", &vec_zero), ("i", &fin_zero)]);
    let (nil, cons) = (p.nil, p.cons);
    let mut clauses = vec![
        clause(0, vec![con(nil, vec![], 50), var(0)]),
        clause(1, vec![con(cons, vec![var(1), var(2), var(3)], 51), var(0)]),
    ];
    for clause in &mut clauses {
        clause.body = Body::ElimOfNoCase(PatVar(0));
    }
    let Why::Unreachable {
        clause: named,
        refuted_by,
        ..
    } = why(compile(&mut p.m, &function(ty, clauses.clone())))
    else {
        panic!("another refusal")
    };
    assert!(named.id == ClauseId(1) && refuted_by.is_some());
    // the first clause alone is admitted: an absurd split of i, both of whose cases are refuted
    clauses.pop();
    made(compile(&mut p.m, &function(ty, clauses)));
}

/// `T : ℕ → Type 0 ; T zero = ℕ ; T (suc n) = ℕ × ℕ`, at n: a type that has no head form until n
/// has a constructor.
fn t_of(p: &mut Prelude, n: Val) -> Val {
    let (x, k, h) = (
        Bound::<M>::fresh(&mut p.m, p.nat, Hint::Nothing),
        Bound::<M>::fresh(&mut p.m, p.nat, Hint::Nothing),
        Bound::<M>::fresh(&mut p.m, p.type0, Hint::Nothing),
    );
    let universe = ok(p.m.quote(p.type0));
    let motive = p.m.lam(x.var, universe);
    let head = ElimHead {
        sort: p.nat_sort,
        levels: Vec::new(),
        motive_level: 1,
        ps: Vec::new(),
        motive,
        siblings: Vec::new(),
    };
    let pair = p.pair_ty(p.nat, p.nat);
    let (at_zero, pair) = (ok(p.m.quote(p.nat)), ok(p.m.quote(pair)));
    let at_suc = p.m.lam(h.var, pair);
    let at_suc = p.m.lam(k.var, at_suc);
    let scrutinee = ok(p.m.quote(n));
    let term =
        p.m.elim(&head, vec![at_zero, at_suc], Vec::new(), scrutinee);
    ok(p.m.eval(&term))
}

#[test]
fn a_tuple_at_a_type_that_a_later_column_would_show_is_refused_and_admitted_with_that_column_first()
{
    // f1 n x nil = x ; f1 n (a , b) (cons k y t) = a   at  (n : ℕ) → T n → Vec ℕ n → ℕ: column 2 qualifies by the text (a
    // tuple, and no constructor), and `T n` has no head form.
    let mut p = Prelude::new();
    let t_n = |p: &mut Prelude, v: &[Val]| t_of(p, v[0]);
    let vec_n = |p: &mut Prelude, v: &[Val]| p.vec_ty(p.nat, v[0]);
    let (nil, cons) = (p.nil, p.cons);
    let ty = telescope(&mut p, vec![("n", &nat), ("x", &t_n), ("v", &vec_n)]);
    let at_cons = || con(cons, vec![var(2), var(3), var(4)], 52);
    let f = function(
        ty,
        vec![
            clause(0, vec![blank(), var(0), con(nil, vec![], 50)]),
            clause(1, vec![blank(), tuple(vec![var(0), var(1)], 51), at_cons()]),
        ],
    );
    let (st, alive) = root(&mut p, &f);
    assert!(matches!(
        why(column::next(&mut p.m, &f, &st, &alive)),
        Why::ExpectedRecord {
            pattern: Span(51),
            head: HeadKind::Stuck,
            ..
        }
    ));
    // The remedy: the column that shows n stands first. f1 n nil x = x ; f1 n (cons k y t) (a , b) = a
    let ty = telescope(&mut p, vec![("n", &nat), ("v", &vec_n), ("x", &t_n)]);
    let f = function(
        ty,
        vec![
            clause(0, vec![blank(), con(nil, vec![], 50), var(0)]),
            clause(1, vec![blank(), at_cons(), tuple(vec![var(0), var(1)], 51)]),
        ],
    );
    gives(&mut p, 0, 0);
    gives(&mut p, 1, 0);
    let f1 = compiled(&mut p, &f);
    let (a, b, k, y) = (
        open_nat(&mut p, "a"),
        open_nat(&mut p, "b"),
        open_nat(&mut p, "k"),
        open_nat(&mut p, "y"),
    );
    let tail = p.vec_ty(p.nat, k);
    let t = p.m.outer("t", tail).1;
    let (zero, suc_k) = (p.zero_value(), p.suc_value(k));
    let (empty, full) = (
        p.m.con_value(nil, vec![]),
        p.m.con_value(cons, vec![k, y, t]),
    );
    let pair = p.m.tuple_value(vec![a, b]);
    assert!(holds(&mut p, f1, &[zero, empty, a], a));
    assert!(holds(&mut p, f1, &[suc_k, full, pair], a));
}

#[test]
fn a_written_tuple_pattern_at_a_declared_record_is_refused_at_a_direct_slot() {
    // p (a , b) = a  at  Both ℕ ℕ → ℕ. 8.1: a written tuple pattern is a × type's; a declared record's fields go by their labels.
    let mut p = Prelude::new();
    let both = |p: &mut Prelude, _: &[Val]| p.both_ty(p.nat, p.nat);
    let ty = telescope(&mut p, vec![("p", &both)]);
    let f = function(ty, vec![clause(0, vec![tuple(vec![var(0), var(1)], 50)])]);
    assert!(matches!(
        why(compile(&mut p.m, &f)),
        Why::ExpectedRecord {
            x: Some(_),
            pattern: Span(50),
            head: HeadKind::DeclaredRecord,
            ..
        }
    ));
    // (of whatever arity: the refusal is about the record, and not about how many parts are written)
    let ty = telescope(&mut p, vec![("p", &both)]);
    let three = tuple(vec![var(0), var(1), var(2)], 51);
    let f = function(ty, vec![clause(0, vec![three])]);
    assert!(matches!(
        why(compile(&mut p.m, &f)),
        Why::ExpectedRecord {
            pattern: Span(51),
            head: HeadKind::DeclaredRecord,
            ..
        }
    ));
    // the same text at ℕ × ℕ is read
    let ty = telescope(&mut p, vec![("p", &pair_of_nats)]);
    gives(&mut p, 0, 0);
    let f = function(ty, vec![clause(0, vec![tuple(vec![var(0), var(1)], 50)])]);
    compiled(&mut p, &f);
}

#[test]
fn a_written_tuple_pattern_at_a_declared_record_is_refused_at_an_indirect_slot() {
    // (z p : Both ℕ ℕ) → ℕ, f _ (a , b), and then p ≔ z: 4.7's rows 1 and 2 ask the head form of the slot's type
    let mut p = Prelude::new();
    let both = |p: &mut Prelude, _: &[Val]| p.both_ty(p.nat, p.nat);
    let ty = telescope(&mut p, vec![("z", &both), ("p", &both)]);
    let pat = tuple(vec![var(0), var(1)], 50);
    let f = function(ty, vec![clause(0, vec![blank(), pat])]);
    let (mut st, mut alive) = root(&mut p, &f);
    let (z, pair) = (bound(&st, 0), bound(&st, 1));
    solve(&mut p, &mut st, pair.var, z.value);
    assert!(matches!(
        why(indirect(&mut p.m, &f, &mut st, &mut alive)),
        Why::ExpectedRecord {
            x: None,
            pattern: Span(50),
            head: HeadKind::DeclaredRecord,
            ..
        }
    ));
}

#[test]
fn nested_tuples_are_opened_one_node_each() {
    // p4 ((a , b) , c) = b
    let mut p = Prelude::new();
    let nested = |p: &mut Prelude, _: &[Val]| {
        let inner = p.pair_ty(p.nat, p.nat);
        p.pair_ty(inner, p.nat)
    };
    let ty = telescope(&mut p, vec![("p", &nested)]);
    let pat = tuple(vec![tuple(vec![var(0), var(1)], 50), var(2)], 51);
    gives(&mut p, 0, 1);
    let p4 = compiled(&mut p, &function(ty, vec![clause(0, vec![pat])]));
    let (a, b, c) = (
        open_nat(&mut p, "a"),
        open_nat(&mut p, "b"),
        open_nat(&mut p, "c"),
    );
    let inner = p.m.tuple_value(vec![a, b]);
    let outer = p.m.tuple_value(vec![inner, c]);
    assert!(holds(&mut p, p4, &[outer], b));
    // 8.4: the opening is a β-redex, so the clause holds at an open variable too
    let whole_ty = nested(&mut p, &[]);
    let q = p.m.outer("q", whole_ty).1;
    let (first, second) = (p.m.field(p.pair, 0), p.m.field(p.pair, 1));
    let q0 = ok(p.m.project(q, first));
    let q01 = ok(p.m.project(q0, second));
    assert!(holds(&mut p, p4, &[q], q01));
}

#[test]
fn no_case_is_closed_by_a_search_for_an_empty_type() {
    // f5 (zero , b) (c m) = m  at (p : ℕ × ℕ) → D p → ℕ, c : (m : ℕ) → D (zero , m). The tuple is
    // opened, its first component split, and the case `suc` has no clause. `D (suc _ , b)` is empty, and
    // nothing looks (4.10): the author writes the absurd clause.
    let mut p = Prelude::new();
    let pair = p.pair_ty(p.nat, p.nat);
    let (i, _) = p.m.generic("i", pair);
    let d = p.m.declare_data("D", 0, vec![], vec![i]);
    let (m, m_value) = p.m.generic("m", p.nat);
    let zero_value = p.zero_value();
    let target = p.m.tuple_value(vec![zero_value, m_value]);
    let c = p.m.declare_con(d, "c", vec![(m, false)], vec![target]);
    let d_p = move |p: &mut Prelude, v: &[Val]| p.m.data_value(d, vec![], vec![v[0]]);
    let ty = telescope(&mut p, vec![("p", &pair_of_nats), ("x", &d_p)]);
    let (zero, suc) = (p.zero, p.suc);
    let written = clause(
        0,
        vec![
            tuple(vec![con(zero, vec![], 50), var(0)], 51),
            con(c, vec![var(1)], 52),
        ],
    );
    gives(&mut p, 0, 1);
    assert!(matches!(
        why(compile(&mut p.m, &function(ty, vec![written.clone()]))),
        Why::MissingCase { absurd: false, .. }
    ));
    let mut absurd = clause(
        1,
        vec![tuple(vec![con(suc, vec![var(0)], 53), var(1)], 54), var(2)],
    );
    absurd.body = Body::ElimOfNoCase(PatVar(2));
    let f5 = compiled(&mut p, &function(ty, vec![written, absurd]));
    let b = open_nat(&mut p, "b");
    let (at, x) = (
        p.m.tuple_value(vec![zero_value, b]),
        p.m.con_value(c, vec![b]),
    );
    assert!(holds(&mut p, f5, &[at, x], b));
}

// ---- 9.7, 15.4; 20.7a, 1

#[test]
fn what_the_rider_brought_in_is_live_at_a_leaf_and_left_out_of_what_a_goal_lists() {
    // f zero = e₀ ; f (suc n) = e₁  at ℕ → (x : P) → ℕ, P the pretype. The rider brings x in (3.8), each body is read
    // against (x : P) → ℕ (15.4), and binds an x of its own.
    let mut p = Prelude::new();
    let pretype = |p: &mut Prelude, _: &[Val]| p.m.pretype();
    let ty = telescope(&mut p, vec![("n", &nat), ("x", &pretype)]);
    let (zero, suc) = (p.zero, p.suc);
    let clauses = vec![
        clause(0, vec![con(zero, vec![], 50)]),
        clause(1, vec![con(suc, vec![var(0)], 51)]),
    ];
    let leaves = Rc::new(std::cell::RefCell::new(Vec::new()));
    for id in 0..2 {
        let leaves = leaves.clone();
        let body = move |m: &mut Model, leaf: &Leaf<M>| {
            let against = m.show(leaf.against);
            (leaves.borrow_mut()).push((against, leaf.live.clone(), leaf.left_out.clone()));
            Ok(Rc::new(crate::model::Term::Body(leaf.clause)))
        };
        p.m.bodies.push((ClauseId(id), Rc::new(body)));
    }
    made(compile(&mut p.m, &function(ty, clauses)));
    let leaves = leaves.borrow();
    assert_eq!(leaves.len(), 2);
    for (against, live, left_out) in leaves.iter() {
        assert!(against.contains('→'), "{against}");
        let [x] = left_out[..] else {
            panic!("one binder is left out, the rider's: {left_out:?}")
        };
        assert!(live.contains(&x));
    }
    // (n is live at the second leaf, and is listed)
    assert_eq!((leaves[0].1.len(), leaves[1].1.len()), (1, 2));
}
