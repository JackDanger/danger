// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Section 12 on the model: the three forms, a named hypothesis in each, and what is refused.

use std::rc::Rc;

use super::{LocalForm, local};
use crate::judge;
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, Model, Span, Term, Val};
use crate::rec::serve;
use crate::sem::{Ask, Leaf, Sem, Typed};
use crate::text::{
    Body, Call, CallArg, CallId, Clause, ClauseId, Function, FunctionId, Pat, PatVar, Plicity,
};
use crate::why::{Ended, Why};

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

/// `(r → h)`
fn with(field: Pat<M>, h: Option<u32>) -> Pat<M> {
    Pat::WithHypothesis {
        field: Rc::new(field),
        hypothesis: h.map(PatVar),
        at: Span(50),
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

fn cases(p: &Prelude, clauses: Vec<Clause<M>>) -> Function<M> {
    Function {
        id: FunctionId(0),
        at: Span(0),
        // No form of a local `elim` reads the function's own type; the goal comes with the form
        // (12.1 to 12.3).
        ty: p.nat,
        binders: vec![Plicity::Explicit],
        explicit: 1,
        clauses,
    }
}

fn typed(value: Val, ty: Val) -> Typed<Val> {
    Typed { value, ty }
}

fn name(leaf: &Leaf<M>, n: u32) -> Typed<Val> {
    let row = leaf
        .names
        .iter()
        .find(|row| row.name == PatVar(n))
        .expect("the case binds the name");
    typed(row.value, row.ty.expect("no dimension"))
}

fn ok<R>(answer: Ask<R>) -> R {
    answer.unwrap_or_else(|_| panic!("a judgment stopped"))
}

fn made(p: &mut Prelude, form: LocalForm<Val>, f: &Function<M>) -> Result<Rc<Term>, Why<M>> {
    match local(&mut p.m, form, f) {
        Ok(tm) => {
            assert!(
                p.m.unbound(&tm).is_empty(),
                "an emitted term names a binder that nothing above it binds"
            );
            Ok(tm)
        }
        Err(Ended::Refused(failed)) => Err(failed.into_parts().0),
        Err(Ended::Stopped(_)) => panic!("a judgment stopped"),
    }
}

fn body(p: &mut Prelude, id: u32, f: impl Fn(&mut Model, &Leaf<M>) -> Ask<Rc<Term>> + 'static) {
    p.m.bodies.push((ClauseId(id), Rc::new(f)));
}

fn converts(p: &mut Prelude, a: Val, b: Val, ty: Val) -> bool {
    ok(judge::converts(&mut p.m, a, b, ty)).is_ok()
}

/// Γ⁺ = a : ℕ , s : ℕ → ℕ → ℕ, and the two cases `zero ↦ a | suc (m → h) ↦ s m h`, h being read by
/// `hypothesis`.
fn fold(
    p: &mut Prelude,
    calls: Vec<Call<M>>,
    hypothesis: impl Fn(&mut Model, &Leaf<M>) -> Ask<Rc<Term>> + 'static,
) -> (Function<M>, Val, Val) {
    let nat = p.nat;
    let (_, a) = p.m.outer("a", nat);
    let to_nat = p.m.arrow(nat, nat);
    let binary = p.m.arrow(nat, to_nat);
    let (_, step) = p.m.outer("s", binary);
    body(p, 0, move |m, _| m.quote(a));
    body(p, 1, move |m, leaf| {
        let (f, x) = (m.quote(step)?, m.quote(name(leaf, 0).value)?);
        let h = hypothesis(m, leaf)?;
        Ok(Sem::app(m, f, vec![x, h]))
    });
    let f = cases(
        p,
        vec![
            case(0, c(p.zero, vec![]), vec![]),
            case(1, c(p.suc, vec![with(v(0), Some(1))]), calls),
        ],
    );
    (f, a, step)
}

/// `fold zero ≡ a` and `fold (suc k) ≡ s k (fold k)`.
fn computes_as_the_fold(
    p: &mut Prelude,
    fold: impl Fn(&mut Prelude, Val) -> Val,
    a: Val,
    step: Val,
) {
    let nat = p.nat;
    let (_, k) = p.m.outer("k", nat);
    let (zero, suc_k) = (p.zero_value(), p.suc_value(k));
    let at_zero = fold(p, zero);
    assert!(converts(p, at_zero, a, nat));
    let (at_suc, at_k) = (fold(p, suc_k), fold(p, k));
    let step_k = ok(p.m.apply(step, k));
    let right = ok(p.m.apply(step_k, at_k));
    assert!(converts(p, at_suc, right, nat));
}

// ---- 12.1

fn constant_motive(p: &mut Prelude) -> Typed<Val> {
    let (x, _) = p.m.generic("_", p.nat);
    let motive = p.m.lam_value(x, p.nat);
    let ty = p.m.arrow(p.nat, p.type0);
    typed(motive, ty)
}

#[test]
fn a_written_motive_gives_the_kernels_methods_and_its_hypothesis() {
    let mut p = Prelude::new();
    let (f, a, step) = fold(&mut p, vec![], |m, leaf| m.quote(name(leaf, 1).value));
    let (e, e_value) = p.m.outer("e", p.nat);
    let motive = constant_motive(&mut p);
    let form = LocalForm::Motive {
        scrutinee: typed(e_value, p.nat),
        motive,
        others: Vec::new(),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.1 should admit both cases under the written motive")
    };
    assert_eq!(
        p.m.show_term(&tm),
        "(elim_ℕ (λ _. ℕ) a (λ n. (λ n'. (s n n'))) e)"
    );
    let value = ok(p.m.eval(&tm));
    let at = move |p: &mut Prelude, x: Val| ok(p.m.instance(value, &[(e, x)]));
    computes_as_the_fold(&mut p, at, a, step);
}

/// 9.7, 12.4; 20.6: a leaf says of each name whether it is a pattern's variable or a hypothesis that the case names, under a written motive, where the name is the kernel's
/// hypothesis, and with none, where it is a call.
#[test]
fn a_leaf_tells_a_hypothesiss_name_from_a_patterns_variable() {
    for motive in [true, false] {
        let mut p = Prelude::new();
        let told = Rc::new(std::cell::RefCell::new(Vec::new()));
        let seen = told.clone();
        let calls = if motive {
            vec![]
        } else {
            vec![the_name_as_a_call()]
        };
        let (f, ..) = fold(&mut p, calls, move |m, leaf| {
            seen.borrow_mut()
                .extend(leaf.names.iter().map(|n| (n.name.0, n.hypothesis)));
            m.quote(name(leaf, 1).value)
        });
        let form = match motive {
            true => {
                let (_, e) = p.m.outer("e", p.nat);
                LocalForm::Motive {
                    scrutinee: typed(e, p.nat),
                    motive: constant_motive(&mut p),
                    others: Vec::new(),
                }
            }
            false => LocalForm::Lambda {
                expected: Some(p.m.arrow(p.nat, p.nat)),
            },
        };
        assert!(made(&mut p, form, &f).is_ok());
        assert_eq!(
            *told.borrow(),
            vec![(0, false), (1, true)],
            "motive: {motive}"
        );
    }
}

#[test]
fn under_a_written_motive_no_case_can_be_left_out() {
    let mut p = Prelude::new();
    let f = cases(&p, vec![case(0, c(p.zero, vec![]), vec![])]);
    let (_, e) = p.m.outer("e", p.nat);
    let motive = constant_motive(&mut p);
    let form = LocalForm::Motive {
        scrutinee: typed(e, p.nat),
        motive,
        others: Vec::new(),
    };
    let Err(Why::CaseLeftOut { left_out, .. }) = made(&mut p, form, &f) else {
        panic!("12.1 should refuse the form for the case of suc left out")
    };
    assert_eq!(left_out, vec![p.suc]);
}

#[test]
fn a_nested_pattern_under_a_written_motive_is_a_split_of_the_cases_own_field() {
    // elim e as (λ _. ℕ) [ zero ↦ a | suc zero ↦ a | suc (suc k) ↦ k ]
    let mut p = Prelude::new();
    let nat = p.nat;
    let (_, a) = p.m.outer("a", nat);
    for id in [0, 1] {
        body(&mut p, id, move |m, _| m.quote(a));
    }
    body(&mut p, 2, |m, leaf| m.quote(name(leaf, 0).value));
    let f = cases(
        &p,
        vec![
            case(0, c(p.zero, vec![]), vec![]),
            case(1, c(p.suc, vec![c(p.zero, vec![])]), vec![]),
            case(2, c(p.suc, vec![c(p.suc, vec![v(0)])]), vec![]),
        ],
    );
    let (e, e_value) = p.m.outer("e", nat);
    let motive = constant_motive(&mut p);
    let form = LocalForm::Motive {
        scrutinee: typed(e_value, nat),
        motive,
        others: Vec::new(),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.1 and 12.5 should admit a nested pattern under a written motive")
    };
    let value = ok(p.m.eval(&tm));
    let (_, k) = p.m.outer("k", nat);
    let suc_k = p.suc_value(k);
    let two = p.suc_value(suc_k);
    let at_two = ok(p.m.instance(value, &[(e, two)]));
    assert!(converts(&mut p, at_two, k, nat));
}

#[test]
fn under_a_written_motive_a_name_may_stand_on_a_field_whose_pattern_is_a_constructors() {
    // elim e as (λ _. ℕ) [ zero ↦ a | suc (zero → h) ↦ h | suc ((suc k) → h) ↦ h ]: h is the kernel's hypothesis (12.4),
    // whatever the field's own pattern is.
    let mut p = Prelude::new();
    let nat = p.nat;
    let (_, a) = p.m.outer("a", nat);
    body(&mut p, 0, move |m, _| m.quote(a));
    body(&mut p, 1, |m, leaf| m.quote(name(leaf, 0).value));
    body(&mut p, 2, |m, leaf| m.quote(name(leaf, 1).value));
    let (at_zero, at_suc) = (c(p.zero, vec![]), c(p.suc, vec![v(0)]));
    let f = cases(
        &p,
        vec![
            case(0, c(p.zero, vec![]), vec![]),
            case(1, c(p.suc, vec![with(at_zero, Some(0))]), vec![]),
            case(2, c(p.suc, vec![with(at_suc, Some(1))]), vec![]),
        ],
    );
    let (e, e_value) = p.m.outer("e", nat);
    let motive = constant_motive(&mut p);
    let form = LocalForm::Motive {
        scrutinee: typed(e_value, nat),
        motive,
        others: Vec::new(),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.4 should admit the name under a written motive")
    };
    // at suc (suc zero) the form is its own value at suc zero, which is its value at zero: a
    let value = ok(p.m.eval(&tm));
    let zero = p.zero_value();
    let one = p.suc_value(zero);
    let two = p.suc_value(one);
    let at_two = ok(p.m.instance(value, &[(e, two)]));
    assert!(converts(&mut p, at_two, a, nat));
}

#[test]
fn a_case_under_a_written_motive_is_held_to_its_constructors_declaration() {
    // suc ; suc m k ; suc {‹unknown› = k} m
    let mut p = Prelude::new();
    let (_, e) = p.m.outer("e", p.nat);
    for fields in [vec![], vec![v(0), v(1)]] {
        let found = fields.len() as u32;
        let f = cases(
            &p,
            vec![
                case(0, c(p.zero, vec![]), vec![]),
                case(1, c(p.suc, fields), vec![]),
            ],
        );
        let motive = constant_motive(&mut p);
        let form = LocalForm::Motive {
            scrutinee: typed(e, p.nat),
            motive,
            others: Vec::new(),
        };
        assert!(matches!(
            made(&mut p, form, &f),
            Err(Why::ConstructorArity { found: n, fields: 1, .. }) if n == found
        ));
    }
    let no_such_field = Pat::Con {
        cons: vec![p.suc],
        explicit: vec![v(0)].into(),
        named: vec![crate::text::Named {
            positions: vec![None],
            name_at: Span(7),
            after: 0,
            passed_over: false,
            pat: v(1),
        }]
        .into(),
        at: Span(0),
    };
    let f = cases(
        &p,
        vec![
            case(0, c(p.zero, vec![]), vec![]),
            case(1, no_such_field, vec![]),
        ],
    );
    let motive = constant_motive(&mut p);
    let form = LocalForm::Motive {
        scrutinee: typed(e, p.nat),
        motive,
        others: Vec::new(),
    };
    assert!(matches!(
        made(&mut p, form, &f),
        Err(Why::NoSuchField { name: Span(7), .. })
    ));
}

/// Tree = node ℕ Forest ; Forest = fnil | fcons Tree Forest, one `mutual` signature.
fn tree_and_forest(p: &mut Prelude) -> ([Val; 2], [ConId; 3]) {
    let tree = p.m.declare_data("Tree", 0, vec![], vec![]);
    let forest = p.m.declare_data("Forest", 0, vec![], vec![]);
    p.m.declare_together(&[tree, forest]);
    let (tree_ty, forest_ty) = (
        p.m.data_value(tree, vec![], vec![]),
        p.m.data_value(forest, vec![], vec![]),
    );
    let (n, _) = p.m.generic("n", p.nat);
    let (f, _) = p.m.generic("f", forest_ty);
    let node =
        p.m.declare_con(tree, "node", vec![(n, false), (f, false)], vec![]);
    let fnil = p.m.declare_con(forest, "fnil", vec![], vec![]);
    let (t, _) = p.m.generic("t", tree_ty);
    let (f, _) = p.m.generic("f", forest_ty);
    let fcons =
        p.m.declare_con(forest, "fcons", vec![(t, false), (f, false)], vec![]);
    ([tree_ty, forest_ty], [node, fnil, fcons])
}

fn into_nat(p: &mut Prelude, from: Val) -> Typed<Val> {
    let (x, _) = p.m.generic("_", from);
    let motive = p.m.lam_value(x, p.nat);
    let ty = p.m.arrow(from, p.type0);
    typed(motive, ty)
}

#[test]
fn at_a_mutual_family_a_motive_for_each_type_has_a_case_for_each_constructor_of_each() {
    // elim e as (λ _. ℕ) (λ _. ℕ) [ node n (f → hf) ↦ suc hf | fnil ↦ zero | fcons (t → ht) (f → hf) ↦ s ht hf ]
    let mut p = Prelude::new();
    let ([tree_ty, forest_ty], [node, fnil, fcons]) = tree_and_forest(&mut p);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let to_nat = p.m.arrow(nat, nat);
    let binary = p.m.arrow(nat, to_nat);
    let (_, step) = p.m.outer("s", binary);
    body(&mut p, 0, move |m, leaf| {
        let hf = m.quote(name(leaf, 2).value)?;
        Ok(m.con_tm(suc, &[], vec![], vec![hf]))
    });
    body(&mut p, 1, move |m, _| {
        Ok(m.con_tm(zero, &[], vec![], vec![]))
    });
    body(&mut p, 2, move |m, leaf| {
        let (f, ht, hf) = (
            m.quote(step)?,
            m.quote(name(leaf, 1).value)?,
            m.quote(name(leaf, 3).value)?,
        );
        Ok(Sem::app(m, f, vec![ht, hf]))
    });
    let all = vec![
        case(0, c(node, vec![v(0), with(v(1), Some(2))]), vec![]),
        case(1, c(fnil, vec![]), vec![]),
        case(
            2,
            c(fcons, vec![with(v(0), Some(1)), with(v(2), Some(3))]),
            vec![],
        ),
    ];
    let (e, e_value) = p.m.outer("e", tree_ty);
    let form = |p: &mut Prelude| LocalForm::Motive {
        scrutinee: typed(e_value, tree_ty),
        motive: into_nat(p, tree_ty),
        others: vec![into_nat(p, forest_ty)],
    };
    let f = cases(&p, all.clone());
    let at_both = form(&mut p);
    let Ok(tm) = made(&mut p, at_both, &f) else {
        panic!("12.1 should admit a case for each constructor of both types")
    };
    // total (node n (fcons t fnil)) ≡ suc (s (total t) zero)
    let value = ok(p.m.eval(&tm));
    let (_, n) = p.m.outer("n", nat);
    let (_, t) = p.m.outer("t", tree_ty);
    let nil = p.m.con_value(fnil, vec![]);
    let one = p.m.con_value(fcons, vec![t, nil]);
    let whole = p.m.con_value(node, vec![n, one]);
    let (left, at_t) = (
        ok(p.m.instance(value, &[(e, whole)])),
        ok(p.m.instance(value, &[(e, t)])),
    );
    let step_t = ok(p.m.apply(step, at_t));
    let z = p.zero_value();
    let inner = ok(p.m.apply(step_t, z));
    let right = p.suc_value(inner);
    assert!(converts(&mut p, left, right, nat));

    // a case of the other type left out
    let f = cases(&p, all[..2].to_vec());
    let at_both = form(&mut p);
    let Err(Why::CaseLeftOut { left_out, .. }) = made(&mut p, at_both, &f) else {
        panic!("12.1 should refuse the form for the case of fcons left out")
    };
    assert_eq!(left_out, vec![fcons]);
}

#[test]
fn at_a_mutual_family_one_motive_has_the_cases_of_the_scrutinees_type_alone() {
    // elim e as (λ _. ℕ) [ node n f ↦ n ] ; a case of Forest's is a foreign one
    let mut p = Prelude::new();
    let ([tree_ty, _], [node, fnil, _]) = tree_and_forest(&mut p);
    let nat = p.nat;
    body(&mut p, 0, |m, leaf| m.quote(name(leaf, 0).value));
    let (e, e_value) = p.m.outer("e", tree_ty);
    let form = |p: &mut Prelude| LocalForm::Motive {
        scrutinee: typed(e_value, tree_ty),
        motive: into_nat(p, tree_ty),
        others: Vec::new(),
    };
    let f = cases(&p, vec![case(0, c(node, vec![v(0), v(1)]), vec![])]);
    let one = form(&mut p);
    let Ok(tm) = made(&mut p, one, &f) else {
        panic!("12.1 should admit the cases of Tree alone under one motive")
    };
    let value = ok(p.m.eval(&tm));
    let (_, n) = p.m.outer("n", nat);
    let nil = p.m.con_value(fnil, vec![]);
    let whole = p.m.con_value(node, vec![n, nil]);
    let left = ok(p.m.instance(value, &[(e, whole)]));
    assert!(converts(&mut p, left, n, nat));

    let f = cases(
        &p,
        vec![
            case(0, c(node, vec![v(0), v(1)]), vec![]),
            case(1, c(fnil, vec![]), vec![]),
        ],
    );
    let one = form(&mut p);
    assert!(matches!(
        made(&mut p, one, &f),
        Err(Why::WrongConstructor { .. })
    ));

    // node n (f → h): a name on a field of the other sort, at which nothing is computed (12.4)
    let f = cases(
        &p,
        vec![case(0, c(node, vec![v(0), with(v(1), Some(2))]), vec![])],
    );
    let one = form(&mut p);
    assert!(matches!(
        made(&mut p, one, &f),
        Err(Why::HypothesisWhereNoMotiveIsWritten {
            named: PatVar(2),
            ..
        })
    ));
}

#[test]
fn under_a_written_motive_too_implicit_fields_are_named_in_the_types_order() {
    // e : {n : ℕ} → ℕ → {m : ℕ} → E
    let mut p = Prelude::new();
    let sort = p.m.declare_data("E", 0, vec![], vec![]);
    let ty = p.m.data_value(sort, vec![], vec![]);
    let fields = ["n", "k", "m"].map(|x| p.m.generic(x, p.nat).0);
    let e = p.m.declare_con(
        sort,
        "e",
        vec![(fields[0], true), (fields[1], false), (fields[2], true)],
        vec![],
    );
    let zero = p.zero;
    body(&mut p, 0, move |m, _| {
        Ok(m.con_tm(zero, &[], vec![], vec![]))
    });
    let (_, x) = p.m.outer("x", ty);
    let named = |position, after, var| crate::text::Named {
        positions: vec![Some(position)],
        name_at: Span(7),
        after,
        passed_over: false,
        pat: v(var),
    };
    for (names, wanted) in [
        // e {n = a} k {m = b} ; e k {m = b}
        (vec![named(0, 0, 1), named(2, 1, 2)], None),
        (vec![named(2, 1, 1)], None),
        // e k {n = a} ; e k {m = b} {n = a}: too late
        (vec![named(0, 1, 1)], Some(true)),
        (vec![named(2, 1, 1), named(0, 1, 2)], Some(true)),
        // e {m = b} k: m's field comes after the next explicit one
        (vec![named(2, 0, 1)], Some(false)),
    ] {
        let pattern = Pat::Con {
            cons: vec![e],
            explicit: vec![v(0)].into(),
            named: names.into(),
            at: Span(0),
        };
        let f = cases(&p, vec![case(0, pattern, vec![])]);
        let form = LocalForm::Motive {
            scrutinee: typed(x, ty),
            motive: into_nat(&mut p, ty),
            others: Vec::new(),
        };
        match (made(&mut p, form, &f), wanted) {
            (Ok(_), None) => {}
            (Err(Why::NamedOutOfOrder { too_late, name, .. }), Some(late)) => {
                assert_eq!((too_late, name), (late, Span(7)));
            }
            (said, _) => panic!(
                "4.6: {:?}, wanted {wanted:?}",
                said.map(|_| ()).map_err(|why| why.name())
            ),
        }
    }
}

// ---- 12.2, 12.3

/// The name h as the translation lists it: `self r`, a call that descends at x's place.
fn the_name_as_a_call() -> Call<M> {
    Call {
        id: CallId(0),
        at: Span(50),
        of: FunctionId(0),
        args: vec![CallArg::Variable(PatVar(0), 0)],
    }
}

fn served(m: &mut Model, leaf: &Leaf<M>) -> Ask<Rc<Term>> {
    let args = [name(leaf, 0)];
    match m
        .aside(|m| serve(m, &leaf.nodes, &the_name_as_a_call(), &args, &[]))
        .0?
    {
        Ok(tm) => Ok(tm),
        Err(_) => panic!("the name is refused"),
    }
}

#[test]
fn the_lambda_form_is_ind_where_a_case_names_a_hypothesis() {
    let mut p = Prelude::new();
    let (f, a, step) = fold(&mut p, vec![the_name_as_a_call()], served);
    let goal = p.m.arrow(p.nat, p.nat);
    let form = LocalForm::Lambda {
        expected: Some(goal),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.2 should admit the lambda form at ℕ → ℕ")
    };
    let value = ok(p.m.eval(&tm));
    let at = move |p: &mut Prelude, x: Val| ok(p.m.apply(value, x));
    computes_as_the_fold(&mut p, at, a, step);
}

#[test]
fn with_no_motive_the_form_is_the_lambda_form_at_the_scrutinee() {
    let mut p = Prelude::new();
    let (f, a, step) = fold(&mut p, vec![the_name_as_a_call()], served);
    let (e, e_value) = p.m.outer("e", p.nat);
    let form = LocalForm::NoMotive {
        scrutinee: typed(e_value, p.nat),
        expected: Some(p.nat),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.3 should admit the form with no motive at an expected type")
    };
    // (the model states `let x : ℕ = e in N[x]` by a β-redex)
    let shown = p.m.show_term(&tm);
    assert!(
        shown.starts_with("((λ x. ") && shown.ends_with(" e)"),
        "{shown}"
    );
    let value = ok(p.m.eval(&tm));
    let at = move |p: &mut Prelude, x: Val| ok(p.m.instance(value, &[(e, x)]));
    computes_as_the_fold(&mut p, at, a, step);
}

/// A case that names a hypothesis and whose whole body is `elim y [ ]` (4.8): an absurd split in a local form's tree. The
/// language's road asks nothing there that is made for a check of a clause: the model panics if it does.
#[test]
fn an_absurd_case_that_names_a_hypothesis_asks_nothing_of_a_check() {
    // T = t0 | t1 T ⊥ ; elim [ t0 ↦ zero | t1 (r → h) y ↦ elim y [ ] ] ⇐ T → ℕ, and at a scrutinee
    let mut p = Prelude::new();
    let sort = p.m.declare_data("T", 0, vec![], vec![]);
    let ty = p.m.data_value(sort, vec![], vec![]);
    let t0 = p.m.declare_con(sort, "t0", vec![], vec![]);
    let (r, _) = p.m.generic("r", ty);
    let (y, _) = p.m.generic("y", p.bottom);
    let t1 =
        p.m.declare_con(sort, "t1", vec![(r, false), (y, false)], vec![]);
    let zero = p.zero;
    body(&mut p, 0, move |m, _| {
        Ok(m.con_tm(zero, &[], vec![], vec![]))
    });
    let mut absurd = case(
        1,
        c(t1, vec![with(v(0), Some(2)), v(1)]),
        vec![the_name_as_a_call()],
    );
    absurd.body = Body::ElimOfNoCase(PatVar(1));
    let f = cases(&p, vec![case(0, c(t0, vec![]), vec![]), absurd]);
    let goal = p.m.arrow(ty, p.nat);
    let (_, e) = p.m.outer("e", ty);
    let nat = p.nat;
    for form in [
        LocalForm::Lambda {
            expected: Some(goal),
        },
        LocalForm::NoMotive {
            scrutinee: typed(e, ty),
            expected: Some(nat),
        },
    ] {
        assert!(made(&mut p, form, &f).is_ok());
    }
}

#[test]
fn with_no_expected_type_the_two_forms_are_refused() {
    let mut p = Prelude::new();
    let f = cases(&p, vec![]);
    let form = LocalForm::Lambda { expected: None };
    assert!(matches!(made(&mut p, form, &f), Err(Why::NoExpectedType)));
    let (_, e) = p.m.outer("e", p.nat);
    let form = LocalForm::NoMotive {
        scrutinee: typed(e, p.nat),
        expected: None,
    };
    assert!(matches!(made(&mut p, form, &f), Err(Why::NoExpectedType)));
}

#[test]
fn a_goal_that_is_no_function_over_a_data_type_is_refused() {
    let mut p = Prelude::new();
    let f = cases(&p, vec![]);
    let over_a_record = p.m.arrow(p.top, p.nat);
    let form = LocalForm::Lambda {
        expected: Some(p.nat),
    };
    assert!(matches!(
        made(&mut p, form, &f),
        Err(Why::GoalIsNoFunction { .. })
    ));
    // (a function it is: its argument's type is no data type)
    let form = LocalForm::Lambda {
        expected: Some(over_a_record),
    };
    assert!(matches!(
        made(&mut p, form, &f),
        Err(Why::GoalHasNoArgument {
            lacks: crate::why::NoArgument::AtNoDataType { .. },
            ..
        })
    ));
}

#[test]
fn with_no_motive_a_scrutinee_at_no_data_type_is_told_of_the_scrutinee() {
    let mut p = Prelude::new();
    let f = cases(&p, vec![]);
    let (_, e) = p.m.outer("e", p.top);
    let form = LocalForm::NoMotive {
        scrutinee: typed(e, p.top),
        expected: Some(p.nat),
    };
    assert!(matches!(
        made(&mut p, form, &f),
        Err(Why::NotData { x: None, .. })
    ));
}

/// D2 : ℕ → Type 0 ; e0 : (m : ℕ) → D2 m ; e1 : (m : ℕ) → D2 m → D2 m
fn d2(p: &mut Prelude) -> (crate::model::SortId, ConId, ConId) {
    let (index, _) = p.m.generic("i", p.nat);
    let d2 = p.m.declare_data("D2", 0, vec![], vec![index]);
    let (m, m_value) = p.m.generic("m", p.nat);
    let e0 = p.m.declare_con(d2, "e0", vec![(m, false)], vec![m_value]);
    let (m, m_value) = p.m.generic("m", p.nat);
    let d2_m = p.m.data_value(d2, vec![], vec![m_value]);
    let (r, _) = p.m.generic("r", d2_m);
    let e1 =
        p.m.declare_con(d2, "e1", vec![(m, false), (r, false)], vec![m_value]);
    (d2, e0, e1)
}

#[test]
fn a_named_hypothesis_at_an_index_that_is_no_variable_the_goal_over_x() {
    // Γ⁺ = g , a , Q , z , s ;  elim [ e0 m ↦ z | e1 m (r → h) ↦ s r h ] ⇐ (x : D2 (g a)) → Q x
    let mut p = Prelude::new();
    let (d2, e0, e1) = d2(&mut p);
    let nat = p.nat;
    let endo = p.m.arrow(nat, nat);
    let (_, g) = p.m.outer("g", endo);
    let (_, a) = p.m.outer("a", nat);
    let ga = ok(p.m.apply(g, a));
    let d2_ga = p.m.data_value(d2, vec![], vec![ga]);
    let family = p.m.arrow(d2_ga, p.type0);
    let (_, q) = p.m.outer("Q", family);
    let e0_ga = p.m.con_value(e0, vec![ga]);
    let q_e0 = ok(p.m.apply(q, e0_ga));
    let (_, z) = p.m.outer("z", q_e0);
    // s : (r : D2 (g a)) → Q r → Q (e1 (g a) r)
    let (r, r_value) = p.m.generic("r", d2_ga);
    let q_r = ok(p.m.apply(q, r_value));
    let e1_r = p.m.con_value(e1, vec![ga, r_value]);
    let q_e1 = ok(p.m.apply(q, e1_r));
    let step_ty = p.m.arrow(q_r, q_e1);
    let step_ty = p.m.pi_value(r, step_ty);
    let (_, step) = p.m.outer("s", step_ty);
    let (x, x_value) = p.m.generic("x", d2_ga);
    let q_x = ok(p.m.apply(q, x_value));
    let goal = p.m.pi_value(x, q_x);

    let the_name = || Call {
        id: CallId(0),
        at: Span(50),
        of: FunctionId(0),
        args: vec![CallArg::Variable(PatVar(1), 0)],
    };
    body(&mut p, 0, move |m, _| m.quote(z));
    body(&mut p, 1, move |m, leaf| {
        let r = name(leaf, 1);
        let h = match m
            .aside(|m| serve(m, &leaf.nodes, &the_name(), &[r], &[]))
            .0?
        {
            Ok(tm) => tm,
            Err(_) => panic!("the name is refused"),
        };
        let (f, r) = (m.quote(step)?, m.quote(r.value)?);
        Ok(Sem::app(m, f, vec![r, h]))
    });
    let f = cases(
        &p,
        vec![
            case(0, c(e0, vec![v(0)]), vec![]),
            case(1, c(e1, vec![v(0), with(v(1), Some(2))]), vec![the_name()]),
        ],
    );
    let form = LocalForm::Lambda {
        expected: Some(goal),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.2 and 12.4 should admit the name at an index that is no variable")
    };
    let value = ok(p.m.eval(&tm));
    let at_e0 = ok(p.m.apply(value, e0_ga));
    assert!(converts(&mut p, at_e0, z, q_e0));
    let (_, t) = p.m.outer("t", d2_ga);
    let e1_t = p.m.con_value(e1, vec![ga, t]);
    let ty = ok(p.m.apply(q, e1_t));
    let (at_e1, at_t) = (ok(p.m.apply(value, e1_t)), ok(p.m.apply(value, t)));
    let step_t = ok(p.m.apply(step, t));
    let right = ok(p.m.apply(step_t, at_t));
    assert!(converts(&mut p, at_e1, right, ty));
}

#[test]
fn a_name_whose_fields_type_is_no_instance_of_the_scrutinees_is_refused_used_or_not() {
    // elim [ fz k ↦ zero | fs k (i → h) ↦ zero ] ⇐ Fin (suc m) → ℕ : Fin m is no Fin (suc m).
    // The body does not use h, and is never read: "the name is refused" (12.4), at the case's leaf.
    let mut p = Prelude::new();
    let nat = p.nat;
    let (_, m_value) = p.m.outer("m", nat);
    let suc_m = p.suc_value(m_value);
    let fin = p.m.data_value(p.fin, vec![], vec![suc_m]);
    let goal = p.m.arrow(fin, nat);
    let the_name = Call {
        id: CallId(0),
        at: Span(50),
        of: FunctionId(0),
        args: vec![CallArg::Variable(PatVar(1), 0)],
    };
    let zero = p.zero;
    body(&mut p, 0, move |m, _| {
        Ok(m.con_tm(zero, &[], vec![], vec![]))
    });
    body(&mut p, 1, |_, _| panic!("the body is read"));
    let f = cases(
        &p,
        vec![
            case(0, c(p.fz, vec![v(0)]), vec![]),
            case(1, c(p.fs, vec![v(0), with(v(1), Some(2))]), vec![the_name]),
        ],
    );
    let form = LocalForm::Lambda {
        expected: Some(goal),
    };
    assert!(matches!(
        made(&mut p, form, &f),
        Err(Why::CallsEquationFails { position: 0, .. })
    ));
}

#[test]
fn with_no_motive_a_leaf_hands_the_name_over_with_its_value_and_its_type() {
    // elim [ zero ↦ a | suc (m → h) ↦ s m h ] ⇐ ℕ → ℕ, h read off the leaf's names
    let mut p = Prelude::new();
    let the_name = Call {
        id: CallId(0),
        at: Span(50),
        of: FunctionId(0),
        args: vec![CallArg::Variable(PatVar(0), 0)],
    };
    let nat = p.nat;
    let (f, a, step) = fold(&mut p, vec![the_name], move |m, leaf| {
        let h = name(leaf, 1);
        assert!(ok(judge::types_convert(m, h.ty, nat)).is_ok());
        m.quote(h.value)
    });
    let goal = p.m.arrow(nat, nat);
    let form = LocalForm::Lambda {
        expected: Some(goal),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.2 and 12.4 should admit the name on suc's field")
    };
    let value = ok(p.m.eval(&tm));
    let at = move |p: &mut Prelude, x: Val| ok(p.m.apply(value, x));
    computes_as_the_fold(&mut p, at, a, step);
}

#[test]
fn a_name_on_an_infinitary_field_is_a_function_of_the_fields_binders() {
    // O = oz | olim (ℕ → O).   elim [ oz ↦ a | olim (g → h) ↦ s g h ] ⇐ O → ℕ, h handed on unapplied.
    // 12.4's translation lists the call with g bare.
    let mut p = Prelude::new();
    let nat = p.nat;
    let o = p.m.declare_data("O", 0, vec![], vec![]);
    let o_ty = p.m.data_value(o, vec![], vec![]);
    let oz = p.m.declare_con(o, "oz", vec![], vec![]);
    let branches = p.m.arrow(nat, o_ty);
    let (g, _) = p.m.generic("g", branches);
    let olim = p.m.declare_con(o, "olim", vec![(g, false)], vec![]);
    let (_, a) = p.m.outer("a", nat);
    let endo = p.m.arrow(nat, nat);
    let step_ty = p.m.arrow(endo, nat);
    let step_ty = p.m.arrow(branches, step_ty);
    let (_, step) = p.m.outer("s", step_ty);
    let the_name = || Call {
        id: CallId(0),
        at: Span(50),
        of: FunctionId(0),
        args: vec![CallArg::Variable(PatVar(0), 0)],
    };
    body(&mut p, 0, move |m, _| m.quote(a));
    body(&mut p, 1, move |m, leaf| {
        let (g, h) = (name(leaf, 0), name(leaf, 1));
        let (f, g, h) = (m.quote(step)?, m.quote(g.value)?, m.quote(h.value)?);
        Ok(Sem::app(m, f, vec![g, h]))
    });
    let f = cases(
        &p,
        vec![
            case(0, c(oz, vec![]), vec![]),
            case(1, c(olim, vec![with(v(0), Some(1))]), vec![the_name()]),
        ],
    );
    let goal = p.m.arrow(o_ty, nat);
    let form = LocalForm::Lambda {
        expected: Some(goal),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.2 and 12.4 should admit a name on an infinitary field")
    };
    let value = ok(p.m.eval(&tm));
    let (_, k) = p.m.outer("k", branches);
    let at_olim = p.m.con_value(olim, vec![k]);
    let left = ok(p.m.apply(value, at_olim));
    // s k (λ w. F (k w))
    let (w, w_value) = p.m.generic("w", nat);
    let k_w = ok(p.m.apply(k, w_value));
    let f_k_w = ok(p.m.apply(value, k_w));
    let hypothesis = p.m.lam_value(w, f_k_w);
    let step_k = ok(p.m.apply(step, k));
    let right = ok(p.m.apply(step_k, hypothesis));
    assert!(converts(&mut p, left, right, nat));
}

#[test]
fn the_form_opens_the_implicit_binders_of_its_expected_type() {
    // elim [ fz k ↦ zero | fs k i ↦ zero ] ⇐ {m : ℕ} → Fin m → ℕ   (12.2's z̄)
    // m is an entry of Δ before x, so `suc k ≃ m` is solved. With m in Γ⁺ it would have no step.
    let mut p = Prelude::new();
    let (nat, fin, fz, fs, zero) = (p.nat, p.fin, p.fz, p.fs, p.zero);
    let (m_var, m_value) = p.m.generic("m", nat);
    let fin_m = p.m.data_value(fin, vec![], vec![m_value]);
    let to_nat = p.m.arrow(fin_m, nat);
    let goal = p.m.pi_value(m_var, to_nat);
    for id in [0, 1] {
        body(&mut p, id, move |m, _| {
            Ok(m.con_tm(zero, &[], vec![], vec![]))
        });
    }
    let mut f = cases(
        &p,
        vec![
            case(0, c(fz, vec![v(0)]), vec![]),
            case(1, c(fs, vec![v(0), v(1)]), vec![]),
        ],
    );
    f.binders = vec![Plicity::Implicit, Plicity::Explicit];
    let form = LocalForm::Lambda {
        expected: Some(goal),
    };
    let Ok(tm) = made(&mut p, form, &f) else {
        panic!("12.2 should admit an expected type that opens with an implicit binder")
    };
    let value = ok(p.m.eval(&tm));
    let (_, k) = p.m.outer("k", nat);
    let (suc_k, at_fz) = (p.suc_value(k), p.m.con_value(fz, vec![k]));
    let at_m = ok(p.m.apply(value, suc_k));
    let (left, z) = (ok(p.m.apply(at_m, at_fz)), p.zero_value());
    assert!(converts(&mut p, left, z, nat));
}

// ---- 12.4

/// `D (f : A) : Type 0 ; c0 : D f ; cs : D f → D f`, and `elim [ c0 ↦ zero | cs (r → h) ↦ suc h ] ⇐ {z : A} → D t → ℕ`, t being
/// what `spelled` makes of z. The name is the call `self {_} r`, and r's type is `D t`.
fn with_one_blank(
    p: &mut Prelude,
    a: Val,
    spelled: impl Fn(&mut Prelude, Val) -> Val,
) -> (Val, Result<Val, Why<M>>) {
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let (param, f) = p.m.generic("f", a);
    let d = p.m.declare_data("D", 0, vec![param], vec![]);
    let c0 = p.m.declare_con(d, "c0", vec![], vec![]);
    let d_f = p.m.data_value(d, vec![f], vec![]);
    let (r, _) = p.m.generic("r", d_f);
    let cs = p.m.declare_con(d, "cs", vec![(r, false)], vec![]);
    let (z, z_value) = p.m.generic("z", a);
    let t = spelled(p, z_value);
    let d_t = p.m.data_value(d, vec![t], vec![]);
    let to_nat = p.m.arrow(d_t, nat);
    let goal = p.m.pi_value(z, to_nat);
    p.m.bodies.clear();
    body(p, 0, move |m, _| Ok(m.con_tm(zero, &[], vec![], vec![])));
    body(p, 1, move |m, leaf| {
        let h = m.quote(name(leaf, 1).value)?;
        Ok(m.con_tm(suc, &[], vec![], vec![h]))
    });
    let the_name = Call {
        id: CallId(0),
        at: Span(50),
        of: FunctionId(0),
        args: vec![CallArg::Blank, CallArg::Variable(PatVar(0), 0)],
    };
    let mut f = cases(
        p,
        vec![
            case(0, c(c0, vec![]), vec![]),
            case(1, c(cs, vec![with(v(0), Some(1))]), vec![the_name]),
        ],
    );
    f.binders = vec![Plicity::Implicit, Plicity::Explicit];
    let form = LocalForm::Lambda {
        expected: Some(goal),
    };
    let made = made(p, form, &f).map(|tm| ok(p.m.eval(&tm)));
    (goal, made)
}

#[test]
fn a_blank_is_found_up_to_eta_at_a_function_and_at_a_record() {
    // {z : ℕ → ℕ} → D z → ℕ, and {z : ℕ → ℕ} → D (λ x. z x) → ℕ
    let mut p = Prelude::new();
    let endo = p.m.arrow(p.nat, p.nat);
    assert!(with_one_blank(&mut p, endo, |_, z| z).1.is_ok());
    let expanded = with_one_blank(&mut p, endo, |p, z| {
        let (x, x_value) = p.m.generic("x", p.nat);
        let z_x = ok(p.m.apply(z, x_value));
        p.m.lam_value(x, z_x)
    });
    assert!(expanded.1.is_ok());
    // {z : ℕ × ℕ} → D z → ℕ, and {z : ℕ × ℕ} → D (z .0 , z .1) → ℕ
    let pair = p.pair_ty(p.nat, p.nat);
    assert!(with_one_blank(&mut p, pair, |_, z| z).1.is_ok());
    let expanded = with_one_blank(&mut p, pair, |p, z| {
        let crate::sem::TypeHead::Record { fields, .. } =
            ok(judge::type_head_or_none(&mut p.m, pair)).0
        else {
            panic!("a × type")
        };
        let parts = fields.iter().map(|f| ok(p.m.project(z, *f))).collect();
        p.m.tuple_value(parts)
    });
    assert!(expanded.1.is_ok());
}

#[test]
fn a_blank_whose_type_has_one_element_wants_no_value_from_the_match() {
    // {z : ⊤} → D z → ℕ, and {z : ⊤} → D (record {}) → ℕ: z stands nowhere in the second
    let mut p = Prelude::new();
    let top = p.top;
    assert!(with_one_blank(&mut p, top, |_, z| z).1.is_ok());
    assert!(
        with_one_blank(&mut p, top, |p, _| p.m.tuple_value(vec![]))
            .1
            .is_ok()
    );
}

#[test]
fn a_blank_is_found_beneath_a_constructor_and_not_beneath_a_neutral() {
    let mut p = Prelude::new();
    let nat = p.nat;
    // {z : ℕ} → D (suc z) → ℕ
    assert!(with_one_blank(&mut p, nat, |p, z| p.suc_value(z)).1.is_ok());
    // {z : ℕ} → D (k z) → ℕ, k of Γ: `k ?z ≡ k z` decides nothing
    let endo = p.m.arrow(nat, nat);
    let (_, k) = p.m.outer("k", endo);
    let stuck = with_one_blank(&mut p, nat, move |p, z| ok(p.m.apply(k, z)));
    assert!(matches!(
        stuck.1,
        Err(Why::HypothesisBlank { column: 0, .. })
    ));
}

#[test]
fn a_blank_that_is_a_type_is_found_bare_and_as_the_domain_of_a_function_type() {
    // {z : Type 0} → D z → ℕ, and {z : Type 0} → D (z → ℕ) → ℕ
    let mut p = Prelude::new();
    let type0 = p.type0;
    assert!(with_one_blank(&mut p, type0, |_, z| z).1.is_ok());
    assert!(
        with_one_blank(&mut p, type0, |p, z| p.m.arrow(z, p.nat))
            .1
            .is_ok()
    );
}

#[test]
fn a_blank_is_found_among_the_parameters_of_a_declared_record_type() {
    // {z : Type 0} → D (Both z ℕ) → ℕ: `Both` is a declared record of the model's, with two parameters
    let mut p = Prelude::new();
    let type0 = p.type0;
    assert!(
        with_one_blank(&mut p, type0, |p, z| p.both_ty(z, p.nat))
            .1
            .is_ok()
    );
}

#[test]
fn a_blank_that_is_met_twice_keeps_its_first_value_and_the_closing_conversion_says_no() {
    // D : ℕ → ℕ → Type 0 ; c0 : (a b : ℕ) → D a b ; cs : (a b : ℕ) → D a (suc a) → D a b
    // elim [ c0 a b ↦ zero | cs a b (r → h) ↦ h ] ⇐ {z : ℕ} → D z z → ℕ: r : D a (suc a), so z ≔ a, and D a a is not r's type
    let mut p = Prelude::new();
    let (nat, zero) = (p.nat, p.zero);
    let (i, _) = p.m.generic("i", nat);
    let (j, _) = p.m.generic("j", nat);
    let d = p.m.declare_data("D", 0, vec![], vec![i, j]);
    let (a0, a0_value) = p.m.generic("a", nat);
    let (b0, b0_value) = p.m.generic("b", nat);
    let c0 = p.m.declare_con(
        d,
        "c0",
        vec![(a0, false), (b0, false)],
        vec![a0_value, b0_value],
    );
    let (a, a_value) = p.m.generic("a", nat);
    let (b, b_value) = p.m.generic("b", nat);
    let suc_a = p.suc_value(a_value);
    let field = p.m.data_value(d, vec![], vec![a_value, suc_a]);
    let (r, _) = p.m.generic("r", field);
    let fields = vec![(a, false), (b, false), (r, false)];
    let cs = p.m.declare_con(d, "cs", fields, vec![a_value, b_value]);
    let (z, z_value) = p.m.generic("z", nat);
    let d_z_z = p.m.data_value(d, vec![], vec![z_value, z_value]);
    let to_nat = p.m.arrow(d_z_z, nat);
    let goal = p.m.pi_value(z, to_nat);
    body(&mut p, 0, move |m, _| {
        Ok(m.con_tm(zero, &[], vec![], vec![]))
    });
    body(&mut p, 1, move |m, leaf| m.quote(name(leaf, 3).value));
    let the_name = Call {
        id: CallId(0),
        at: Span(50),
        of: FunctionId(0),
        args: vec![CallArg::Blank, CallArg::Variable(PatVar(2), 0)],
    };
    let mut f = cases(
        &p,
        vec![
            case(0, c(c0, vec![v(0), v(1)]), vec![]),
            case(
                1,
                c(cs, vec![v(0), v(1), with(v(2), Some(3))]),
                vec![the_name],
            ),
        ],
    );
    f.binders = vec![Plicity::Implicit, Plicity::Explicit];
    let form = LocalForm::Lambda {
        expected: Some(goal),
    };
    assert!(matches!(
        made(&mut p, form, &f),
        Err(Why::CallsEquationFails { position: 0, .. })
    ));
}

#[test]
fn a_blank_for_the_hypothesis_is_read_as_the_field_alone() {
    // zero ↦ a | suc ▢ ↦ s m m, ▢ being m, or (m → _): one term, in each of the three forms
    let mut p = Prelude::new();
    let nat = p.nat;
    let (_, a) = p.m.outer("a", nat);
    let to_nat = p.m.arrow(nat, nat);
    let binary = p.m.arrow(nat, to_nat);
    let (_, step) = p.m.outer("s", binary);
    let (_, e) = p.m.outer("e", nat);
    body(&mut p, 0, move |m, _| m.quote(a));
    body(&mut p, 1, move |m, leaf| {
        let (f, x) = (m.quote(step)?, m.quote(name(leaf, 0).value)?);
        Ok(Sem::app(m, f, vec![x.clone(), x]))
    });
    let text = |p: &Prelude, field: Pat<M>| {
        cases(
            p,
            vec![
                case(0, c(p.zero, vec![]), vec![]),
                case(1, c(p.suc, vec![field]), vec![]),
            ],
        )
    };
    let forms: [fn(&mut Prelude, Val) -> LocalForm<Val>; 3] = [
        |p, e| LocalForm::Motive {
            scrutinee: typed(e, p.nat),
            motive: constant_motive(p),
            others: Vec::new(),
        },
        |p, _| LocalForm::Lambda {
            expected: Some(p.m.arrow(p.nat, p.nat)),
        },
        |p, e| LocalForm::NoMotive {
            scrutinee: typed(e, p.nat),
            expected: Some(p.nat),
        },
    ];
    for form in forms {
        let (bare, blank) = (text(&p, v(0)), text(&p, with(v(0), None)));
        let (first, second) = (form(&mut p, e), form(&mut p, e));
        let (Ok(bare), Ok(blank)) = (made(&mut p, first, &bare), made(&mut p, second, &blank))
        else {
            panic!("both are admitted")
        };
        assert_eq!(p.m.show_term(&bare), p.m.show_term(&blank));
    }
    // On a nested constructor's field, and on a field that is not recursive, it is the field alone too.
    p.m.bodies.clear();
    for id in 0..3 {
        body(&mut p, id, move |m, _| m.quote(a));
    }
    let f = cases(
        &p,
        vec![
            case(0, c(p.zero, vec![]), vec![]),
            case(1, c(p.suc, vec![c(p.zero, vec![])]), vec![]),
            case(2, c(p.suc, vec![c(p.suc, vec![with(v(0), None)])]), vec![]),
        ],
    );
    let form = LocalForm::Lambda {
        expected: Some(to_nat),
    };
    assert!(made(&mut p, form, &f).is_ok());
    // B = mk : ℕ → B
    let b = p.m.declare_data("B", 0, vec![], vec![]);
    let b_ty = p.m.data_value(b, vec![], vec![]);
    let (x, _) = p.m.generic("x", nat);
    let mk = p.m.declare_con(b, "mk", vec![(x, false)], vec![]);
    let f = cases(&p, vec![case(0, c(mk, vec![with(v(0), None)]), vec![])]);
    let form = LocalForm::Lambda {
        expected: Some(p.m.arrow(b_ty, nat)),
    };
    assert!(made(&mut p, form, &f).is_ok());
}

#[test]
fn a_name_stands_on_a_recursive_field_of_the_cases_own_constructor() {
    let mut p = Prelude::new();
    let (_, a_ty) = p.m.outer("A", p.type0);
    let (_, n) = p.m.outer("n", p.nat);
    let vec = p.vec_ty(a_ty, n);
    let goal = p.m.arrow(vec, p.nat);
    let lambda = || LocalForm::Lambda {
        expected: Some(goal),
    };
    // cons m (a → h) t : a is no recursive field
    let f = cases(
        &p,
        vec![case(
            0,
            c(p.cons, vec![v(0), with(v(1), Some(3)), v(2)]),
            vec![],
        )],
    );
    assert!(matches!(
        made(&mut p, lambda(), &f),
        Err(Why::HypothesisOfNoRecursiveField { named, .. }) if named == PatVar(3)
    ));
    // cons m a (cons k b (u → h)) : a nested constructor's field
    let inner = c(p.cons, vec![v(2), v(3), with(v(4), Some(5))]);
    let f = cases(
        &p,
        vec![case(0, c(p.cons, vec![v(0), v(1), inner]), vec![])],
    );
    assert!(matches!(
        made(&mut p, lambda(), &f),
        Err(Why::HypothesisOnANestedPattern { named, .. }) if named == PatVar(5)
    ));
    // cons m a ((cons k b u) → h), with no motive written: h would be a call at a pattern that is no variable
    let under_the_name = c(p.cons, vec![v(2), v(3), v(4)]);
    let f = cases(
        &p,
        vec![case(
            0,
            c(p.cons, vec![v(0), v(1), with(under_the_name, Some(5))]),
            vec![],
        )],
    );
    assert!(matches!(
        made(&mut p, lambda(), &f),
        Err(Why::HypothesisOnANestedPattern { named, .. }) if named == PatVar(5)
    ));
}

/// Where no motive is written h is the form's own function at r, which is defined at X alone.
#[test]
fn with_no_motive_a_name_on_a_field_of_another_sort_of_a_mutual_family_is_refused() {
    // elim [ node n (f → h) ↦ … ] ⇐ Tree → ℕ ; elim e [ node n (f → h) ↦ … ] ⇐ ℕ
    let mut p = Prelude::new();
    let ([tree_ty, _], [node, _, _]) = tree_and_forest(&mut p);
    let goal = p.m.arrow(tree_ty, p.nat);
    let (_, e) = p.m.outer("e", tree_ty);
    let nat = p.nat;
    for form in [
        LocalForm::Lambda {
            expected: Some(goal),
        },
        LocalForm::NoMotive {
            scrutinee: typed(e, tree_ty),
            expected: Some(nat),
        },
    ] {
        let f = cases(
            &p,
            vec![case(0, c(node, vec![v(0), with(v(1), Some(2))]), vec![])],
        );
        assert!(matches!(
            made(&mut p, form, &f),
            Err(Why::HypothesisWhereNoMotiveIsWritten {
                named: PatVar(2),
                ..
            })
        ));
    }
}
