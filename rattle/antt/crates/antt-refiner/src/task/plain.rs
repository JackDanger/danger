// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which goals are data.

use antt_values::term::Terms;
use antt_values::{Cx, Lenv, Machine, Node, Scope, Tm, Val, View};

/// Whether the type is data with no statement in it: a universe; a record of such, or a function into such; a data type with no index and
/// no path, with two constructors or a field, all of whose fields are recursive or such.
/// Its head is computed; its parts are taken at sight, and what lies too deep counts as data.
pub fn is_plainly_data(m: &mut Machine, cx: Cx, ty: Val) -> bool {
    let ty = m.former(ty);
    at_sight(m, cx, ty, &mut 64)
}

/// Whether it is, or is a sum or a variable, or a record or a type of one constructor of which a field is, at any depth; or a function into such.
pub fn holds_data(m: &mut Machine, cx: Cx, ty: Val) -> bool {
    in_a_part(m, cx, ty, false, &mut 64)
}

/// The same, where these count too: a type that is stuck and not sealed, a path between types, a type with indices, paths or recursion.
pub fn may_hold_data(m: &mut Machine, cx: Cx, ty: Val) -> bool {
    in_a_part(m, cx, ty, true, &mut 64)
}

fn under_its_arguments(m: &mut Machine, mut cx: Cx, mut ty: Val) -> (Cx, Val) {
    loop {
        ty = m.former(ty);
        let View::Pi(..) = m.view(ty) else {
            return (cx, ty);
        };
        let (dom, x);
        dom = m.pi_dom(ty);
        (cx, x) = m.assume(cx, dom);
        ty = m.pi_cod(ty, x);
    }
}

/// Whether it is a universe; a record or a data type of which a field is, at any depth; or a function into such, or a path in such.
pub fn holds_types(m: &mut Machine, cx: Cx, ty: Val, left: &mut u32) -> bool {
    m.meter.probe();
    let (mut cx, ty) = under_its_arguments(m, cx, ty);
    let Some(less) = left.checked_sub(1) else {
        return true;
    };
    *left = less;
    let mut any = |m: &mut Machine, mut at: Scope, tele: &[Tm], own: &dyn Fn(usize) -> bool| {
        let mut cx = cx;
        tele.iter().enumerate().any(|(k, &field)| {
            let field = m.eval_in(at, field);
            let found = !own(k) && holds_types(m, cx, field, left);
            let x;
            (cx, x) = m.assume(cx, field);
            at = m.push_on(at, x);
            found
        })
    };
    if let Some((at, tele, _)) = m.record_fields(ty) {
        return any(m, at, tele, &|_| false);
    }
    match m.view(ty) {
        View::Type(_) => true,
        View::Ext(1, ..) => {
            let dims = m.new_dims(cx.depth, ty);
            let family = m.family(ty, dims);
            cx = m.assume(cx, Val::INTERVAL).0;
            holds_types(m, cx, family, left)
        }
        View::Data(d, sort, lv, params) if m.data(d).info().plain => {
            let (data, at) = (m.data(d), m.push_all(Scope::empty(lv), params.iter()));
            let mut all = data.cons.iter().zip(&data.info().cons);
            all.any(|(con, it)| {
                con.sort == sort && any(m, at, &it.fields, &|k| it.recs[k].is_some())
            })
        }
        _ => false,
    }
}

fn in_a_part(m: &mut Machine, cx: Cx, ty: Val, wide: bool, left: &mut u32) -> bool {
    m.meter.probe();
    let (mut cx, ty) = under_its_arguments(m, cx, ty);
    let (mut at, fields) = match (m.record_fields(ty), m.view(ty)) {
        (Some((at, tele, _)), _) => (at, tele),
        (_, View::Var(_)) => return true,
        (_, View::Data(d, sort, lv, params)) if m.data(d).info().plain => {
            let data = m.data(d);
            let all = data.cons.iter().zip(&data.info().cons);
            match Vec::from_iter(all.filter(|it| it.0.sort == sort))[..] {
                [(_, one)] if one.recs.iter().all(Option::is_none) => {
                    (m.push_all(Scope::empty(lv), params.iter()), &one.fields[..])
                }
                [_, _, ..] => return true,
                [_] if wide => return true,
                _ => return at_sight(m, cx, ty, left),
            }
        }
        (_, View::Data(..)) if wide => return true,
        (_, View::Ext(1, ..)) if wide => return holds_types(m, cx, ty, left),
        (_, View::Rigid(..)) => return at_sight(m, cx, ty, left),
        _ if wide && ty.stuck() => return true,
        _ => return at_sight(m, cx, ty, left),
    };
    let Some(less) = left.checked_sub(1) else {
        return true;
    };
    *left = less;
    fields.iter().any(|&field| {
        let field = m.eval_in(at, field);
        let found = in_a_part(m, cx, field, wide, left);
        let x;
        (cx, x) = m.assume(cx, field);
        at = m.push_on(at, x);
        found
    })
}

/// `is_plainly_data`, as far as it shows without running a match.
fn at_sight(m: &mut Machine, mut cx: Cx, ty: Val, left: &mut u32) -> bool {
    m.meter.probe();
    let mut ty = m.open(ty);
    while let View::Call(d, ..) = m.view(ty) {
        let Some(mut body) = m.body_text(d, cx.held()) else {
            return false;
        };
        while let Node::Lam(_, of) | Node::App(of, _) = m.node(body) {
            body = of;
        }
        let stands_for = matches!(
            m.node(body),
            Node::Def(..)
                | Node::Data(..)
                | Node::Record(..)
                | Node::Pi(..)
                | Node::RecTy(..)
                | Node::Type(_)
        );
        if !stands_for || *left == 0 {
            return stands_for;
        }
        *left -= 1;
        ty = m.step(ty);
        ty = m.open(ty);
    }
    let Some(less) = left.checked_sub(1).filter(|_| !ty.waits()) else {
        return !ty.waits();
    };
    *left = less;
    let mut each =
        |m: &mut Machine, mut at: Scope, tele: &[Tm], recursive: &dyn Fn(usize) -> bool| {
            let mut cx = cx;
            tele.iter().enumerate().all(|(k, &field)| {
                let field = m.eval_in(at, field);
                let plain = recursive(k) || at_sight(m, cx, field, left);
                let x;
                (cx, x) = m.assume(cx, field);
                at = m.push_on(at, x);
                plain
            })
        };
    if let Some((at, tele, _)) = m.record_fields(ty) {
        return !tele.is_empty() && each(m, at, tele, &|_| false);
    }
    match m.view(ty) {
        View::Type(_) => true,
        View::Pi(_, cod) => {
            let dom = m.pi_dom(ty);
            let dom = m.force(dom);
            if matches!(m.view(dom), View::CofSort | View::ProofSort(_)) {
                return false;
            }
            let x;
            (cx, x) = m.assume(cx, dom);
            let end = m.pi_cod(ty, x);
            // (binders that are written in a row are one part)
            *left += u32::from(matches!(m.node(cod), Node::Pi(..)));
            at_sight(m, cx, end, left)
        }
        View::Data(d, sort, lv, params) if m.data(d).info().plain => {
            let (data, at) = (m.data(d), m.push_all(Scope::empty(lv), params.iter()));
            let cons = Vec::from_iter(
                data.cons
                    .iter()
                    .zip(&data.info().cons)
                    .filter(|it| it.0.sort == sort),
            );
            (cons.len() > 1 || cons.iter().any(|it| !it.0.fields.is_empty()))
                && (cons.iter())
                    .all(|(_, info)| each(m, at, &info.fields, &|k| info.recs[k].is_some()))
        }
        _ => false,
    }
}

/// Whether it shows that it has one element at most: a path with both ends in a set, an empty type, or records of and functions into such.
pub fn is_plainly_a_statement(m: &mut Machine, cx: Cx, ty: Val) -> bool {
    of_level(m, cx, ty, (false, false, false), &mut 64)
}

/// `is_plainly_a_statement`, as far as it shows without running a match.
pub fn is_a_statement_at_sight(m: &mut Machine, cx: Cx, ty: Val) -> bool {
    of_level(m, cx, ty, (false, true, false), &mut 64)
}

/// The same with no path and no family: η makes its elements equal.
pub fn has_one_element_at_sight(m: &mut Machine, cx: Cx, ty: Val) -> bool {
    of_level(m, cx, ty, (false, true, true), &mut 64)
}

/// `set`: or that its paths have.
fn of_level(
    m: &mut Machine,
    mut cx: Cx,
    ty: Val,
    (set, at_sight, by_eta): (bool, bool, bool),
    left: &mut u32,
) -> bool {
    m.meter.probe();
    let Some(less) = left.checked_sub(1) else {
        return false;
    };
    *left = less;
    let ty = if at_sight { m.open(ty) } else { m.former(ty) };
    if let (true, View::Call(d, ..)) = (at_sight, m.view(ty)) {
        let Some(mut body) = m.body_text(d, cx.held()) else {
            return false;
        };
        while let Node::Lam(_, of) | Node::App(of, _) | Node::Let(_, _, of) = m.node(body) {
            body = of;
        }
        use Node::{Data, Def, Ext, Pi, RecTy, Record};
        return matches!(
            m.node(body),
            Def(..) | Data(..) | Record(..) | Pi(..) | RecTy(..) | Ext(..)
        ) && {
            let ty = m.step(ty);
            of_level(m, cx, ty, (set, at_sight, by_eta), left)
        };
    }
    let mut each = |m: &mut Machine, (mut at, set), tele: &[Tm], own: &dyn Fn(usize) -> bool| {
        let mut cx = cx;
        tele.iter().enumerate().all(|(k, &field)| {
            let field = m.eval_in(at, field);
            let plain = own(k) || of_level(m, cx, field, (set, at_sight, by_eta), left);
            let x;
            (cx, x) = m.assume(cx, field);
            at = m.push_on(at, x);
            plain
        })
    };
    if let Some((at, tele, _)) = m.record_fields(ty) {
        return each(m, (at, set), tele, &|_| false);
    }
    match m.view(ty) {
        View::Pi(dom, _) if !matches!(m.node(dom), Node::PrfSort(_)) => {
            let (dom, x);
            dom = m.pi_dom(ty);
            (cx, x) = m.assume(cx, dom);
            let end = m.pi_cod(ty, x);
            of_level(m, cx, end, (set, at_sight, by_eta), left)
        }
        View::Ext(1, _, faces) if !by_eta => {
            let holds = |m: &mut Machine, r| {
                let none = Scope::empty(Lenv::NONE);
                (faces.iter()).any(|face| m.eval_with(none, &[r], face[0]) == Val::TOP)
            };
            let ends = holds(m, Val::ZERO) && holds(m, Val::ONE);
            let dims = m.new_dims(cx.depth, ty);
            let family = m.family(ty, dims);
            cx = m.assume(cx, Val::INTERVAL).0;
            ends && of_level(m, cx, family, (true, at_sight, by_eta), left)
        }
        View::Data(d, sort, lv, params) if m.data(d).info().plain => {
            let (data, at) = (m.data(d), m.push_all(Scope::empty(lv), params.iter()));
            let all = data.cons.iter().zip(&data.info().cons);
            let mut all = all.filter(|it| it.0.sort == sort).peekable();
            let alone = data.sorts.len() == 1 && data.sorts[0].indices.is_empty();
            // (an empty sort beside one that has constructors has no η)
            all.peek().is_none() && (!by_eta || data.cons.is_empty())
                || set
                    && alone
                    && all.all(|(_, it)| each(m, (at, set), &it.fields, &|k| it.recs[k].is_some()))
        }
        // (a family over sets whose indices tell its constructors apart, and all in them that is no statement)
        View::Data(d, _, lv, args) if at_sight && !by_eta && m.data(d).sorts.len() == 1 => {
            let (data, terms) = (m.data(d), m.terms);
            let at = m.push_all(Scope::empty(lv), args.to(data.params.len()).iter());
            let cons = &data.cons;
            let apart = |a: usize, b: usize| are_apart(terms, &cons[a].indices, &cons[b].indices);
            let small = |all: &[Tm]| all.iter().all(|&t| u32::from(terms.weight(t)) <= less);
            cons.len() <= less as usize
                && cons.iter().all(|it| it.dims == 0 && small(&it.indices))
                && (0..cons.len()).all(|a| (0..a).all(|b| apart(a, b)))
                && each(m, (at, true), &data.sorts[0].indices, &|_| false)
                && cons.iter().zip(&data.info().cons).all(|(con, it)| {
                    let later = |k| it.recs[k + 1..].iter().filter(|it| it.is_none()).count();
                    let told = |k| tells(terms, &con.indices, later(k) as u32);
                    each(m, (at, false), &it.fields, &|k| {
                        it.recs[k].is_some() || told(k)
                    })
                })
        }
        _ => false,
    }
}

/// At some place they have other constructors.
fn are_apart(terms: &Terms, these: &[Tm], those: &[Tm]) -> bool {
    let mut work = Vec::from_iter(these.iter().zip(those));
    while let Some((&a, &b)) = work.pop() {
        match (terms.node(a), terms.node(b)) {
            (Node::Con(c, xs), Node::Con(d, ys)) if c == d => work.extend(xs.iter().zip(ys)),
            (Node::Nat(a), Node::Nat(b)) if a != b => return true,
            (Node::Con(..), Node::Con(..))
            | (Node::Nat(0), Node::Con(_, [_]))
            | (Node::Con(_, [_]), Node::Nat(0)) => return true,
            _ => {}
        }
    }
    false
}

/// The variable stands in them under constructors alone.
fn tells(terms: &Terms, all: &[Tm], x: u32) -> bool {
    let mut work = all.to_vec();
    while let Some(t) = work.pop() {
        match terms.node(t) {
            Node::Con(_, parts) => work.extend(parts),
            _ if terms.var(t) == Some(x) => return true,
            _ => {}
        }
    }
    false
}
