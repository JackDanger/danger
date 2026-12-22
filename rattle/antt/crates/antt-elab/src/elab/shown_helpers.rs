// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A stuck call of a `where` function is shown by the function's name, where the text can write it.
//!
//! What is shown is read through such a function, so its call stands there as an eliminator. An application that is the function's body at some arguments, node for node, is shown as the
//! call at those.

use antt_terms::syntax::{Ix, Terms, Tm, TmId};

use super::seen::Seen;
use super::shown_calls::literal_of;
use super::termmap;
use super::termmap::same_node;

/// A function that may be shown by name.
#[derive(Clone, Debug)]
pub struct Helper {
    pub name: String,
    pub telescope: super::Telescope,
    /// how many binders its block stands beneath, and how many arguments its body binds
    pub binders: (u32, u32),
    /// the body, a term over those, with its `let`s put in
    pub body: TmId,
}

/// How many nodes one body may have, and how many pairs of nodes one match may compare.
const MOST: u64 = 4_096;

/// `t` as a value is read back: with no `let`, no ascription and no applied λ, and with literals for the constructors that make one.
fn lets_put_in<S: termmap::Steps>(seen: Seen<'_>, s: &mut S, t: TmId) -> TmId {
    s.probe();
    let ts = seen.terms();
    termmap::map_nodes(ts, s, t, 0, true, &mut |s, _, node| match ts.get(node) {
        Tm::Let(_, _, value, body) => {
            let put_in = termmap::subst0(ts, s, body, value);
            Some(lets_put_in(seen, s, put_in))
        }
        Tm::The(_, it) => Some(lets_put_in(seen, s, it)),
        Tm::App(f, x) => {
            let [f, x] = [f, x].map(|it| lets_put_in(seen, s, it));
            Some(match ts.get(f) {
                Tm::Lam(_, body) => termmap::subst0(ts, s, body, x),
                _ => ts.add(Tm::App(f, x)),
            })
        }
        Tm::Con(c, _) => {
            let fields = ts.children(node).into_iter();
            let fields = Vec::from_iter(fields.map(|it| lets_put_in(seen, s, it)));
            let literal = literal_of(ts, seen.native_bindings(), c, &fields);
            Some(literal.unwrap_or_else(|| ts.add(Tm::Con(c, ts.args(&fields)))))
        }
        _ => None,
    })
}

/// `t`, its function part, and so on down to its head.
fn applied(ts: &Terms, t: TmId) -> impl Iterator<Item = TmId> {
    std::iter::successors(Some(t), |t| match ts.get(*t) {
        Tm::App(f, _) => Some(f),
        _ => None,
    })
}

/// The function and the arguments of the call that `t` is. `standing`: where `t` stands.
pub(crate) fn call_of(
    seen: Seen<'_>,
    helpers: &[Helper],
    (t, standing): (TmId, antt_text::copy::Standing),
) -> Option<(antt_text::copy::Local, Vec<TmId>)> {
    let (ts, stack) = (seen.terms(), seen.stack());
    let mut spine: Vec<TmId> = applied(ts, t).collect();
    if let (Tm::Let(..), false) = (ts.get(*spine.last()?), helpers.is_empty()) {
        let put_in = termmap::visiting_at_most(stack, MOST, |s| lets_put_in(seen, s, t))?;
        spine = applied(ts, put_in).collect();
    }
    helpers.iter().find_map(|it| {
        (it.binders.0 as usize <= standing.context).then_some(())?;
        let under = standing.depth as u32 - it.binders.0;
        let more = spine.len().checked_sub(applied(ts, it.body).count())?;
        let mut found = vec![None; it.binders.1 as usize];
        is_at(ts, stack, (it.body, spine[more]), under, &mut found)?;
        let after = spine[..more].iter().rev().map(|t| match ts.get(*t) {
            Tm::App(_, x) => Some(x),
            _ => None,
        });
        Some((
            ((*it.name).into(), it.telescope.clone()),
            found
                .into_iter()
                .rev()
                .chain(after)
                .collect::<Option<_>>()?,
        ))
    })
}

/// Whether the second term is the first with something put for its last `found.len()` variables, which is noted there, the innermost first. The second stands `under` more binders than the first's other variables do.
/// Each must stand at a place that fixes its type, or the call might be ill typed: an argument of what is not found; or, at such a place, a field, a body, or a function of variables that are bound there, no two alike.
fn is_at(
    ts: &Terms,
    stack: antt_terms::StackBudget,
    pair: (TmId, TmId),
    under: u32,
    found: &mut [Option<TmId>],
) -> Option<()> {
    let uncounted = &mut termmap::Uncounted::in_a_task(stack);
    termmap::Steps::probe(uncounted);
    let (arguments, mut typed) = (found.len() as u32, vec![false; found.len()]);
    // (with each pair: the binders around it, whether their types are fixed, and whether its own is)
    let mut work = vec![(pair, 0, true, false)];
    for _ in 0..MOST {
        let Some(((p, t), inside, sure, fixed)) = work.pop() else {
            return typed.iter().all(|it| *it).then_some(());
        };
        let node = ts.get(p);
        if let Tm::Var(Ix(i)) = node {
            let Some(k) = i.checked_sub(inside).filter(|k| *k < arguments) else {
                let there = if i < inside { i } else { i - arguments + under };
                (ts.get(t) == Tm::Var(Ix(there))).then_some(())?;
                continue;
            };
            // (one under a binder is copied, and calls may nest)
            (inside == 0 || termmap::size_at_most(ts, t, 512).is_some()).then_some(())?;
            let mut bound_inside = false;
            let it = match inside {
                0 => t,
                _ => termmap::map_vars_of_a_graph(ts, uncounted, t, &mut |_, in_it, i| {
                    let free = i.0.checked_sub(in_it)?;
                    bound_inside |= free < inside;
                    Some(ts.add(Tm::Var(Ix(i.0 - inside.min(free)))))
                }),
            };
            (!bound_inside).then_some(())?;
            let first = *found[k as usize].get_or_insert(it);
            typed[k as usize] |= fixed;
            if first != it {
                is_at(ts, stack, (first, it), 0, &mut [])?;
            }
            continue;
        }
        same_node(ts, p, t).then_some(())?;
        let (mut head, a_body) = (
            p,
            matches!(node, Tm::Lam(..) | Tm::ExtLam(..) | Tm::ILam(..)),
        );
        while let Tm::App(f, _) | Tm::Proj(f, _) = ts.get(head) {
            head = f;
        }
        let fixes = match (node, ts.get(head)) {
            (Tm::App(_, x), Tm::Var(Ix(i))) if (inside..inside + arguments).contains(&i) => {
                let x = ts.get(x);
                let again = applied(ts, p)
                    .skip(1)
                    .any(|f| matches!(ts.get(f), Tm::App(_, y) if ts.get(y) == x));
                fixed && sure && !again && matches!(x, Tm::Var(x) if x.0 < inside)
            }
            (Tm::App(..), Tm::Var(Ix(i))) => sure || i >= inside,
            (Tm::App(..), head) => matches!(head, Tm::Def(..) | Tm::Elim(..) | Tm::DataTy(..)),
            (node, _) => fixed && (a_body || matches!(node, Tm::Con(..) | Tm::Rec(_))),
        };
        let parts = ts.children_under(p).into_iter().zip(ts.children(t));
        let sure = sure && (fixed || !a_body);
        work.extend(parts.map(|((p, more), t)| ((p, t), inside + more, sure, fixes)));
    }
    None
}
