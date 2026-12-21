// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The record of one variable's projections is shown as that variable, for print alone.

use super::seen::Seen;
use super::termmap::{self, Answered};
use super::unify::ByNumber;
pub(crate) use crate::elab::shown_as_variables::*;
use crate::elab::shows::kcx::*;
use crate::fillings::tree::{TreeDigest, Walk, unrenamed};
use crate::hash::{Map, Set};
use antt_terms::syntax::{Ix, Terms, Tm, TmId};

/// The two terms that a refusal holds against each other, with `f r` for `f record { x = r.x; … }` if `f r` stands in one of them too. Then `r` has the type that the literal stands at, so
/// the two are equal by η, and the prints do not seem to differ there. No step is counted.
pub(super) fn spelled_alike(
    ts: &Terms,
    stack: antt_terms::StackBudget,
    mut sides: [TmId; 2],
) -> [TmId; 2] {
    use super::termmap::{Uncounted, map_nodes_of_a_graph};
    let (mut trees, s) = (
        Walk::over(ts, &ByNumber, &unrenamed),
        &mut Uncounted::in_a_task(stack),
    );
    // (a call's later literal fits once its earlier ones have given way)
    for _ in 0..MOST_LITERALS_IN_A_CALL {
        let (mut calls, before) = (Set::<(u32, _)>::default(), sides);
        let one = some_argument_projects(ts, &sides);
        for side in sides.into_iter().filter(|_| one) {
            map_nodes_of_a_graph(ts, s, side, false, &mut |_, under, node| {
                if let Tm::App(..) = ts.get(node) {
                    calls.insert((under, trees.term(node)));
                }
                None
            });
        }
        if !one {
            break;
        }
        sides = sides.map(|side| {
            map_nodes_of_a_graph(ts, s, side, false, &mut |s, under, node| {
                let Tm::App(f, literal) = ts.get(node) else {
                    return None;
                };
                let same = &mut |_: &mut _, a, b| trees.term(a) == trees.term(b);
                let call = ts.add(Tm::App(
                    f,
                    super::what_it_projects(ts, s, same, &mut |_, t| t, |_, _| true, literal)?,
                ));
                // (a variable that the term itself binds may have another type in the other place)
                let mut outer = true;
                super::derived::free_levels(ts, call, under, &mut |_| outer = false);
                (outer && calls.contains(&(under, trees.term(call)))).then_some(call)
            })
        });
        if sides == before {
            break;
        }
    }
    sides
}

/// For a hover's type, which holds the literals themselves: an argument `record { f = r.f; … }` of a definition or type former is shown as `r`, a variable of the context or a
/// field of one, if the type of `r` and the declared type are one tree. It asks the kernel for the type of `r`.
pub(super) struct Hovered<'a> {
    seen: Seen<'a>,
    /// the type of `r`, read back within [`MOST_NODES_OF_A_TYPE`] steps
    type_of: &'a dyn Fn(&mut Reader<'_, '_>, TmId) -> Option<TmId>,
    answered: Answered,
    trees: Walk<'a>,
    /// of a literal: `r`
    projects: Map<TmId, Option<TmId>>,
    /// of an `r` under so many binders: its type there
    types: Map<(TreeDigest, u32), Option<TreeDigest>>,
    /// how many more declared types may pass [`MOST_NODES_OF_A_TYPE`] before no more are looked at
    may_give_up: u32,
}

/// The most nodes that are visited to put a call's arguments into a declared type (an argument is a graph, and is applied there as a tree), and the most steps for reading the type of `r`.
pub(super) const MOST_NODES_OF_A_TYPE: u64 = 1024;

impl<'a> Hovered<'a> {
    pub(super) fn new(
        seen: Seen<'a>,
        type_of: &'a dyn Fn(&mut Reader<'_, '_>, TmId) -> Option<TmId>,
    ) -> Self {
        Hovered {
            seen,
            type_of,
            answered: Answered::default(),
            trees: Walk::over(seen.terms(), &ByNumber, &unrenamed),
            projects: Map::default(),
            types: Map::default(),
            may_give_up: 16,
        }
    }

    /// `t`, a graph under so many binders beneath the context, by the rule.
    pub(super) fn shown(&mut self, st: &mut Reader<'_, '_>, t: TmId, under: u32) -> TmId {
        st.probe_stack();
        if let Some(shown) = self.answered.get(&(t, under)) {
            return *shown;
        }
        let ts = self.seen.terms();
        let mut shown = termmap::map_nodes(ts, st, t, under, false, &mut |st, under, part| {
            (part != t).then(|| self.shown(st, part, under))
        });
        if let Tm::App(f, literal) = ts.get(shown)
            && let Some(r) = self.in_place_of(st, (f, literal), under)
        {
            shown = ts.add(Tm::App(f, r));
        }
        self.answered.insert((t, under), shown);
        shown
    }

    /// What is shown for `literal`, the argument of `f`, if the rule applies.
    fn in_place_of(
        &mut self,
        st: &mut Reader<'_, '_>,
        (f, literal): (TmId, TmId),
        under: u32,
    ) -> Option<TmId> {
        let (ts, trees) = (self.seen.terms(), &mut self.trees);
        begins_with_a_projection(ts, literal).then_some(())?;
        let same = &mut |_: &mut _, a, b| trees.term(a) == trees.term(b);
        let r = (*(self.projects.entry(literal)).or_insert_with(|| {
            super::what_it_projects(ts, st, same, &mut |_, t| t, is_a_path, literal)
        }))?;
        let (mut head, mut args) = (f, Vec::new());
        while let Tm::App(g, u) = ts.get(head) {
            args.push(u);
            head = g;
        }
        args.reverse();
        let (mut ty, levels) = declared_type(self.seen, head)?;
        for _ in &args {
            let Tm::Pi(_, _, rest) = ts.get(ty) else {
                return None;
            };
            ty = rest;
        }
        let Tm::Pi(_, declared, _) = ts.get(ty) else {
            return None;
        };
        let its = self.type_under(st, r, under)?;
        let levels = Vec::from_iter((0..levels.len()).map(|k| ts.level_arg(levels, k)));
        let left = self.may_give_up.checked_sub(1)?;
        let declared = termmap::visiting_at_most(self.seen.stack(), MOST_NODES_OF_A_TYPE, |s| {
            let declared = termmap::at_levels(ts, s, declared, &levels);
            termmap::instantiate_a_graph(ts, s, declared, &args, &mut Answered::default())
        });
        if declared.is_none() {
            self.may_give_up = left;
        }
        (self.trees.term(declared?) == its).then_some(r)
    }

    /// The type of `r`, which stands under so many binders, if it is a variable of the context or a field of one.
    fn type_under(&mut self, st: &mut Reader<'_, '_>, r: TmId, under: u32) -> Option<TreeDigest> {
        let (ts, key) = (self.seen.terms(), (self.trees.term(r), under));
        if let Some(known) = self.types.get(&key) {
            return *known;
        }
        self.types.insert(key, None);
        let (mut of, mut labels) = (r, Vec::new());
        while let Tm::Proj(inner, label) = ts.get(of) {
            labels.push(label);
            of = inner;
        }
        let x = match ts.get(of) {
            Tm::Var(x) => x.0.checked_sub(under),
            _ => None,
        };
        let outside = x.map(|x| {
            let x = ts.add(Tm::Var(Ix(x)));
            (labels.into_iter().rev()).fold(x, |of, label| ts.add(Tm::Proj(of, label)))
        });
        let ty = outside.and_then(|r| (self.type_of)(st, r)).map(|ty| {
            let ty = self.shown(st, ty, 0);
            let ty = termmap::shift_a_graph(ts, st, ty, under);
            self.trees.term(ty)
        });
        self.types.insert(key, ty);
        ty
    }
}

/// Whether `t` is a variable or a field of one.
fn is_a_path(ts: &Terms, mut t: TmId) -> bool {
    while let Tm::Proj(of, _) = ts.get(t) {
        t = of;
    }
    matches!(ts.get(t), Tm::Var(_))
}

/// Whether `t` is a record literal whose first field may be a projection.
fn begins_with_a_projection(ts: &Terms, t: TmId) -> bool {
    matches!(ts.get(t), Tm::Rec(fields) if !fields.is_empty() && matches!(ts.get(ts.field(fields, 0).1), Tm::Proj(..) | Tm::Rec(_) | Tm::Lam(..)))
}

/// Whether such a literal is an argument somewhere in `terms`. No step is counted.
pub(super) fn some_argument_projects(ts: &Terms, terms: &[TmId]) -> bool {
    let mut one = false;
    ts.for_each_reachable(terms, |_, node| {
        one |= matches!(node, Tm::App(_, argument) if begins_with_a_projection(ts, argument));
    });
    one
}

/// The most passes that [`spelled_alike`] makes over both terms. Each takes one literal from a call, so a ninth stays as it is.
const MOST_LITERALS_IN_A_CALL: usize = 8;
