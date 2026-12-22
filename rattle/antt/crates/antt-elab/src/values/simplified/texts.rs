// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the text of a definition shows, with nothing computed.

use super::super::read::Reader;
use antt_terms::globals::DefBody;
use antt_terms::syntax::{DefId, Ix, Name, Terms, Tm, TmId};
use antt_values::{Binder, Node, Val, View};

/// Through how many definitions the body of a λ may come to a type former, to count as a statement.
const DEFINITIONS_DEEP: usize = 4;
/// How many nodes of a body [`projected_parameters`] goes over.
pub(super) const NODES_LOOKED_AT: usize = 256;

/// With what a definition's body takes something apart at its head.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(in super::super) enum Heads {
    /// a match on a data type
    AnEliminator,
    /// a field, a path at dimensions, `out_s` or a coercion: none chooses a clause
    Another,
}

/// The node at the head of `t`, once λs, ascriptions, `let`s and arguments are stripped off. A variable that one of those `let`s binds is followed to its value.
pub(super) fn head(ts: &Terms, mut t: TmId) -> Tm {
    let mut binders: Vec<Option<TmId>> = Vec::new();
    loop {
        t = match ts.get(t) {
            Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) | Tm::LamP(_, b) | Tm::ExtLam(_, b) => {
                binders.push(None);
                b
            }
            Tm::Let(_, _, v, b) => {
                binders.push(Some(v));
                b
            }
            Tm::The(_, it) | Tm::App(it, _) => it,
            variable @ Tm::Var(Ix(i)) => {
                let at = binders.len().checked_sub(1 + i as usize);
                let Some((at, value)) = at.and_then(|at| Some((at, binders[at]?))) else {
                    return variable;
                };
                binders.truncate(at);
                value
            }
            it => return it,
        }
    }
}

/// `None` if the [`head`] of the body `t` takes nothing apart.
pub(in super::super) fn headed_by_an_elimination(ts: &Terms, t: TmId) -> Option<Heads> {
    match head(ts, t) {
        Tm::Elim(..) => Some(Heads::AnEliminator),
        Tm::Proj(..) | Tm::ExtApp(_) | Tm::OutS(_) | Tm::Coe(..) => Some(Heads::Another),
        _ => None,
    }
}

/// The body under its leading λs, and how many those are. A λ over a proof is not counted: the definition that holds a sealed body may begin with one.
fn under_its_binders(ts: &Terms, mut t: TmId) -> (TmId, usize) {
    let mut binders = 0;
    loop {
        t = match ts.get(t) {
            Tm::Lam(_, b) | Tm::ILam(_, b) | Tm::CLam(_, b) => {
                binders += 1;
                b
            }
            Tm::LamP(_, b) | Tm::The(_, b) => b,
            _ => return (t, binders),
        }
    }
}

/// Whether the body does nothing at its head but project and call: it ends in a definition, or in a variable that is not applied. In a record literal the look goes on
/// in `field`, which is taken of the body next. `builds`: such a literal has to come first.
pub(super) fn calls_and_projects(
    ts: &Terms,
    mut t: TmId,
    mut field: Option<Name>,
    mut builds: bool,
) -> bool {
    let mut applied = false;
    loop {
        t = match ts.get(t) {
            Tm::Lam(_, it) | Tm::LamP(_, it) | Tm::The(_, it) | Tm::Let(.., it) => it,
            Tm::Rec(all) => {
                let mut all = (0..all.len()).map(|k| ts.field(all, k));
                let wanted = field.take();
                let Some((_, it)) = all.find(|it| Some(it.0) == wanted) else {
                    return true;
                };
                builds = false;
                it
            }
            _ if builds => return false,
            Tm::Proj(it, _) => it,
            Tm::App(it, _) => {
                applied = true;
                it
            }
            head => return matches!(head, Tm::Def(..)) || !applied && matches!(head, Tm::Var(_)),
        }
    }
}

/// Whether a record literal stands under the body's λs, ascriptions and `let`s.
pub(super) fn is_written_as_a_record(ts: &Terms, mut body: TmId) -> bool {
    while let Tm::Lam(_, it) | Tm::LamP(_, it) | Tm::The(_, it) | Tm::Let(.., it) = ts.get(body) {
        body = it;
    }
    matches!(ts.get(body), Tm::Rec(_))
}

/// Whether a record literal heads the body, and a definition heads its field `label`.
pub(super) fn field_calls_a_definition(ts: &Terms, body: TmId, label: Name) -> bool {
    let Tm::Rec(all) = head(ts, body) else {
        return false;
    };
    let mut all = (0..all.len()).map(|k| ts.field(all, k));
    all.any(|it| it.0 == label && matches!(head(ts, it.1), Tm::Def(..)))
}

/// The positions of the parameters of which the body takes a field, as far as its first [`NODES_LOOKED_AT`] nodes show.
pub(super) fn projected_parameters(ts: &Terms, body: TmId) -> Vec<usize> {
    let (under, binders) = under_its_binders(ts, body);
    let (mut todo, mut found) = (vec![(under, 0)], Vec::new());
    for _ in 0..NODES_LOOKED_AT {
        let Some((t, over)) = todo.pop() else { break };
        if let Tm::Proj(of, _) = ts.get(t)
            && let Tm::Var(Ix(i)) = ts.get(of)
        {
            let place = |i: u32| binders.checked_sub(1 + i as usize);
            found.extend(i.checked_sub(over).and_then(place));
        } else {
            todo.extend(ts.children_under(t).iter().map(|it| (it.0, over + it.1)));
        }
    }
    found
}

#[expect(
    clippy::disallowed_methods,
    clippy::disallowed_fields,
    reason = "of a definition that heads a value in hand, or that such a definition's text names; the machine notes what it opens"
)]
impl Reader<'_, '_> {
    /// The text that `d` is defined by. A sealed constant has none of its own: its type, a subtype, names the definition that holds the body, and that one's is given.
    pub(in super::super) fn body_through_a_seal(&self, d: DefId) -> Option<TmId> {
        let it = self.g.def(d)?;
        if it.body != DefBody::Sealed {
            return it.body.term();
        }
        let Tm::SubTy(_, _, value) = self.ts.get(it.ty) else {
            return None;
        };
        match head(self.ts, value) {
            Tm::Def(holder, _) => self.g.def(holder)?.body.term(),
            _ => None,
        }
    }

    /// The body of a definition that is not sealed.
    pub(super) fn body_in_the_open(&self, d: DefId) -> Option<TmId> {
        self.g.def(d)?.body.term()
    }

    /// Whether the body is one of its parameters, all of them terms and given.
    pub(super) fn is_a_parameter(&self, d: DefId, given: usize) -> Option<bool> {
        let (mut t, mut binders) = (self.body_through_a_seal(d)?, 0);
        let sealed = self.g.def(d)?.body == DefBody::Sealed;
        loop {
            t = match self.ts.get(t) {
                Tm::Lam(_, it) => {
                    binders += 1;
                    it
                }
                Tm::LamP(_, it) if sealed && binders == 0 => it,
                Tm::The(_, it) => it,
                it => return Some(binders <= given && matches!(it, Tm::Var(_))),
            }
        }
    }

    pub(super) fn is_named(&self, d: DefId, so: impl Fn(&str) -> bool) -> bool {
        self.g.def(d).is_some_and(|it| so(&it.name))
    }

    /// Whether the type of `d`, as it is written, ends in a universe.
    pub(super) fn states_a_type(&self, d: DefId) -> bool {
        let mut ty = self.g.def(d).map(|it| self.ts.get(it.ty));
        while let Some(Tm::Pi(_, _, then) | Tm::SubTy(then, ..)) = ty {
            ty = Some(self.ts.get(then));
        }
        matches!(ty, Some(Tm::Type(_)))
    }

    /// Whether the body of the λ `f` is written as a type former, or as a call whose text leads to one within [`DEFINITIONS_DEEP`] definitions that are not sealed.
    pub(in super::super) fn is_written_as_a_statement(&mut self, f: Val) -> bool {
        let View::Lam(_, mut t) = self.m.view(f) else {
            return false;
        };
        let (held, mut through) = (self.m.scope_of(f).lv.held(), 0);
        loop {
            t = match self.m.node(t) {
                Node::Lam(Binder::Term, it) | Node::The(_, it) | Node::App(it, _) => it,
                Node::Def(d, _) if through < DEFINITIONS_DEEP && !self.m.is_sealed(d) => {
                    through += 1;
                    match self.m.body_text(d, held) {
                        Some(body) => body,
                        None => return false,
                    }
                }
                Node::Pi(..) | Node::RecTy(..) | Node::Ext(..) => return true,
                it => return matches!(it, Node::Data(..) | Node::Record(..)),
            }
        }
    }
}
