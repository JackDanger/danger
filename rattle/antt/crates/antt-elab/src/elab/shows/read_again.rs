// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads a printed type back, to find which of its implicit arguments have to be written (`antt_text::copy::Copier::asking`; spec §7.2).
//!
//! The print goes through the parser, the scope checker and the elaborator, in a small task of its own, as the type of a `let` at the place would.

use super::{Cx, Elab, LevelKind};
use crate::ast::{Ast, Head, Tm, TmRef};
pub(crate) use crate::elab::read_again::*;
use crate::elab::shows::kcx::*;
use antt_terms::syntax::TmId;

/// The steps that it may take to read a type or a value of a hover's context, and all of them for one declaration's hovers.
const AN_ENTRY: u64 = 4096;

const ALL_ENTRIES: u64 = 200_000;

impl Elab<'_> {
    pub(super) fn ambient_at(&self, cx: &Cx) -> Ambient {
        let aside = (cx.display.guest.as_ref()).is_some_and(|it| it.instances_aside);
        let barred = !self.barred_instances().is_empty();
        // (one that comes to be admitted may fit, so each is looked at)
        let missing = self
            .instances_here()
            .into_iter()
            .flat_map(|it| &it.not_admitted);
        let missing = !Vec::from_iter(missing.map(|it| self.head_name(*it))).is_empty();
        let global = |name: &TmRef| match self.ast.get(*name) {
            Tm::Head(Head::Global(g, passes)) => Some((*g, passes.clone())),
            _ => None,
        };
        let named: Option<Vec<_>> = self.names_in_scope().iter().map(global).collect();
        let variables = || self.instances_that_count(cx).iter().map(|l| l.0).collect();
        let named = named.filter(|_| !aside && !barred && !missing);
        let names = self.instances_here().map_or(&[][..], |it| &it.names);
        let mut all = self.instance_variables_hidden_or_not(cx).into_iter();
        Ambient {
            public: self.is_seen_outside(),
            are_all: !self.of_a_line
                && !self.look_ups.stopped_in_a_copy
                && self.patterns.is_empty()
                && names.iter().all(|it| global(it).is_some())
                && !all.any(|l| cx.display.hidden.has(l)),
            candidates: named.map(|named| (variables(), named)),
            instances: self.what_a_look_up_reads(),
            matched: cx.matched_levels(),
        }
    }
}

/// What is kept of a hover's place until the declaration ends, for [`Elab::around_a_hover`].
pub(super) struct AtAHover<'a> {
    /// [`Cx::identity`]
    context: (usize, super::Held),
    assumed: Vec<(TmId, u32)>,
    /// the symbols, which the body's beginning sets
    pub(super) symbols: super::LineSymbols,
    arena: (&'a Ast, Option<(usize, crate::scope::ModuleId)>),
    /// as [`Ambient`]'s
    matched: Vec<u32>,
    public: bool,
}

impl AtAHover<'_> {
    fn has_no_face(&self) -> bool {
        self.assumed.len() <= usize::from(!self.symbols.is_empty())
    }

    /// It stands under no `elim` and no face.
    pub(super) fn is_in_one_case(&self) -> bool {
        self.matched.is_empty() && self.has_no_face()
    }

    /// Equal for two places at which a print is read alike.
    pub(super) fn key(&self) -> (usize, u32, Vec<u32>, bool) {
        let (context, arena) = (self.context.0, self.arena.0.tree());
        (context, arena, self.matched.clone(), self.public)
    }
}

impl<'a> Elab<'a> {
    pub(super) fn at_a_hover(&self, cx: &Cx) -> AtAHover<'a> {
        AtAHover {
            context: cx.identity(),
            assumed: cx.assumed.clone(),
            symbols: self.body_symbols.borrow().clone(),
            arena: (self.ast, self.block_in_hand),
            matched: cx.matched_levels(),
            public: self.is_seen_outside(),
        }
    }

    /// The context `cx` of the hover's type `t`. It reads the entries that `t` names, the blocks' variables, the proofs and the instances. `None`: there are no steps left for that.
    pub(super) fn around_a_hover(
        &mut self,
        (cx, st): (&Cx, &mut Reader<'_, '_>),
        (there, shared): (&AtAHover<'a>, &Shared),
        t: TmId,
    ) -> Option<Around> {
        let here = (self.ast, self.block_in_hand);
        (self.ast, self.block_in_hand) = there.arena;
        // (which `where` functions were in scope is no longer known)
        let bound = |it: &TmRef| matches!(self.ast.get(*it), Tm::Head(Head::Where(_)));
        let bound = (self.instances_here()).is_some_and(|it| it.names.iter().any(bound));
        let Ambient {
            candidates,
            are_all,
            instances,
            ..
        } = self.ambient_at(cx);
        (self.ast, self.block_in_hand) = here;
        let ambient = Ambient {
            candidates: candidates.filter(|_| there.matched.is_empty() && !bound),
            are_all,
            public: there.public,
            instances,
            matched: there.matched.clone(),
        };
        self.around((cx, st), (there, shared), ambient, &[t])
    }

    /// The same of these types, with what the elaborator goes by there.
    pub(super) fn around(
        &self,
        (cx, st): (&Cx, &mut Reader<'_, '_>),
        (there, shared): (&AtAHover<'a>, &Shared),
        ambient: Ambient,
        types: &[TmId],
    ) -> Option<Around> {
        let left = st.steps_left();
        (shared.spent.get() < ALL_ENTRIES && left > 2 * ALL_ENTRIES).then_some(())?;
        let (ts, k, n) = (self.terms(), &cx.k, cx.lvl().0);
        let kinds = Vec::from_iter((0..n).rev().map(|i| kind_of(st, k.value(st, i))));
        let mut todo = Vec::from_iter((0..n).filter(|l| kinds[*l as usize] == LevelKind::Prf));
        todo.extend(ambient.candidates.iter().flat_map(|it| &it.0));
        let parameters = self.modules.params().min(n);
        todo.extend(0..parameters);
        for &t in types {
            super::derived::free_levels(ts, t, n, &mut |l| todo.push(l));
        }
        let (mut entries, mut met) = (vec![(None, None); n as usize], vec![false; n as usize]);
        while let Some(l) = todo.pop() {
            let cubical = matches!(kinds[l as usize], LevelKind::Dim | LevelKind::Cof);
            if cubical || std::mem::replace(&mut met[l as usize], true) {
                continue;
            }
            // (they lead every context of the declaration, and read alike where no face is assumed)
            let kept = (l < parameters && there.has_no_face())
                .then(|| shared.parameters.borrow().get(&l).copied());
            let entry = kept.flatten().unwrap_or_else(|| {
                let (began, ty) = (st.steps(), k.lookup(st, n - 1 - l).expect("in range").ty);
                let value = super::definition_in(st, k.env(), n, l);
                let mut read = |of, v| {
                    let t = super::read_back_to_show_in_steps(k, st, of, v, &[], AN_ENTRY)?;
                    let t = self.metas.zonk_to_show(ts, st, t);
                    let closed = !self.metas.holds_any_metavariable(ts, t);
                    super::moved_down(ts, closed.then_some(t)?, n - l)
                };
                let (ty, value) = (read(None, ty), value.map(|v| read(Some(ty), v)));
                shared.spent.update(|it| it + st.steps() - began);
                (ty.filter(|_| value != Some(None)), value.flatten())
            });
            (shared.parameters.borrow_mut()).extend(kept.map(|_| (l, entry)));
            (shared.spent.get() < ALL_ENTRIES).then_some(())?;
            for t in entry.0.into_iter().chain(entry.1) {
                super::derived::free_levels(ts, t, l, &mut |named| todo.push(named));
            }
            entries[l as usize] = entry;
        }
        Some(Around {
            kinds,
            assumed: there.assumed.clone(),
            entries,
            ambient,
        })
    }
}

/// Whether `t` is small enough, as a tree, to be read back or to stand in the context of a reading.
pub(super) fn is_small(ts: &antt_terms::syntax::Terms, t: TmId) -> bool {
    super::termmap::size_at_most(ts, t, 4096).is_some()
}
