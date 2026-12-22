// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A stuck call of a `where` function is shown by the function's name, where the text can write it.
//!
//! What is shown is read through such a function, so its call stands there as an eliminator. An application that is the function's body at some arguments, node for node, is shown as the
//! call at those.

use super::lift::WhereFn;
use super::seen::Seen;
use super::shown_calls::literal_of;
use super::{Cx, Elab, termmap};
pub(crate) use crate::elab::shown_helpers::*;
use antt_terms::syntax::{Name, Tm, TmId};
use std::rc::Rc;

/// How many nodes one body may have, and how many pairs of nodes one match may compare.
const MOST: u64 = 4_096;

impl Elab<'_> {
    /// [`Self::helpers_in_view`], for later prints of `shown`, terms of `cx`, if those may come to show an eliminator.
    pub(super) fn helpers_for(&self, cx: &Cx, shown: &[TmId]) -> Vec<Helper> {
        let mut wanted = false;
        if !self.where_names.is_empty() {
            let look = |_, it| match it {
                Tm::Def(d, _) => wanted = wanted || self.seen.is_a_memo(d),
                it => wanted |= matches!(it, Tm::Elim(..) | Tm::Meta(_)),
            };
            self.terms().for_each_reachable(shown, look);
        }
        match wanted {
            true => self.helpers_in_view(cx.lvl().0, &cx.reach().bound_with_no_entry()),
            false => Vec::new(),
        }
    }

    /// The functions that the text can write beneath `depth` binders, unless a variable hides them; the first declared first. `no_entry`: the names there that have no entry in the context.
    pub(super) fn wheres_in_view(&self, depth: u32, no_entry: &[Name]) -> Vec<Rc<WhereFn>> {
        let mut all = self.where_fns.in_order();
        all.retain(|f| {
            let hidden = (no_entry.iter()).any(|x| *self.terms().name_str(*x) == *f.name);
            f.shown_from.is_some_and(|from| from <= depth) && !hidden
        });
        all
    }

    /// [`Self::wheres_in_view`], those whose bodies may eliminate something. It takes no step.
    pub(super) fn helpers_in_view(&self, depth: u32, no_entry: &[Name]) -> Vec<Helper> {
        let shown = |f: Rc<WhereFn>| {
            let mut known = self.helpers_bodies.borrow_mut();
            let body = known.entry(f.lifted.meta);
            let (arguments, body) = (*body.or_insert_with(|| self.body_of(&f)))?;
            let told = super::determined::told_among_the_last(&f.determined, f.telescope.len());
            Some(Helper {
                name: f.name.clone(),
                telescope: super::telescope_in_hand(&f.telescope, &told),
                binders: (f.shown_from?, arguments),
                body,
            })
        };
        let all = self.wheres_in_view(depth, no_entry);
        all.into_iter().filter_map(shown).collect()
    }

    /// How many arguments the body of `f` binds, and [`Helper::body`].
    fn body_of(&self, f: &WhereFn) -> Option<(u32, TmId)> {
        let ts = self.terms();
        termmap::size_at_most(
            ts,
            self.metas.entry(f.lifted.meta).solution()?,
            MOST as usize,
        )?;
        let call = (f.lifted.spine).apply(ts, ts.add(Tm::Meta(f.lifted.meta)), f.shown_from?);
        let written = self.metas.zonk_to_show_what_the_kernel_shows(ts, call);
        (!self.metas.holds_any_metavariable(ts, written)).then_some(())?;
        let put_in = |s: &mut _| lets_put_in(self.seen, s, written);
        let (mut body, mut arguments) = (
            termmap::visiting_at_most(self.seen.stack(), 16 * MOST, put_in)?,
            0,
        );
        while let Tm::Lam(_, under) = ts.get(body) {
            (body, arguments) = (under, arguments + 1);
        }
        // (any definition passes here: to ask for its name would list a read, and the copier asks where it meets a call)
        antt_text::copy::eliminates(ts, body, |_, _| true).then_some((arguments, body))
    }
}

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
        Tm::Def(d, levels) if seen.numbered_by_antt(d) => {
            let levels = Vec::from_iter((0..levels.len()).map(|k| ts.level_arg(levels, k)));
            let body = termmap::at_levels(ts, s, seen.def_body_read(d)?.term()?, &levels);
            Some(lets_put_in(seen, s, body))
        }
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
