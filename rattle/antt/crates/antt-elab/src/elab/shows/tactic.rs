// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a tactic's words ask of the place where its call stands (spec §4.13).

use super::call_words::Written;
use super::error::{EResult, ElabError, refused};
use super::{Cx, Elab};
use crate::elab::shows::kcx::*;
use crate::matter::{DeclaredSyntax, cannot_infer};
use crate::report::Note;
use crate::tactic::At;
use antt_terms::syntax::TmId;

/// The elaborator at one place: what answers a tactic.
pub(crate) struct Here<'t, 'a> {
    // (private: nothing outside this module comes by the elaborator through a `Here`)
    el: &'t mut Elab<'a>,
    cx: &'t Cx,
    /// the variables that the terms shown through this handle show, and that the text cannot name at `cx`
    unnamed: std::cell::Cell<super::Few<super::NotInScope>>,
    /// those that may be shown computed
    printed: std::cell::Cell<super::Few<super::Printed>>,
}

/// `work` with a handle that shows terms at `cx`; and what they showed.
pub(super) fn showing_at<'a, T>(
    el: &mut Elab<'a>,
    cx: &Cx,
    work: impl FnOnce(&mut Here<'_, 'a>) -> T,
) -> (T, super::Few<super::NotInScope>, super::Few<super::Printed>) {
    let mut here = Here {
        el,
        cx,
        unnamed: Default::default(),
        printed: Default::default(),
    };
    let done = work(&mut here);
    (done, here.unnamed.take(), here.printed.take())
}

impl<'a> Here<'_, 'a> {
    fn has_shown(&self, more: super::Few<super::NotInScope>) {
        let mut unnamed = self.unnamed.take();
        unnamed.extend(more);
        self.unnamed.set(unnamed);
    }

    fn has_printed(&self, print: Option<super::Printed>) {
        let mut all = self.printed.take();
        print.into_iter().for_each(|print| all.push(print));
        self.printed.set(all);
    }
}

impl<'a> Elab<'a> {
    /// What holds something open, as a term and in words: the types and values of variables, then `goal`. Without `all`: the first of them.
    pub(super) fn open_in_sight(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        goal: Option<Val>,
        all: bool,
    ) -> Vec<(TmId, String)> {
        use antt_terms::syntax::{Ix, Tm as K};
        let (depth, ts) = (cx.k.lvl().0, self.terms());
        let no_term = |st: &Reader<'_, '_>, ty| ty == Val::NONE || st.is_a_binder_sort(ty);
        let read = |st: &mut Reader<'_, '_>, v| cx.k.quote(st, v);
        let (below, elaborated) = (cx.determined_below().0, cx.as_elaborated());
        let mut found = Vec::new();
        // (the innermost first, which as a rule is decided last)
        for l in (below..depth).rev() {
            let entry = cx.k.lookup(st, depth - 1 - l).expect("in scope");
            if no_term(st, entry.ty) {
                continue;
            }
            // (a `let` by its terms: read back, each value would hold all those before it)
            let written = elaborated[l as usize];
            let value = written.definition.unwrap_or_else(|| {
                let value = cx.k.eval(st, ts.add(K::Var(Ix(depth - 1 - l))));
                read(st, value)
            });
            let ty = (written.definition.and(written.ty)).unwrap_or_else(|| read(st, entry.ty));
            for (t, part) in [(value, "value"), (ty, "type")] {
                if self.holds_something_open(t) {
                    let name = crate::names::shown(&ts.name_str(entry.name)).into_owned();
                    found.push((t, format!("the {part} of `{name}`")));
                    if !all {
                        return found;
                    }
                }
            }
        }
        if found.is_empty() {
            cx.note_that_nothing_is_open();
        }
        let goal = goal.filter(|it| !no_term(st, *it)).map(|it| read(st, it));
        let goal = goal.filter(|it| self.holds_something_open(*it));
        found.extend(goal.map(|it| (it, "the goal".into())));
        found
    }

    /// The refusal of a call that is only ever checked, where nothing supplies a type.
    pub(super) fn tactic_needs_a_goal<T>(&self, call: Written<'_>) -> EResult<T> {
        let (code, name, shape) = self.tactic_of(call.tactic, call.shape);
        let n = shape.arity();
        // (An option ends its call. So in `search depth 7 L` the call is `search depth 7`, applied to `L`.)
        if !call.options.is_empty()
            && let Some(longest) = code.shapes().iter().find(|s| s.places.len() == s.arity())
            && n < longest.arity()
        {
            return refused(|| {
                ElabError::of(
                    call.at,
                    cannot_infer::Finding::TacticCallEndedByAnOptionHasNoGoal {
                        tactic: self.named_bare(&name, None),
                        options: (call.options.iter())
                            .map(|&(which, number)| cannot_infer::GivenOption {
                                word: DeclaredSyntax::of_an_option(&code.options()[which as usize]),
                                number,
                            })
                            .collect(),
                        took: n,
                        longest: DeclaredSyntax::of_a_shape(longest),
                    },
                )
            });
        }
        if n == 0 {
            return refused(|| {
                ElabError::of(
                    call.at,
                    cannot_infer::Finding::TacticWithNoArgumentHasNoGoal {
                        tactic: self.named_bare(&name, None),
                    },
                )
            });
        }
        let without_a_word = || (code.shapes().iter()).filter(|s| s.places.len() == s.arity());
        // (the one surprise of a tactic that can be called with fewer items)
        if let Some(shorter) = without_a_word()
            .filter(|s| s.arity() < n)
            .max_by_key(|s| s.arity())
        {
            return refused(|| {
                ElabError::of(
                    call.at,
                    cannot_infer::Finding::TacticThatCouldTakeFewerHasNoGoal {
                        tactic: self.named_bare(&name, None),
                        took: n,
                        shorter: DeclaredSyntax::of_a_shape(shorter),
                    },
                )
            });
        }
        // (it could have taken more, so it is not given too many)
        if without_a_word().any(|s| s.arity() > n) {
            return refused(|| {
                ElabError::of(
                    call.at,
                    cannot_infer::Finding::TacticThatCouldTakeMoreHasNoGoal {
                        tactic: self.named_bare(&name, None),
                        took: n,
                    },
                )
            });
        }
        refused(|| {
            ElabError::of(
                call.at,
                cannot_infer::Finding::TacticAtItsFullArityHasNoGoal {
                    tactic: self.named_bare(&name, None),
                    takes: n,
                },
            )
        })
    }
}

impl<'a> Here<'_, 'a> {
    pub(crate) fn written_names(
        &self,
        st: &mut Reader<'_, '_>,
    ) -> Vec<Option<std::sync::Arc<str>>> {
        self.cx
            .by_live_names(st, self.el, &[], self.cx.k.lvl().0, |scope, _| {
                (0..self.cx.k.lvl().0 as usize)
                    .map(|l| {
                        let b = scope.facts(l);
                        (scope.writable(l) && b.shadows.is_empty()).then_some(b.hint)
                    })
                    .collect()
            })
    }

    pub(crate) fn show_tm_with_texts(
        &self,
        st: &mut Reader<'_, '_>,
        t: (TmId, &super::WrittenHere),
        of: Option<&Val>,
        texts: antt_text::copy::Texts,
    ) -> Option<crate::message::Part> {
        (self.el).as_an_entry(|| self.el.show_tm_with_texts(self.cx, st, t, of, texts))
    }

    pub(crate) fn note_in_a_probe(&mut self, at: At, said: crate::message::Parts) {
        use crate::report::NoteKind;
        let mut whole = crate::message::Parts::default();
        (said.as_slice().iter()).for_each(|part| whole.push(part.with_whole_paths()));
        let (at, kind, message) = (at.0, NoteKind::Tactic, whole.into());
        self.el.note_once(Note { at, kind, message });
    }

    pub(crate) fn spelled(&self, of: &str, name: &str) -> String {
        let (seen, place) = (self.el.seen, self.el.place());
        let brought = match of == crate::session::PRIM_MODULE_NAME {
            true => !seen.another_is_meant(&place.blocks, name),
            false => seen.header_brings(name) && !super::own_item_named(seen, name),
        };
        match brought && !seen.means_something_of_the_declaration(&place, name) {
            true => name.into(),
            false => self.el.whole_name_said(&format!("{of}.{name}")),
        }
    }

    pub(crate) fn show_tm(&self, st: &mut Reader<'_, '_>, t: TmId) -> crate::message::Part {
        let (shown, unnamed, print) = self.el.shown_tm(self.cx, st, t);
        self.has_shown(unnamed);
        self.has_printed(Some(print));
        shown
    }

    pub(crate) fn what_the_text_writes(
        &self,
        st: &mut Reader<'_, '_>,
        t: TmId,
    ) -> super::WrittenHere {
        self.el.what_the_text_writes(self.cx, st, t)
    }

    pub(crate) fn show_an_entry_if_named(
        &self,
        st: &mut Reader<'_, '_>,
        t: TmId,
    ) -> Option<crate::message::Part> {
        (self.el).as_an_entry(|| self.show_tm_if_named(st, t, u32::MAX))
    }

    pub(crate) fn show_tm_if_named(
        &self,
        st: &mut Reader<'_, '_>,
        t: TmId,
        of: u32,
    ) -> Option<crate::message::Part> {
        let (shown, unnamed, _) = self.el.shown_tm(self.cx, st, t);
        let mut named = unnamed.iter().all(|v| v.level >= of);
        // (the scrutinee of an enclosing `elim`)
        super::derived::free_levels(self.el.terms(), t, self.cx.k.lvl().0, &mut |l| {
            named &= !self.cx.display.matched.has(Lvl(l))
        });
        // (left out at the end of a list's entry, it is not looked up: the entry stays a function of it)
        if let antt_terms::syntax::Tm::App(_, last) = self.el.terms().get(t)
            && let antt_terms::syntax::Tm::Var(i) = self.el.terms().get(last)
            && self.el.has_met_an_instance_binder()
        {
            let level = Lvl(self.cx.k.lvl().0 - 1 - i.0);
            named &= !self.el.instance_variables(self.cx).contains(&level)
                || self.written_names(st)[level.0 as usize].is_some();
        }
        named.then_some(shown)
    }

    pub(crate) fn shown_two(
        &self,
        st: &mut Reader<'_, '_>,
        first: &Val,
        second: &Val,
    ) -> [crate::matter::ShownTerm; 2] {
        Self::show_two_vals(self, st, first, second).map(|part| crate::matter::ShownTerm::of(&part))
    }

    pub(crate) fn show_two_vals(
        &self,
        st: &mut Reader<'_, '_>,
        first: &Val,
        second: &Val,
    ) -> [crate::message::Part; 2] {
        let both = (self.el).shown_together(self.cx, st, None, [first, second], false, false);
        both.map(|(shown, metas)| {
            self.has_shown(metas.not_in_scope);
            shown
        })
    }

    pub(crate) fn binder_named(&self, name: antt_terms::syntax::Name) -> crate::matter::NamedItem {
        (self.el).named_bare(&self.el.terms().name_str(name), None)
    }

    pub(crate) fn searched_in_vain(
        &mut self,
        st: &mut Reader<'_, '_>,
        (v, read_back): (&Val, TmId),
        shown: &crate::message::Part,
        at: At,
    ) {
        let (quoted, searched) = (shown.print(), (*v, read_back));
        (self.el).look_later_for_what_it_is_stuck_on(self.cx, st, at.0, &quoted, searched);
    }

    /// The beginning of the term `t`.
    pub(crate) fn begun_tm(
        &self,
        st: &mut Reader<'_, '_>,
        t: TmId,
        most: u32,
    ) -> crate::matter::ShownTerm {
        let _begun = self.printing_beginnings(crate::tactic::A_BEGINNING.max(10 * most as usize));
        self.shown_tm(st, t).clipped(most)
    }

    pub(crate) fn shown_tm(&self, st: &mut Reader<'_, '_>, t: TmId) -> crate::matter::ShownTerm {
        crate::matter::ShownTerm::of(&Self::show_tm(self, st, t))
    }

    pub(crate) fn printing_beginnings(&self, bytes: usize) -> super::Beginnings {
        self.el.printing_beginnings(bytes)
    }
}
