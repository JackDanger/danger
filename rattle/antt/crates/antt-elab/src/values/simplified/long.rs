// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where length decides: a wordy call yields to a brief unfolding, and a lengthy value to the call behind it.

use super::super::calls::{Asked, Head, Link, WrittenCalls, arguments};
use super::super::read::{At, Frame, How, Q, Reader, Unfolding, Whnf};
use super::fires::{Sort, waiting};
use super::texts::{NODES_LOOKED_AT, projected_parameters};
use antt_terms::quote::LEFT_OUT;
use antt_terms::syntax::{Fields, Ix, Terms, Tm, TmId};
use antt_text::readback::Stands;
use antt_values::{Tag, Val, View};

/// A call of this many words or more is long.
const LONG: usize = 5;
/// From so many cells on, the reader gets the call in place of the cells.
const LONG_LIST: usize = 64;
/// How many values a reading for length reads. The rest is left out.
const MEASURED: u32 = 256;
/// The same with the arguments that a text leaves out, which may be far larger.
const CHECKED: u32 = 1 << 14;

/// How many labels are printed for these fields: none for a tuple.
fn labels(ts: &Terms, fields: Fields) -> usize {
    let by_place = |k: usize| *ts.name_str(ts.field(fields, k).0) == *k.to_string();
    match fields.len() > 1 && (0..fields.len()).all(by_place) {
        true => 0,
        false => fields.len(),
    }
}

/// A rough word count of `t` (under `depth` binders) as printed, and whether an author could paste it here. Numerals and labels count one, projections and
/// omitted arguments nothing, though the latter must paste too. An unread part, a raw eliminator or a name out of reach spoils the paste. The branches of an
/// eliminator are counted only with `cases`.
pub(in super::super) fn words(
    (t, depth): (TmId, u32),
    calls: &WrittenCalls<'_>,
    cases: bool,
) -> (usize, bool) {
    let (ts, seen) = (calls.seen.terms(), calls.seen);
    let (mut count, mut pastes, mut todo) = (0, true, vec![(t, depth, true)]);
    while let Some((t, depth, shown)) = todo.pop() {
        let form = ts.get(t);
        let (left_out, parts) = match form {
            Tm::App(..) => {
                let (mut head, mut all) = (t, Vec::new());
                while let Tm::App(f, x) = ts.get(head) {
                    all.push((x, 0));
                    head = f;
                }
                all.reverse();
                if let (Tm::Elim(..), false) = (ts.get(head), cases) {
                    all.retain(|it| !matches!(ts.get(it.0), Tm::Lam(..)));
                }
                todo.push((head, depth, shown));
                (calls.left_out(ts.get(head)), all)
            }
            Tm::Con(c, _) => {
                let shape = (seen.data_read(c.data)).and_then(antt_text::copy::unary_shape);
                let (mut below, mut successors) = (t, 0);
                while let Tm::Con(it, all) = ts.get(below)
                    && shape.is_some_and(|shape| shape.1 == it.con)
                {
                    (below, successors) = (ts.arg(all, 0), successors + 1);
                }
                match ts.get(below) {
                    _ if shape.is_none() => (calls.left_out(form), ts.children_under(t)),
                    Tm::Con(..) => (0, Vec::new()),
                    // (successors that were not read to their end are taken for a numeral)
                    Tm::Meta(LEFT_OUT) => (1, vec![(below, 0)]),
                    _ => {
                        count += (successors - 1) * usize::from(shown);
                        (0, vec![(below, 0)])
                    }
                }
            }
            _ => (0, ts.children_under(t)),
        };
        count += match form {
            _ if !shown => 0,
            Tm::App(..) | Tm::Proj(..) => 0,
            Tm::Rec(all) | Tm::RecTy(all) => 1 + labels(ts, all),
            _ => 1,
        };
        pastes &= match form {
            Tm::Meta(it) => it != LEFT_OUT,
            Tm::Elim(..) => false,
            Tm::Var(Ix(i)) => !calls.is_out_of_scope(depth.wrapping_sub(1 + i)),
            Tm::Def(d, _) => seen.can_be_written_here(d),
            _ => true,
        };
        let written = |k| shown && left_out.checked_shr(k).unwrap_or(0) & 1 == 0;
        let parts = (0..).zip(parts);
        todo.extend(parts.map(|(k, (part, under))| (part, depth + under, written(k))));
    }
    (count, pastes)
}

impl Reader<'_, '_> {
    /// [`words`] of the computed form of `v`, as far as [`MEASURED`] values go. Without `checks` the arguments that a text leaves out are not read, and no label is
    /// asked whether the place can write it.
    fn measured(
        &mut self,
        q: Q,
        (v, at): (Val, &At<'_>),
        checks: bool,
        calls: &WrittenCalls<'_>,
    ) -> (usize, bool) {
        let asked = Asked {
            counting: Some((!checks).into()),
            room: if checks { CHECKED } else { MEASURED }.into(),
            ..Asked::default()
        };
        let how = How {
            eliminators_as_written: true,
            calls: Some(Stands::Inside),
            asked: Some(&asked),
            written_calls: Some(calls),
            ..Unfolding::Everything.into()
        };
        let t = self.quote_at_how(q, at, v, how);
        let (count, pastes) = words((t, q.lvl), calls, true);
        let hidden = checks && asked.counting.is_some_and(|it| it.get());
        (count, pastes && !hidden)
    }

    /// Whether the call, with its arguments computed, has `wanted` words or more. The arguments are read only as far as it takes to tell.
    fn has_words(&mut self, q: Q, call: &Link, wanted: usize, calls: &WrittenCalls<'_>) -> bool {
        let head = self.quote_def_ref(call.def, call.lv);
        let (left_out, mut count) = (calls.left_out(self.ts.get(head)), 1);
        for (k, frame) in call.frames().iter().enumerate() {
            count += match *frame {
                _ if count >= wanted => break,
                _ if left_out.checked_shr(k as u32).unwrap_or(0) & 1 == 1 => 0,
                Frame::App(x) => self.measured(q, (x, &call.spine.at(k)), false, calls).0,
                Frame::Proj(_) => 0,
                Frame::ExtApp(it) => self.m.parts(it).len(),
                Frame::Elim(_) => 1,
            };
        }
        count >= wanted
    }

    /// Follows last fields down from `v`: true if [`LONG_LIST`] constructors in a row have several fields.
    pub(super) fn is_a_long_list(&mut self, mut v: Val) -> bool {
        (0..LONG_LIST).all(|_| match self.m.view(v) {
            View::Con(_, fields) if fields.len() > 1 => {
                self.step();
                v = self.end_of(fields.get(fields.len() - 1)).v;
                true
            }
            _ => false,
        })
    }

    /// What is shown for `w`, which comes to a long list: the first call on the way that the place can name, or a later one that is much shorter.
    pub(super) fn maker_of_a_list(
        &mut self,
        q: Q,
        mut w: Whnf,
        measured: bool,
        calls: &WrittenCalls<'_>,
    ) -> Whnf {
        while let Some(link) = self.link(w) {
            if calls.seen.can_be_written_here(link.def) {
                return match measured {
                    true => w,
                    false => self.shortened(q, w, true, calls),
                };
            }
            w = self
                .later_form(&link, true, calls)
                .unwrap_or(Whnf { glued: false, ..w });
        }
        w
    }

    /// The next form in which a long call could be shown. A call by cases or a native one has none, unless it is on the way to a long list (`fires`). A definition that
    /// stands for something has its unfolding, unless more waits there; one that projects from an argument has its head form, if that argument comes to a record literal.
    fn later_form(&mut self, link: &Link, fires: bool, calls: &WrittenCalls<'_>) -> Option<Whnf> {
        let sort = self.sort_of_call(link, calls);
        if fires && (sort != Sort::StandsFor || !link.rest().is_empty()) {
            return self.gives_way((link, 0), calls).map(|it| it.0);
        }
        if !link.rest().is_empty()
            && let Some(past) = self.past_the_call(link)
        {
            return (self.hands_a_field_on(link, past, calls)).map(|_| past);
        }
        let next = Some(self.unfolding(link.whnf())).filter(|it| it.v != link.v)?;
        match (sort, self.link(next)) {
            (Sort::StandsFor, Some(it)) if waiting(&it) > waiting(link) => None,
            (Sort::StandsFor, _) => {
                let named = self.through_the_numbered(next.v);
                Some(if named == next.v {
                    next
                } else {
                    self.force(named)
                })
            }
            (Sort::Eliminates, Some(it)) if self.is_an_opened_function(&it, calls) => {
                self.past_the_call(&it)
            }
            (Sort::Eliminates, _) => {
                // (the price of looking at the body's text)
                self.m.meter.tick(NODES_LOOKED_AT as u64 / 8);
                let given = Vec::from_iter(arguments(link.frames()));
                let places = projected_parameters(self.ts, self.body_in_the_open(link.def)?);
                let end = self.end_of(link.v);
                let on_a_variable = matches!(self.stuck(end), None | Some((Head::Var(_), _)));
                (places.iter().filter_map(|&k| given.get(k)))
                    .any(|&x| on_a_variable && self.end_of(x).v.tag() == Tag::Rec)
                    .then_some(end)
            }
            _ => None,
        }
    }

    /// `w`; or, if that is a long call, the last later form that can be typed and is much shorter than the form taken before it: `s` words against at least
    /// `s + max(1, s / 3)`. `fires`: `w` comes to a long list, so only calls are taken.
    pub(super) fn shortened(
        &mut self,
        q: Q,
        mut w: Whnf,
        fires: bool,
        calls: &WrittenCalls<'_>,
    ) -> Whnf {
        let (Some(shortens), Some(call)) = (calls.shortens, self.link(w)) else {
            return w;
        };
        let end = self.end_of(w.v);
        if self.is_a_function(end.v) {
            return w;
        }
        // the words of the form that has been taken, if it is not the call
        let (mut later, mut taken) = (w, None);
        while let Some(link) = self.link(later).filter(|_| self.steps() <= q.until)
            && let Some(next) = self.later_form(&link, fires, calls)
            && (next.glued || !fires)
            && !matches!(self.stuck(next), Some((Head::Unstable(_), _)))
            && (later != w || taken.is_some() || self.has_words(q, &call, LONG, calls))
        {
            later = next;
            let at = At::Type(self.m.type_of(call.v));
            let (short, pastes) = self.measured(q, (later.v, &at), false, calls);
            let wanted = short + (short / 3).max(1);
            if pastes
                && taken.map_or_else(
                    || self.has_words(q, &call, wanted, calls),
                    |it| it >= wanted,
                )
                && self.measured(q, (later.v, &at), true, calls).1
            {
                shortens.set(true);
                (w, taken) = (later, Some(short));
            }
        }
        w
    }
}
