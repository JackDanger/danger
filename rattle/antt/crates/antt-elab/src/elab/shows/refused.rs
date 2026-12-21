// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where conversion answered "different". A type mismatch shows its two types, and what they compute to. Where one of them cannot be computed within the display's steps, or the two
//! texts agree as far as they are printed, that tells nothing, so the two are compared once more, down to the pair at which they part. The same finds a definition with holes that a refusal turns on.

use super::{Cx, Elab};
pub(crate) use crate::elab::refused::*;
use crate::elab::shows::kcx::*;
use crate::session::NATIVE_MODULE_PREFIX;
use crate::values::refused::SHORT;
use antt_terms::globals::ItemRef;
use antt_terms::syntax::{Tm, TmId};
use antt_terms::trace::Read;

/// The most bytes of a side that is shown.
const READABLE: usize = 400;

/// The most steps in which a side is computed.
const STEPS: u64 = 200_000;

impl Elab<'_> {
    /// Walks `actual` and `expected` down to the pair at which they part (`values/refused.rs`); while something is open, to a short pair on the way.
    /// `types`: the expected and the found type as the refusal prints them. `None` if it says nothing of where they differ, or what it
    /// says cannot be printed in the refusal's terms.
    pub(crate) fn point_at_the_refusal(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        actual: Val,
        expected: Val,
        types: &[String; 2],
    ) -> Option<Option<Pointed>> {
        let (both, natives) = ([actual, expected], self.metas.natives().ops);
        match self.pointed(cx, st, both, types, natives)? {
            Ok(it) => Some(it),
            Err(()) => self.pointed(cx, st, both, types, &[])?.ok(),
        }
    }

    /// `natives`: the operations of which two calls around the pair may be shown in its place. `Err`: there are two such calls, and they cannot be shown.
    fn pointed(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        both: [Val; 2],
        types: &[String; 2],
        natives: &[antt_terms::syntax::DefId],
    ) -> Option<Result<Option<Pointed>, ()>> {
        let types_here = both.map(|v| st.solved(v));
        let (depth, whole) = (
            cx.k.lvl().0,
            crate::values::refused::Pair::new(Val::NONE, types_here),
        );
        let (pair, parted, [beneath_two_that_wait, for_good]) = match self.metas.anything_open() {
            true => {
                let it =
                    st.in_a_share(|st| st.a_short_part(depth, whole, (READABLE / 8, true)))??;
                (it.clone(), it.sides, [false; 2])
            }
            false => st.in_a_share(|st| st.refused_at(depth, types_here, natives))??,
        };
        let around = pair.sides != parted;
        if pair.in_the_cube {
            return Some(Ok(None));
        }
        let (mut under, [a, b]) = (cx.clone(), pair.sides);
        let bound = st.bound_on_the_way(&pair);
        for &(name, ty) in &bound {
            let name = st.name(name);
            under = under.bind_unwritten(st, name, ty);
        }
        // (beside two long types a side that no author writes is computed as far as it goes, and a long one if that shortens it)
        let long = crate::report::are_long(types);
        let sides = [a, b].map(|v| {
            if !long {
                return v;
            }
            let q = Q::new(under.k.lvl().0);
            let read = st.quote_as_a_graph(
                q.until(st.steps() + STEPS / 16),
                v,
                Unfolding::Nothing.into(),
            );
            let size = |t, most| super::termmap::size_at_most(self.terms(), t, most);
            let (written, most) = (self.could_be_written(read), STEPS as usize);
            let computed = |st: &mut Reader<'_, '_>| {
                let t = st.quote_in(q, v, Unfolding::Everything);
                let less = size(t, size(read, most).unwrap_or(most)).is_some();
                (less || !written).then(|| under.k.eval(st, t))
            };
            let wanted = !(written && size(read, SHORT).is_some());
            (wanted
                .then(|| st.broken_off_at(st.steps() + STEPS, computed))
                .flatten()
                .flatten())
            .unwrap_or(v)
        });
        let bound = Vec::from_iter(bound.iter().map(|it| it.1));
        let (mut beneath, mut beneath_said) = (String::new(), String::new());
        let mut unnamed = Vec::new();
        let shown = (!beneath_two_that_wait).then(|| {
            // (the binders' types are printed with the pair, by one assignment of names: a binder declared without a name gets one only once a print shows it)
            let ([(found, of_found), (wanted, of_wanted)], their_types) =
                self.shown_together_with(&under, st, [&sides[0], &sides[1]], &bound);
            if let Some((_, names)) = of_found.printed.first() {
                let given = &names.names[cx.k.lvl().0 as usize..];
                let shows = |of: &super::ShownMetas| {
                    (of.not_in_scope.iter()).any(|shown| given.contains(&shown.name))
                };
                // (where neither half shows one of the binders nothing is said: the pair can be pasted as it stands)
                if shows(&of_found) || shows(&of_wanted) {
                    // (one declared without a name, which no print shows, has none; one whose name is a reserved word is written as a text writes it, `«in»`)
                    let bare: Vec<std::borrow::Cow<'_, str>> = (given.iter())
                        .map(|name| match &**name {
                            "‹hidden›" => "_".into(),
                            name => crate::names::written(name),
                        })
                        .collect();
                    // Each type as the sentence spells a term, not by its plain print, which shows a stuck call as a raw eliminator. `None`: a type that
                    // cannot be pasted, being not written out, cut, or holding a mark or a definition that no text can name. Then the names alone,
                    // which a `λ` takes too.
                    // (`to_paste`: nor a variable of the place's own context that the text does not name there: `(x : M)` cannot be pasted where the clause passes
                    // `M` over. The sentence keeps such a type, which tells its reader what `x` is.)
                    let typed = |to_paste: bool| -> Option<Vec<String>> {
                        (bare.iter().zip(&their_types))
                            .map(|(name, shown)| {
                                let (t, ty) = shown.as_ref()?;
                                if to_paste
                                    && (names.not_in_scope_in(ty, &|_| None, &|_| None).iter())
                                        .any(|shown| !given.contains(&shown.name))
                                {
                                    return None;
                                }
                                let ty = crate::message::antt_syntax::part(ty);
                                // (every mark that a print can hold: for a name that the place cannot write, `‹private …›`; on a name, `x@1`, `_@0`)
                                let on_names = crate::report::marks_in(&ty);
                                let whole = !ty.contains(antt_text::print::CUT_MARKER)
                                    && !ty.contains('‹')
                                    && !on_names.hidden
                                    && !on_names.field;
                                (whole && self.names_what_a_text_can(*t))
                                    .then(|| format!("({name} : {ty})"))
                            })
                            .collect()
                    };
                    let joined = |typed: Option<Vec<String>>| match typed {
                        Some(typed) => typed.join(" "),
                        None => bare.join(" "),
                    };
                    beneath = joined(typed(true));
                    beneath_said = match joined(typed(false)) {
                        said if said.len() <= READABLE => said,
                        _ => bare.join(" "),
                    };
                }
            }
            unnamed = ([&of_wanted, &of_found].into_iter())
                .flat_map(|of| of.not_in_scope.iter())
                .filter(|shown| shown.level < cx.k.lvl().0)
                .map(|shown| shown.name.clone())
                .collect();
            let texts = [&wanted, &found].map(|half| half.print().into_text());
            // (not the two types over again; and two that read alike tell nothing)
            let new = texts[0] != texts[1] && texts != *types;
            // (beside two long types also the beginnings of a long pair tell something, if they differ)
            let begins = |text: &String| crate::message::antt_syntax::clipped(text, READABLE / 2);
            let short = texts.iter().all(|text| text.len() <= READABLE)
                || long && !around && begins(&texts[0]) != begins(&texts[1]);
            // (asked of the terms that were printed, not of their texts)
            let written = || {
                [&of_found, &of_wanted].iter().all(|shown| {
                    !shown.printed.is_empty()
                        && shown.printed.iter().all(|(t, _)| self.holds_only(*t, long))
                })
            };
            let clipped = |half: crate::message::Part, text: &String| match text.len() > READABLE {
                true => half.clipped(READABLE as u32),
                false => half,
            };
            (new && short && written())
                .then(|| (clipped(wanted, &texts[0]), clipped(found, &texts[1])))
        });
        if around && matches!(shown, None | Some(None)) {
            return Some(Err(()));
        }
        let mut stuck_on = Vec::new();
        for v in parted.into_iter().rev() {
            if let Some(d) = self.stuck_on(&under, st, v)
                && let Some(def) = self.def_read(d)
            {
                // (a native operation unfolds nowhere: that it does not unfold here is no part of any mend)
                if def.name.starts_with(NATIVE_MODULE_PREFIX) {
                    continue;
                }
                let name = self.said_in(&under, def.name).to_string();
                if !stuck_on.contains(&name) {
                    stuck_on.push(name);
                }
            }
        }
        // (what was solved on the way here may have gone by a definition that did not unfold)
        self.note_reads(st);
        let met = |it: &Read| matches!(it.item(), ItemRef::Def(d) if self.is_shut(cx, d));
        let for_good = for_good && !st.reads().reads.iter().any(met);
        let pair = shown.flatten();
        if pair.is_none() {
            beneath.clear();
            beneath_said.clear();
            unnamed.clear();
        }
        let tells = pair.is_some() || !stuck_on.is_empty();
        Some(Ok(tells.then_some(Pointed {
            pair,
            beneath,
            beneath_said,
            unnamed,
            stuck_on,
            for_good,
        })))
    }

    /// The constants that the two sides of a failed comparison are stuck on at their heads on the way to where they differ: at each judgment that does not hold, from `sides` at
    /// `ty` (`None`: two types) down to the one at which the kernel's conversion answers "different". So of `suc (g m)` against `suc m`, with `g m = unW (wr m)`, it is `unW`; so too of
    /// `suc (g m)` against `suc (g n)`, where the last judgment is `m` against `n`, on the way to which `unW (wr m)` stands against `unW (wr n)`: those might be equal if `unW`
    /// computed. Of `suc (unW (wr m))` against `zero` it is nothing, since those differ whatever `unW` computes to.
    ///
    /// It goes by the first judgment that does not hold, in conversion's order. `depth`: of the context in which they were compared.
    pub(crate) fn assumed_where_they_differ(
        &self,
        depth: Lvl,
        st: &mut Reader<'_, '_>,
        ty: Option<Val>,
        [a, b]: [Val; 2],
    ) -> Vec<antt_terms::syntax::DefId> {
        let [ty, a, b] = [ty.unwrap_or(Val::NONE), a, b].map(|v| st.solved(v));
        let first = crate::values::refused::Pair::new(ty, [a, b]);
        (st.in_a_share(|st| st.assumed_where_they_differ(depth.0, first))).unwrap_or_default()
    }

    /// The refusal of `t` at `ty`, or as a type, by the kernel's rules.
    pub(crate) fn denied(
        &self,
        st: &mut Reader<'_, '_>,
        k: &KCxt,
        t: TmId,
        ty: Option<Val>,
    ) -> super::Denied {
        let ts = self.terms();
        let t = self.metas.zonk_to_show_what_the_kernel_shows(ts, t);
        let levels = self.metas.level_names(&self.level_names);
        let closed = super::meta::a_metavariable_in(ts, t).is_none();
        let worded = || st.in_a_share(|st| k.denied(st, &levels, t, ty));
        let plain = || {
            antt_terms::Error::new(
                antt_terms::ErrorKind::TypeMismatch,
                "the kernel's rules refuse this term, and antt could not say why",
            )
        };
        (closed.then(worded).flatten().flatten())
            .unwrap_or_else(plain)
            .into()
    }

    /// Whether `d` is sealed and does not unfold in `cx`, though a line might open it, be it by another definition's name. A native operation unfolds nowhere.
    fn is_shut(&self, cx: &Cx, d: antt_terms::syntax::DefId) -> bool {
        let holds = |s| cx.k.theory().holds(s);
        let native = |d| {
            self.def_read(d)
                .is_some_and(|it| it.name.starts_with(NATIVE_MODULE_PREFIX))
        };
        (self.seen.row_of_kernel(&[super::KernelRef::Sealed(d)])).is_some()
            && !self.guard_of(d).into_iter().all(holds)
            && !native(d)
    }

    /// Whether `t` holds no raw eliminator, and no definition but such as a text can name.
    fn could_be_written(&self, t: TmId) -> bool {
        self.holds_only(t, false)
    }

    /// Whether `t` holds no definition but such as a text can name. (A raw eliminator may stand in it: a print shows it as the call that was read, or in
    /// a form that reads back.)
    fn names_what_a_text_can(&self, t: TmId) -> bool {
        self.holds_only(t, true)
    }

    /// Whether every definition in `t` is one that a text can name: a case that antt lifted out of a function, or what a form made, has no row in the
    /// table of names. `eliminators`: whether a raw eliminator may stand in it.
    ///
    /// A twin has no row either, and is asked after by its `abbrev`: a print writes it by that name or, where that gives no text, as its body. The
    /// body needs no look: only a plain shorthand gets a twin, which holds no eliminator, and no definition without a row but a twin.
    fn holds_only(&self, t: TmId, eliminators: bool) -> bool {
        let (ts, mut fine) = (self.terms(), true);
        // (uncounted: each node of a term that has just been read back is looked at once)
        ts.for_each_reachable(&[t], |_, node| {
            fine = fine
                && match node {
                    Tm::Elim(..) => eliminators,
                    Tm::Def(d, _) => {
                        use super::KernelRef::{Def, Field, Sealed};
                        let d = self.seen.whose_twin(d).unwrap_or(d);
                        (self.seen.row_of_kernel(&[Def(d), Sealed(d), Field(d)])).is_some()
                    }
                    _ => true,
                };
        });
        fine
    }
}
