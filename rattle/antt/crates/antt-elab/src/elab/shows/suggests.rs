// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Hints for a type mismatch, chosen by the head of each type ([`Elab::what_the_two_types_suggest`]). They move no verdict.

use super::error::Legend;
use super::seen::Seen;
use super::termmap::{Uncounted, alike_where_read};
use super::unify::UnifyError;
use super::{Cx, Elab, View, meta, view};
use crate::elab::shows::kcx::*;
use crate::matter::reason::{Clause, Kinds};
use crate::span::Span;
use antt_terms::level::Level;
use antt_terms::syntax::{ConRef, RecordId, SortRef, Terms, Tm, TmId};

/// The kind of a type, read from its head after everything that may unfold here has unfolded.
#[derive(Clone, Copy, PartialEq)]
enum Former {
    Function,
    Path,
    /// any other extension type
    Cube,
    Universe,
    Data(SortRef),
    Record(RecordId),
    Tuple,
}

/// What [`Elab::what_the_two_types_suggest`] finds.
pub(super) struct Suggested {
    pub hint: Legend,
    /// the two are of different kinds, so no definition that does not unfold is in the way
    pub apart: bool,
    /// the hint names `omega`, so the laws of the operations that it reads are left out of the other hints
    pub of_numbers: bool,
    /// for each of the two types: it is written as a call of a definition of the path type, such as `a ≡ b`
    pub an_equation: [bool; 2],
}

fn spine(ts: &Terms, mut t: TmId) -> (Tm, Vec<TmId>) {
    let mut args = Vec::new();
    loop {
        match ts.get(t) {
            Tm::App(f, a) => (t, _) = (f, args.push(a)),
            Tm::OutS(inner) => t = inner,
            head => break (head, args.into_iter().rev().collect()),
        }
    }
}

/// The type and the two ends of `t`, if it is a call of a definition that is the type of paths (`true`), or that type written out.
fn ends(seen: Seen<'_>, t: TmId) -> Option<(bool, [TmId; 3])> {
    let ts = seen.terms();
    match spine(ts, t) {
        (Tm::Def(d, _), args) => {
            let (body, &[ty, a, b]) = (seen.def_body_read(d)?.term()?, &args[..]) else {
                return None;
            };
            antt_text::copy::is_the_type_of_paths(ts, body).then_some((true, [ty, a, b]))
        }
        _ => (ts.ext_parts(t)).and_then(|(_, ty, faces)| {
            (ts.as_path_boundary(faces)).map(|(a, b)| (false, [ty, a, b]))
        }),
    }
}

fn is_called(seen: Seen<'_>, sort: SortRef, name: &str) -> bool {
    (seen.data_read(sort.data)).is_some_and(|it| *it.sorts[sort.sort as usize].name == *name)
}

/// Whether `t` is, under native `suc`s, a call of an operation that `omega` reads, or reads at a numeral's divisor.
fn is_arithmetic(seen: Seen<'_>, mut t: TmId) -> bool {
    let ts = seen.terms();
    while let Tm::Con(ConRef { data, .. }, fields) = ts.get(t)
        && let [field] = ts.arg_vec(fields)[..]
        && is_called(seen, SortRef { data, sort: 0 }, "Prim.Native.Nat.ℕ")
    {
        t = field;
    }
    matches!(spine(ts, t).0, Tm::Def(d, _) if seen.def_read(d).is_some_and(|it| {
        crate::report::omega_reads(it.name) || ["Prim.Native.Nat.◌/◌", "Prim.Native.Nat.◌%◌"].contains(&&**it.name)
    }))
}

impl Elab<'_> {
    /// The hint for a term at `at` that has the second of `types` where the first is expected. `printed`: the two as they are quoted, if both are.
    pub(super) fn what_the_two_types_suggest(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        types: [Val; 2],
        printed: Option<[TmId; 2]>,
        at: Span,
    ) -> Suggested {
        use Former::*;
        let [wants, has] = types.map(|ty| match view(st, ty) {
            View::Pi { dom, .. } => (!st.is_a_binder_sort(dom)).then_some(Function),
            View::Ext(node) if st.is_a_type_of_paths(node) => Some(Path),
            View::Ext(_) => Some(Cube),
            View::Type => Some(Universe),
            View::Data { sort, .. } => Some(Data(sort)),
            View::Record { id, .. } => Some(Record(id)),
            View::RecTy(_) | View::Labeled(_) => Some(Tuple),
            _ => None,
        });
        let ts = self.terms();
        let (ends, of_numbers) = self.seen.for_a_refusal_alone(|seen| {
            let ends = printed.map_or([None; 2], |both| both.map(|t| ends(seen, t)));
            let is = |former, name| matches!(former, Some(Data(s)) if is_called(seen, s, name));
            let order = |former| is(former, "Prim.Native.Nat.◌≤◌");
            let a_sum = |t: &TmId| is_arithmetic(seen, *t);
            let sums = |k: usize| ends[k].is_some_and(|(_, all)| all.iter().any(a_sum));
            let one_type =
                matches!(ends, [Some((_, [a, ..])), Some((_, [b, ..]))] if self.of_one_head(a, b));
            let of_numbers = printed.filter(|[goal, _]| {
                let mut open = false;
                super::derived::free_levels(ts, *goal, cx.k.lvl().0, &mut |_| open = true);
                self.metas.undetermined_in(ts, *goal, true).is_none()
                    && !matches!(has, Some(Function | Universe))
                    && (order(wants)
                        || is(wants, "Prim.⊥") && (order(has) || sums(1))
                        // (a closed equation that is refused is false, or waits for a definition)
                        || open && wants == Some(Path) && (sums(0) || sums(1) && one_type))
            });
            let of_numbers = of_numbers.map(|_| Kinds::AFactAboutNumbers {
                an_equation_for_none: has == Some(Path) && has != wants,
            });
            (ends, of_numbers)
        });
        let extension = |it| matches!(it, Path | Cube);
        let apart = (wants.zip(has))
            .filter(|&(wants, has)| wants != has && !(extension(wants) && extension(has)));
        let names_omega = of_numbers.is_some();
        let is_id = |sort| self.seen.prim().is_some_and(|prim| prim.id == sort);
        let kinds = of_numbers.or(match apart {
            Some((Function, _)) => Some(Kinds::NoFunctionForAFunction),
            Some((_, Function)) => Some(Kinds::AFunctionForNone),
            Some((Path, Data(s)) | (Data(s), Path)) if is_id(s) => Some(Kinds::APathAndAnId),
            Some((Path, _)) => Some(Kinds::NoProofForAnEquation),
            Some((_, Path)) => Some(Kinds::AProofOfAnEquationForNone),
            _ => None,
        });
        let earlier = || self.decided_earlier(st, types[0], printed?, wants == Some(Path), at);
        let said = kinds.map(|kinds| Clause::OfTheseKinds { kinds });
        let in_an_index = || {
            let kinds = Kinds::ArithmeticInAnIndex;
            (self.differ_at_arithmetic_in_an_index(printed?, cx.k.lvl().0))
                .then_some(Clause::OfTheseKinds { kinds })
        };
        Suggested {
            hint: (said.or_else(earlier).or_else(in_an_index))
                .map_or_else(Legend::default, |said| Legend::of(said, Vec::new())),
            apart: apart.is_some(),
            of_numbers: names_omega,
            an_equation: ends.map(|ends| ends.is_some_and(|(named, _)| named)),
        }
    }

    /// Whether [`Kinds::ArithmeticInAnIndex`] holds of the two types, terms over `depth` variables.
    fn differ_at_arithmetic_in_an_index(&self, printed: [TmId; 2], depth: u32) -> bool {
        let (ts, mut free) = (self.terms(), Uncounted::in_a_task(self.seen.stack()));
        let [(Tm::DataTy(s, _), wants), (Tm::DataTy(t, _), has)] = printed.map(|t| spine(ts, t))
        else {
            return false;
        };
        let apart =
            (wants.iter().zip(&has)).position(|(x, y)| !alike_where_read(ts, &mut free, *x, *y));
        self.seen.for_a_refusal_alone(|seen| {
            let stuck = |index: TmId| {
                let mut open = false;
                super::derived::free_levels(ts, index, depth, &mut |_| open = true);
                open && is_arithmetic(seen, index)
            };
            apart.zip(seen.data_read(s.data)).is_some_and(|(k, data)| {
                s == t
                    && k >= data.nparams()
                    && !data.sorts[s.sort as usize].name.starts_with("Prim.")
                    && (stuck(wants[k]) || stuck(has[k]))
            })
        })
    }

    /// If the two types, `printed`, are one data type or record at two universe levels that differ, and no argument shows a difference: the reason, which conversion does not give.
    pub(super) fn levels_apart(&self, printed: [TmId; 2]) -> Option<UnifyError> {
        let (ts, mut free) = (self.terms(), Uncounted::in_a_task(self.seen.stack()));
        let [(one, wants), (other, has)] = printed.map(|t| spine(ts, t));
        let (k, l) = match (one, other) {
            (Tm::DataTy(s, k), Tm::DataTy(t, l)) if s == t => (k, l),
            (Tm::RecordTy(r, k), Tm::RecordTy(s, l)) if r == s => (k, l),
            _ => return None,
        };
        let level = |of, i| (self.metas).zonk_level(&ts.get_level(ts.level_arg_id(of, i)));
        let settled = |l: &Level| (l.summands().1.iter()).all(|it| !self.metas.is_level_meta(it.0));
        let (lhs, rhs) = (0..k.len())
            .map(|i| (level(k, i), level(l, i)))
            .find(|(x, y)| x != y && settled(x) && settled(y))?;
        let open = |t| self.metas.first_undetermined_in(ts, t, true).is_some();
        (wants.iter().zip(&has))
            .all(|(&x, &y)| alike_where_read(ts, &mut free, x, y) || open(x) || open(y))
            .then_some(UnifyError::LevelUnsolvable { lhs, rhs })
    }

    /// If the two types, `printed`, have one head, and their first unlike argument is in `expected` an implicit argument that a text before `at` has decided: that text may hold the slip.
    fn decided_earlier(
        &self,
        st: &mut Reader<'_, '_>,
        expected: Val,
        printed: [TmId; 2],
        of_a_path: bool,
        at: Span,
    ) -> Option<Clause> {
        let (ts, mut free) = (self.terms(), Uncounted::in_a_task(self.seen.stack()));
        let [(_, wants), (_, has)] = printed.map(|t| spine(ts, t));
        if !self.of_one_head(printed[0], printed[1]) || wants.len() != has.len() {
            return None;
        }
        let mut alike = |x, y| alike_where_read(ts, &mut free, x, y);
        let k = (wants.iter().zip(&has)).position(|(x, y)| !alike(*x, *y))?;
        // (two calls of one function differ further in, so the term is nearly right; `of_one_head` says yes of two variables too, and those are let through)
        match (spine(ts, wants[k]).0, spine(ts, has[k]).0) {
            (Tm::Var(i), Tm::Var(j)) if i != j => {}
            _ if self.of_one_head(wants[k], has[k]) => return None,
            _ => {}
        }
        let k = k as u32;
        let expected = st.force(expected).v;
        let argument = match st.m.view(expected) {
            Form::Data(.., args) | Form::Record(.., args) => args.iter().nth(k as usize)?,
            Form::Call(.., args) | Form::Rigid(.., args) => args.iter().nth(k as usize)?,
            _ => return None,
        };
        let argument = st.force(argument).v;
        let m = st.meta_at_the_head(argument)?;
        let entry = self.metas.entry(m);
        let there = entry.solved_at.filter(|by| by.end <= at.start)?;
        let by = self.written_briefly(there);
        (matches!(entry.origin, meta::Origin::Implicit { .. }) && !by.is_empty()).then(|| {
            Clause::DecidedEarlier {
                implicit: self.described_as_data(m),
                by: self.quoted_as_kept(&by),
                an_end: of_a_path && k as usize + 2 >= wants.len(),
                whole: self
                    .of_a_block(there)
                    .map(|it| self.quoted_as_kept(&self.whole_name_said(it))),
            }
        })
    }

    /// The whole name of the constructor that heads the text there by its bare name, if its type takes parameters of a block around.
    fn of_a_block(&self, at: Span) -> Option<&str> {
        use crate::ast::{Head, Tm as A};
        let here = |k: &u32| self.span(crate::ast::TmRef(*k)) == at;
        let mut node = crate::ast::TmRef((0..self.ast.terms().count() as u32).find(here)?);
        while let A::App(f, _) = self.ast.get(node) {
            node = *f;
        }
        let A::Head(Head::Con(all)) = self.ast.get(node) else {
            return None;
        };
        let row = self.seen.row(*all.first()?);
        let bare = !self.written_at(self.span(node)).contains('.');
        (bare && self.module_prefix_of(&row)?.1 > 0).then(|| self.whole_name_of(row.kernel))?
    }
}
