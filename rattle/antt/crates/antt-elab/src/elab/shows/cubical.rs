// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words on cubical terms and types (spec §4.3, §4.8).

use super::error::ElabError;
use super::{Cx, Elab};
use crate::ast::{Cof, Face, TmRef};
use crate::elab::shows::kcx::*;
use crate::matter::{ShownTerm, cannot_infer, kernel_rejected, type_mismatch};
use crate::span::Span;
use crate::token::TokIx;
use antt_terms::syntax::{DefId, Tm as K, TmId};

/// The branches of a cofibration relative to a context.
pub(crate) enum Branches {
    /// it already holds: no split
    Here,
    /// one kernel context per consistent clause of its normal form (none: it cannot hold)
    Split(Vec<(Clause, KCxt)>),
}

impl<'a> Elab<'a> {
    /// The kernel's formula for an elaborated cofibration term (for assuming it).
    pub(super) fn cof_val(&self, cx: &Cx, st: &mut Reader<'_, '_>, phi: TmId) -> Val {
        cx.k.cof(st, phi)
    }
}

/// `former` as a datum of a message.
pub(super) fn former_as_data(former: super::unify::Former) -> crate::matter::clauses::Former {
    use super::unify::Former;
    use crate::matter::clauses::Former as Data;
    match former {
        Former::Hcom => Data::Hcom,
        Former::Com => Data::Com,
        Former::System => Data::System,
        Former::Subtype => Data::Subtype,
        Former::ExtType => Data::ExtensionType,
        Former::Partial => Data::PartialElement,
    }
}

impl<'a> Elab<'a> {
    /// The branches of `φ` relative to the context.
    pub(crate) fn branches(&self, cx: &Cx, st: &mut Reader<'_, '_>, phi: Val) -> Branches {
        cx.k.split(st, phi).map_or(Branches::Here, Branches::Split)
    }

    /// `cx` with every symbol in `guard` assumed, or `None` when `guard` is empty. `cx` must assume nothing yet. A symbol that
    /// another of them entails (`docs/kernel/sealed.md`, "The symbol") is taken out of `guard`: it is no hypothesis of its own.
    pub(crate) fn under_symbols(
        &mut self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        guard: &mut Vec<DefId>,
    ) -> Option<Cx> {
        let psi = super::symbols(self.terms(), guard)?;
        *self.body_symbols.borrow_mut() = guard.iter().copied().collect();
        let phi = self.cof_val(cx, st, psi);
        match self.branches(cx, st, phi) {
            Branches::Split(mut one) if one.len() == 1 => {
                let (_, k) = one.pop().expect("one branch");
                let greatest = Vec::from_iter(st.m.greatest(k.held()));
                guard.retain(|d| greatest.contains(&st.m.symbol_id(d.0)));
                let psi = super::symbols(self.terms(), guard)
                    .expect("some symbol of the guard is entailed by no other");
                Some(cx.assuming(k, psi))
            }
            _ => unreachable!(
                "a conjunction of symbols is one clause, and where nothing is assumed nothing entails or refutes it"
            ),
        }
    }

    /// The located `ExtBoundaryScope` error for a face `f` of `(ī : 𝕀) → A [ … ]` whose formula
    /// (elaborated as `phi` under the dimensions) mentions something other than the bound `ī` and
    /// `0`/`1`: it names what was mentioned and the
    /// explicit spelling to use instead, written with the user's own dimensions, family and face.
    /// `a`: the family, as written and as elaborated under the dimensions. Where the text is
    /// another front end's, its words set into antt's spelling would be neither language: there
    /// the family is printed, and the face's value is left as `…`.
    #[cold]
    #[inline(never)]
    pub(super) fn face_not_closed(
        &mut self,
        cx2: &Cx,
        st: &mut Reader<'_, '_>,
        dims: &[TokIx],
        a: (TmRef, TmId),
        f: &Face,
        phi: TmId,
    ) -> ElabError {
        let shown = self.show_tm(cx2, st, phi);
        use kernel_rejected::{FaceOfAnExtensionType, Family, Finding};
        let family = match self.toks.minted {
            false => Family::AsWritten {
                text: self.quoted(a.0),
            },
            true => {
                let printed = self.show_tm(cx2, st, a.1);
                Family::AsPrinted {
                    term: ShownTerm::of(&printed),
                }
            }
        };
        let written = Box::new(FaceOfAnExtensionType {
            face: ShownTerm::of(&shown),
            dimensions: dims.iter().map(|d| self.named_at(*d)).collect(),
            family,
            body: self.quoted(f.body),
        });
        let finding = if cof_has_var(&f.cof) {
            Finding::FaceMentionsACofibrationVariable { written }
        } else {
            // the outer dimension's name (`phi` has any `∀` already eliminated, so what it mentions is what the face depends on)
            let arity = u32::try_from(dims.len()).expect("fits");
            let outer = outer_dim(self.terms(), phi, arity)
                .and_then(|ix| cx2.k.lookup(st, ix.0))
                .map(|b| self.terms().name_str(b.name).to_string());
            Finding::FaceMentionsAnOuterDimension {
                outer: outer.map(|outer| self.named_bare(&outer, None)),
                after_a_forall: cof_has_forall(&f.cof),
                written,
            }
        };
        ElabError::of(f.cof_span, finding)
    }

    /// What a `tcoe` moves, at `uspan`, has the type `u_ty`, and its line begins at `starts`. `e`: how the two differ; none: whether they do is not determined yet. (Out of line.)
    #[cold]
    #[inline(never)]
    pub(super) fn tcoe_begins_elsewhere(
        &self,
        cx: &Cx,
        st: &mut Reader<'_, '_>,
        e: Option<super::unify::UnifyError>,
        [u_ty, starts]: [Val; 2],
        uspan: Span,
    ) -> ElabError {
        let [(has, mut in_text_order), (wants, more)] =
            self.show_two_vals_metas(cx, st, &u_ty, &starts);
        in_text_order.extend(more);
        let why = match &e {
            Some(e) => self.because_and_whose(e, &in_text_order),
            None => self.whose(&in_text_order).into(),
        };
        let differs = e.is_some();
        let compared = (None, [u_ty, starts]);
        self.noting_what_has_holes(cx, st, &in_text_order, compared, why, |why| {
            let (actual, expected) = (ShownTerm::of(&has), ShownTerm::of(&wants));
            let refusal = match differs {
                true => why.finds(uspan, |reason| {
                    type_mismatch::Finding::TcoeBeginsElsewhere {
                        actual,
                        expected,
                        reason,
                    }
                }),
                false => why.finds(uspan, |reason| {
                    cannot_infer::Finding::TcoeMayBeginElsewhere {
                        actual,
                        expected,
                        reason,
                    }
                }),
            };
            refusal.with_sides(Some(wants.clone()), Some(has.clone()))
        })
    }
}

/// Whether a surface cofibration mentions a cofibration variable anywhere.
fn cof_has_var(c: &Cof) -> bool {
    c.any(|c| matches!(c, Cof::Var(_)))
}

/// Whether a surface cofibration contains a `∀`.
fn cof_has_forall(c: &Cof) -> bool {
    c.any(|c| matches!(c, Cof::Forall(..)))
}

/// The first interval variable of the cofibration term `phi` (under `n` binders) bound outside
/// them, as an index at `phi`'s depth.
fn outer_dim(ts: &antt_terms::syntax::Terms, phi: TmId, n: u32) -> Option<antt_terms::syntax::Ix> {
    use antt_terms::syntax::Ix;
    let mut todo = vec![phi];
    while let Some(phi) = todo.pop() {
        match ts.get(phi) {
            K::Var(Ix(i)) if i >= n => return Some(Ix(i)),
            K::CofEq(a, b) | K::CofAnd(a, b) | K::CofOr(a, b) => todo.extend([b, a]),
            _ => {}
        }
    }
    None
}

#[cfg(test)]
mod outer_dim_tests {
    use antt_terms::syntax::{Ix, Terms, Tm as K};

    /// The leftmost variable bound outside the `n` binders, through connectives in one another.
    #[test]
    fn the_first_outer_dimension_is_the_leftmost() {
        let ts = Terms::new();
        let v = |i| ts.add(K::Var(Ix(i)));
        let eq = |i, j| ts.add(K::CofEq(v(i), v(j)));
        // (0 = 1 ∧ 1 = 5) ∨ (4 = 0 ∧ 3 = 6), under two binders
        let left = ts.add(K::CofAnd(eq(0, 1), eq(1, 5)));
        let right = ts.add(K::CofAnd(eq(4, 0), eq(3, 6)));
        let phi = ts.add(K::CofOr(left, right));
        assert_eq!(super::outer_dim(&ts, phi, 2), Some(Ix(5)));
        assert_eq!(super::outer_dim(&ts, right, 2), Some(Ix(4)));
        assert_eq!(super::outer_dim(&ts, phi, 7), None);
    }
}
