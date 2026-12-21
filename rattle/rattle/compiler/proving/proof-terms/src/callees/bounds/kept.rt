// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl that meets a `for<'a>` bound needs its own bounds at each `'a`. Most of them don't mention it, so
//! their proof at `'static` serves.

use super::sharing::{is_identical_need, ranked_at};
use super::{Called, Need};
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::higher_ranked::{Ranked, are_ranked_alike};
use crate::callees::pointer_methods::as_closure;
use crate::callees::relaxed::Span;
use crate::terms::expr::{Expr, count};
use types::HeadRef;

/// A proof of the bounds of an impl's method, at `'static`.
#[derive(Clone, Drop)]
pub(crate) struct Kept<'a> {
    /// The logic's `Kept`.
    pub(super) proof: Expr<'a>,
    pub(super) method: Called<'a>,
    pub(super) span: Span<'a>,
}

impl<'a> Builder<'a> {
    /// Of that method's needs at other lifetimes, each that is the same, by its position and with its proof.
    pub(super) fn shown_by_kept(
        &mut self,
        kept: &Kept<'a>,
        needs: &[(Need<'a>, Span<'a>, u32)],
        ranked: &[Option<Ranked<'a>>],
    ) -> Result<Vec<(usize, Expr<'a>)>, Unsupported> {
        let kept_needs = self.needs_and_spans(&kept.method, kept.span)?;
        let kept_ranked = self.ranked_needs(&kept.method)?;

        let (x, mut shown) = (self.exprs, Vec::new());
        for (position, (need, span, _)) in needs.iter().enumerate() {
            if let Some((other, longer, _)) = kept_needs.get(position)
                && is_method_of_impl(need)
                && is_identical_need(need, other)
                && are_ranked_alike(
                    &ranked_at(ranked, position),
                    &ranked_at(&kept_ranked, position),
                )
                && let Some(lasts) = self.ends_in_time(*span, *longer)
            {
                let index = x.number(count(position));
                let evidence = x.call("from_kept", &[kept.proof, index, self.identity(), lasts]);
                shown.push((position, self.by_evidence(evidence)));
            }
        }
        Ok(shown)
    }

    /// The logic's `EndsInTime`, if a span is the other one, cut short.
    fn ends_in_time(&self, span: Span<'a>, longer: Span<'a>) -> Option<Expr<'a>> {
        let (x, mut outer) = (self.exprs, Vec::new());
        let (mut rest, whole) = match (span, longer) {
            (Span::TheCall, Span::TheCall) => return Some(x.the("is-shorter")),
            (Span::Throughout(rest), Span::Throughout(whole)) => (rest, whole),
            _ => return None,
        };
        while rest != whole {
            let parts = x.split(rest, "cut_short_by")?;
            outer.push(parts);
            rest = parts.1;
        }

        let mut proof = x.call("within_itself", &[whole]);
        while let Some((picked, inner)) = outer.pop() {
            proof = x.call("ends_with_span", &[picked, inner, proof]);
        }
        Some(proof)
    }
}

/// Its witness then says all about its constraint, as a pointer's doesn't.
pub(super) fn is_method_of_impl(need: &Need<'_>) -> bool {
    match need {
        Need::Method(witness, _) | Need::GenericMethod(witness, _) =>
            matches!(witness.named, HeadRef::Impl(_)) && as_closure(witness).is_none(),
        _ => false,
    }
}
