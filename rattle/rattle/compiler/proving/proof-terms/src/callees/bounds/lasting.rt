// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shows that a lifetime lasts as long as a bound has to hold.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::relaxed::{OwnLifetime, Span};
use crate::terms::expr::{Expr, Node};

impl<'a> Builder<'a> {
    /// Whether a need that holds this long has no relaxation, so that a rule need not read one off it.
    pub(crate) fn is_as_stated(&self, span: Span<'a>) -> bool {
        self.reused.is_in_call && span == Span::TheCall && self.calling.described.arguments == 0
    }

    pub(crate) fn show_lasts(
        &mut self,
        lifetime: Expr<'a>,
        span: Span<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        Ok(match (x.node(lifetime), span) {
            _ if lifetime == x.list(&[]) && self.is_as_stated(span) => x.library("lasts_forever"),
            _ if lifetime == x.list(&[]) => x.call("lasts_always", &[x.refl()]),
            (_, Span::Throughout(shorter)) => x.call(
                "relaxed_lasts",
                &[x.refl(), self.span_bound(shorter, lifetime)?],
            ),
            _ if let Some(OwnLifetime::WithKey(key)) = self.as_own_lifetime(lifetime) => {
                let lasts = x.call(
                    "region_lasts",
                    &[x.the("entry"), x.number(key.saturating_sub(1))],
                );
                x.call("outlasts_bounds", &[x.refl(), x.refl(), lasts])
            }
            // Inside an opened `dyn`, the bounds hold only until the function returns.
            _ if lifetime == self.bounds_lifetime() && self.openings.current().is_some() => {
                let lasts = x.call("generics_last", &[x.the("entry")]);
                x.call("outlasts_bounds", &[x.refl(), x.refl(), lasts])
            }
            _ if lifetime == self.bounds_lifetime() => x.call(
                "outlasts_bounds",
                &[x.refl(), x.refl(), x.call("within_itself", &[lifetime])],
            ),
            (Node::Apply(_, position), _) => {
                self.check_not_dangling(self.region_in_call(lifetime))?;
                if self.is_as_stated(span) {
                    self.lasts_the_call(lifetime)
                } else {
                    x.call(
                        "lasts_now",
                        &[x.refl(), x.refl(), x.apply(x.the("lasts"), &[position])],
                    )
                }
            }
            _ if self.is_as_stated(span) => self.lasts_the_call(lifetime),
            _ => x.call("lasts_always", &[x.refl()]),
        })
    }
}
