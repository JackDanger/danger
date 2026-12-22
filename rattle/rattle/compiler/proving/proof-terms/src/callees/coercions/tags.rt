// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a new `dyn`'s tag promises.
//! `logic/statements/src/Generics/Ending.antt` says what that means.
//!
//! TODO(generic-promises): promise a method that has clauses, one of the maker's own bounds, and one that
//! ends only in some states.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::objects::Listed;
use crate::callees::relaxed::Span;
use crate::certificate::known::Entry;
use crate::ownership::values::Typed;
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use types::{Access, LangItem};

/// Which methods end without panicking.
#[derive(Clone, Copy)]
pub(super) struct Tag<'a> {
    pub(super) calls: bool,
    pub(super) drop: bool,
    /// The checker's `AllKeep`.
    pub(super) kept: Expr<'a>,
    /// Its `AllReturn`, if the `dyn` can be opened and `calls` is set.
    pub(super) when_opened: Expr<'a>,
}

impl<'a> Builder<'a> {
    /// `None` if the tag can promise nothing.
    pub(super) fn tag_for(
        &mut self,
        (hidden, object): (&Type<'a>, &Type<'a>),
        table: &Type<'a>,
    ) -> Result<Option<Tag<'a>>, Unsupported> {
        // TODO(generic-promises): in a future or under a lock, goals don't see the call that the rule does.
        let sees_another_call = self.is_async() || self.holds_a_lock();
        if !self.is_total() || sees_another_call || !self.has_only_default_members(object) {
            return Ok(None);
        }

        let (mut each, mut calls, mut drop) = (Vec::new(), None, false);
        for listed in &self.listed_methods(object)? {
            let is_drop = listed.of.item().lang() == Some(LangItem::Drop);
            if !is_drop && !self.is_plain_borrower(listed, hidden)? {
                return Ok(None);
            }

            let keeps = self.always_returns("by_lower_function", listed, (hidden, object), table)?;
            if is_drop {
                drop = keeps.is_some();
            } else {
                calls = Some(calls.unwrap_or(true) && keeps.is_some());
            }
            each.push((is_drop, keeps));
        }

        let mut when_opened = None;
        if calls != Some(false) && self.hiding_of(object).is_some() {
            when_opened = self.all_return((hidden, object), table)?;
            calls = Some(when_opened.is_some());
        }

        let (x, calls) = (self.exprs, calls.unwrap_or(false));
        let mut kept = x.unit();
        while let Some((is_drop, keeps)) = each.pop() {
            let is_promised = if is_drop { drop } else { calls };
            let first = match keeps {
                Some(proof) if is_promised => proof,
                _ => x.call("unpromised", &[x.refl()]),
            };
            kept = x.pair(first, kept);
        }
        Ok(if calls || drop {
            Some(Tag {
                calls,
                drop,
                kept,
                when_opened: when_opened.unwrap_or(x.unit()),
            })
        } else {
            None
        })
    }

    fn is_plain_borrower(
        &mut self,
        listed: &Listed<'a>,
        hidden: &Type<'a>,
    ) -> Result<bool, Unsupported> {
        let forever = self.lifetimes_picked(listed, None);
        let method = self.object_method(listed, hidden, &forever)?;
        Ok(
            matches!(method.access, Access::Shared | Access::Unique)
                && listed.binds == 0
                && self.says_nothing(listed)
                && !self.limits_method(listed),
        )
    }

    /// The checker's `Keeps` or `Returns`, for a function of a lower rank that always returns.
    pub(super) fn always_returns(
        &mut self,
        rule: &'static str,
        listed: &Listed<'a>,
        (hidden, object): (&Type<'a>, &Type<'a>),
        table: &Type<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        let (witness, called) = self.hidden_method(listed, hidden, table)?;
        let span = Span::Throughout(self.outer_lifetime(object)?);
        if !self.can_be_stored(&witness, listed.member(), &called) {
            return Ok(None);
        }
        let x = self.exprs;
        let returns = if listed.method.declared.is_supplied() {
            Some((x.unit(), x.call("from_never", &[x.the("cause")])))
        } else {
            let values = self.decoded_arguments(listed, hidden)?;
            self.ends_calmly(&called, &values)
        };
        Ok(match returns {
            Some(it) => self.returns_throughout(rule, &called, it, span),
            None => None,
        })
    }

    /// That it ends, and that a `cause` to panic is absurd.
    fn ends_calmly(
        &mut self,
        called: &Called<'a>,
        values: &[Expr<'a>],
    ) -> Option<(Expr<'a>, Expr<'a>)> {
        let x = self.exprs;
        let ends = self.always_ends(called, values)?;
        Some((ends, self.passes_panic(called, values, x.the("cause"))?))
    }

    fn returns_throughout(
        &mut self,
        rule: &'static str,
        called: &Called<'a>,
        (ends, never): (Expr<'a>, Expr<'a>),
        span: Span<'a>,
    ) -> Option<Expr<'a>> {
        let x = self.exprs;
        let returns = x.pair(ends, x.function(&["cause"], never));
        let bounds = self.stored_bounds(called, span)?;
        Some(x.call(
            rule,
            &[
                self.contract(called.function),
                self.generics_of(called),
                self.is_offered(called.function),
                self.may_roam(called.function),
                bounds,
                x.constantly(x.refl()),
                x.function(&["picked", "ends", "arguments"], returns),
            ],
        ))
    }

    /// Goals get the tag as an unknown, with a fact for each promise.
    pub(super) fn note_promises(
        &mut self,
        entry: Entry<'a>,
        tag: Tag<'a>,
        unknown: Expr<'a>,
        promises: Expr<'a>,
    ) {
        let x = self.exprs;
        let values = [self.state.this_call.typed, Typed::fixed(unknown)];
        if tag.calls {
            let claim = Typed::apply(x, x.library("CallsAlwaysEnd"), &values);
            self.add_fact(entry, "calls_end", claim, x.field(promises, "0"));
        }
        if tag.drop {
            let claim = Typed::apply(x, x.library("DropAlwaysEnds"), &values);
            self.add_fact(entry, "drop_ends", claim, x.field(promises, "1"));
        }
    }
}
