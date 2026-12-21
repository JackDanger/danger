// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! That an impl meets a bound on one of its trait's constants.

use crate::builder::Builder;
use crate::callees::bounds::{Called, Need};
use crate::callees::showing::{Goal, Next, Showing, Then};
use crate::terms::expr::{Expr, Node};
use crate::terms::instances::Type;
use types::{ConstantIn, ConstantRef, Head, HeadRef, TraitRef, TypeRef};

const UNREADABLE: &str =
    "an impl with a constant that is very large, or has an invariant, a pointer or another crate's hidden type in it";
const NOT_COMPARABLE: &str =
    "an impl with a constant whose type names a `dyn` that has ghosts or starred clauses";

impl<'a> Builder<'a> {
    pub(crate) fn show_constant(&mut self, witness: &Type<'a>, it: ConstantRef<'a>) -> Showing<'a> {
        let found = match witness.named {
            HeadRef::Impl(implementation) => implementation.constant(it),
            _ => None,
        };
        let Some(found) = found else {
            return self.unsupported("a constant of this kind of witness");
        };

        let x = self.exprs;
        Ok(match found {
            ConstantIn::Static(item) => {
                let Some(held) = &statements::cite_held(self.plan.summaries(), item) else {
                    return self.unsupported(UNREADABLE);
                };
                if matches!(item.constant_type(), Some(ty) if !self.is_comparable(ty)) {
                    return self.unsupported(NOT_COMPARABLE);
                }
                let id = x.add(Node::Number(lower::value_id(item.id()).to_bits()));
                let same = x.constantly(x.function(&["valid"], x.the("valid")));
                let arguments = [
                    id,
                    self.import(held, &[]),
                    x.refl(),
                    x.refl(),
                    x.refl(),
                    same,
                ];
                Next::Shown(x.call("constant_in_static", &arguments))
            }
            ConstantIn::Parameter(parameter) => {
                let argument = self.table_argument(witness, parameter);
                let (number, fits) = (self.constant(&argument), self.is_usize(&argument)?);
                let arguments = [number, fits, x.refl(), x.refl(), x.constantly(x.refl())];
                Next::Shown(x.call("constant_argument", &arguments))
            }
            ConstantIn::Table(parameter, other) => {
                let inner = Need::Constant(self.table_argument(witness, parameter), other);
                let rule = x.call("constant_forwarded", &[x.refl()]);
                Next::After(vec![Goal::Need(inner)], Then::Apply(rule))
            }
        })
    }

    /// Whether the logic's `SameName` holds of the type and itself.
    fn is_comparable(&self, ty: TypeRef<'a>) -> bool {
        let mut pending = vec![ty];
        while let Some(part) = pending.pop() {
            if matches!(part.head_ref(), HeadRef::Bound { of, .. } if !self.has_plain_clauses(of)) {
                return false;
            }
            for child in part.children() {
                pending.push(child);
            }
        }
        true
    }

    fn has_plain_clauses(&self, of: TraitRef<'a>) -> bool {
        for method in &of.methods() {
            if let Some(summary) = self.plan.summary(method.id())
                && (summary.has_starred || !summary.ghosts.is_empty())
            {
                return false;
            }
        }
        true
    }

    /// Its value, if the function is a constant's. A trait's is a member of its witness.
    pub(crate) fn constant_returned(&self, called: &Called<'a>) -> Option<Expr<'a>> {
        match called.function.item().as_trait_constant() {
            Some(it) => {
                let members = self.members(called.arguments.last()?);
                Some(self.exprs.field(members, it.item.name()))
            }
            None => self.value_of_constant(called.function),
        }
    }

    fn table_argument(&mut self, witness: &Type<'a>, parameter: TypeRef<'a>) -> Type<'a> {
        let index = match parameter.head() {
            Head::Parameter(index) => index,
            _ => u32::MAX,
        };
        let argument = self.argument_at(&witness.parts, index);
        self.normalized(&argument)
    }
}
