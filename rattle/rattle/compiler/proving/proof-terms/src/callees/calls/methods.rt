// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a trait's method in an impl, or among the function's own bounds.

use super::Resolved;
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::{Called, Need};
use crate::callees::pointer_methods::as_closure;
use crate::certificate::tables::CalleeRow;
use crate::handles::Ty;
use crate::items::Member;
use crate::terms::expr::{Expr, Node, count};
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use types::{Access, TraitRef};

impl<'a> Builder<'a> {
    /// Lists a method that no statement names. Gives its number and its parameters' types, and
    /// completes the regions.
    pub(crate) fn method_row(
        &mut self,
        witness: Ty<'a>,
        method: (TraitRef<'a>, Member<'a>),
        regions: &mut Vec<Expr<'a>>,
    ) -> Result<(Called<'a>, u32, Vec<Type<'a>>), Unsupported> {
        let Resolved {
            called,
            code,
            meaning,
        } = self.resolve_implicit(witness, method)?;
        let (signature, mut types) = (called.function.seen.signature(), Vec::new());
        let result = self.stated_result(&called)?;
        for ty in signature.parameters() {
            let written = self.type_of_callee(ty, &called);
            types.push(self.normalized(&written));
        }

        let info = match types.first().map(|receiver| receiver.form()) {
            Some(Form::Reference(Access::OwningPinned, owned)) => self.in_place_info(
                code,
                &called,
                &owned.target,
                &result,
            ),
            _ => self.callee_info(code, &called)?,
        };
        let info = self.with_own_lifetimes(info, regions);

        let mut parameters = Vec::new();
        for ty in &types {
            parameters.push(self.at_static(ty));
        }
        Ok((
            called,
            self.callee_number(CalleeRow { info, meaning }),
            parameters,
        ))
    }

    /// For a drop or an `await`. One of the function's own bounds places its lifetimes itself.
    pub(super) fn resolve_implicit(
        &mut self,
        witness: Ty<'a>,
        method: (TraitRef<'a>, Member<'a>),
    ) -> Result<Resolved<'a>, Unsupported> {
        let written = self.plain_type(witness);
        if !self.is_assumed(&written) {
            self.fix_bound_lifetimes(&[witness]);
        }
        self.resolve_method(witness, method, &[])
    }

    pub(super) fn resolve_method(
        &mut self,
        in_table: Ty<'a>,
        (of, member): (TraitRef<'a>, Member<'a>),
        given: &[Ty<'a>],
    ) -> Result<Resolved<'a>, Unsupported> {
        let witness = self.general_witness(in_table, member);
        self.check_is_promised(&witness, member)?;
        if let Some(pointer) = &as_closure(&witness) {
            let (called, meaning) = self.call_as_closure(pointer, &witness, member)?;
            return Ok(Resolved {
                code: self.bound_method_ref(in_table, (of, member), given),
                meaning: self.erased(meaning, &called),
                called,
            });
        }
        if self.is_assumed(&witness) {
            self.place_bound_lifetimes(&witness, member.lifetime_count())?;
        }
        let Some(mut called) = self.general_method(&witness, member, given) else {
            return self.unsupported("a call of a method that is built in or has a default body");
        };
        self.match_lifetimes(&mut called, member)?;
        let need = if given.is_empty() {
            Need::Method(witness.clone(), member)
        } else {
            Need::GenericMethod(witness.clone(), member)
        };

        self.check_no_rule(&need)?;
        if self.position_of_need(&need).is_none() && self.root_of(&witness).is_none() {
            if !given.is_empty()
                && self.is_assumed(&witness)
                && self.own_scope.unassumed.is_empty()
            {
                return self.unsupported(crate::callees::generic::LEADS_BACK);
            }
            self.check_is_plain(called.function)?;
            let code = self.impl_method_ref(in_table, (of, member), &called, given);
            let mut meaning = self.function_meaning(&called)?;
            if let Some(entry) = &self.entry_in_table(&called, (of, member), given) {
                let x = self.exprs;
                let shown = [meaning, x.refl(), x.constantly(x.refl())];
                meaning = x.apply(x.call("callee_in_table", entry), &shown);
            }
            return Ok(Resolved {
                code,
                meaning,
                called,
            });
        }

        let meaning = match self.own_constraint(&need) {
            None => self.family_meaning(&called, &witness, member)?,
            Some((own, constraint)) => {
                if !given.is_empty() {
                    self.generic_meaning(&called, &need, own, &constraint)?
                } else if let Some(lifetimes) = self.own_instance(own, &need) {
                    self.callee_at((own, &constraint), &need, &lifetimes, &called)?
                } else {
                    self.own_callee(own, &constraint, &called)?
                }
            }
        };
        Ok(Resolved {
            code: self.bound_method_ref(in_table, (of, member), given),
            meaning: self.erased(meaning, &called),
            called,
        })
    }

    /// The `FunctionRef` of a method whose impl is known.
    pub(crate) fn impl_method_ref(
        &self,
        witness: Ty<'a>,
        method: (TraitRef<'a>, Member<'a>),
        called: &Called<'a>,
        given: &[Ty<'a>],
    ) -> Expr<'a> {
        if called.function.shared_default().is_some() {
            return self.bound_method_ref(witness, method, given);
        }
        let mut all = self.function.table().children(witness);
        all.extend_from_slice(given);
        self.function_ref(called.function.id(), &all)
    }

    /// What the checker's rules take, if MIR finds that method in its impl's table.
    pub(crate) fn entry_in_table(
        &self,
        called: &Called<'a>,
        (of, member): (TraitRef<'a>, Member<'a>),
        given: &[Ty<'a>],
    ) -> Option<[Expr<'a>; 4]> {
        called.function.shared_default()?;
        let (x, own) = (
            self.exprs,
            given.iter().filter(|ty| !ty.is_marker()).count(),
        );
        Some([
            self.own_givens(),
            x.add(Node::Number(of.id().to_bits())),
            x.number(member.index),
            x.number(count(own)),
        ])
    }

    /// The `FunctionRef` of any other.
    pub(crate) fn bound_method_ref(
        &self,
        witness: Ty<'a>,
        (of, member): (TraitRef<'a>, Member<'a>),
        given: &[Ty<'a>],
    ) -> Expr<'a> {
        let method = quote::constructor("method")
            .apply(self.generic_arg(witness))
            .apply(quote::quote_id(of.id()))
            .apply(quote::quote_index(member.index));
        self.import(&method.apply(self.generic_args(given)), &[])
    }

    /// The `CalleeMeaning` of the function's own constraint at this position.
    fn own_callee(
        &mut self,
        position: Expr<'a>,
        constraint: &statements::Constraint<'a>,
        called: &Called<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        if let Some((witness, _)) = &called.bound {
            self.refuse_unboxed(witness)?;
        }
        let x = self.exprs;
        let shown = self.show_own(position, constraint, crate::callees::relaxed::Span::TheCall)?;
        let has_bounds = !self.calling.described.bounds.is_empty();
        self.place_hidden_bounds(called)?;
        let arguments = [
            self.own_givens(),
            position,
            self.picked(called),
            self.positions(called),
            self.fixed_lifetimes(),
        ];
        Ok(if has_bounds {
            let bounds = x.list(&self.calling.described.bounds);
            x.apply(
                x.call("promised_callee", &arguments),
                &[
                    bounds,
                    x.function(&["regions", "during", "lasts", "outlive"], shown),
                ],
            )
        } else {
            x.apply(
                x.call("relaxed_callee", &arguments),
                &[x.function(&["regions", "during", "lasts"], shown)],
            )
        })
    }
}
