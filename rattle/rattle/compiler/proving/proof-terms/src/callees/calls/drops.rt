// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drops, and writes that drop the old value.

use super::Resolved;
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::recursion::Reached;
use crate::callees::relaxed::CallLifetimes;
use crate::certificate::tables::CalleeRow;
use crate::handles::steps::Step;
use crate::handles::{Operand, Place, Ty};
use crate::ownership::places::{CURSOR, UNIT};
use crate::ownership::values::Typed;
use crate::resources::unlocking::Release;
use crate::terms::expr::{Expr, plus};
use types::{LangItem, Scalar};

#[derive(Drop)]
struct Dropping<'a> {
    called: Called<'a>,
    /// The checker's `DropCall`.
    call: Expr<'a>,
    /// The lock whose debt it pays.
    release: Option<Release<'a>>,
}

impl<'a> Builder<'a> {
    /// Proves the goals of a full place's drop, and gives its step.
    pub(crate) fn drop_value(
        &mut self,
        place: Place<'a>,
        witness: Ty<'a>,
        step: &Step<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        self.check_not_repinned(place)?;
        self.break_above(place)?;
        let (found, it) = (
            self.reach_pinned(place)?,
            self.drop_call(place, witness, true)?,
        );
        let (dropping, pays) = (it.call, it.release.is_some());
        self.show_drop(place, it)?;
        self.count_drop();

        if !self.is_pin_field(place) {
            self.set_value(place, self.value_at(place));
        }
        self.note_moved(place);
        if pays {
            return Ok(
                self.exprs
                    .call("drop_with", &[self.debts_variable(), found, dropping]),
            );
        }
        Ok(self.drop_step(place, found, dropping))
    }

    /// The step of a drop whose flag is clear, which has no goals.
    pub(crate) fn skipped_drop(
        &mut self,
        place: Place<'a>,
        witness: Ty<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let proof = std::mem::replace(&mut self.state.rest.proof, self.exprs.hole());
        let bound_count = self.state.since_cut.bound.len();
        let (found, it) = (
            if self.is_pinned_place(place) {
                self.reach_pinned(place)?
            } else {
                self.locate(place, 0, false)?
            },
            self.drop_call(place, witness, false)?,
        );

        self.state.rest.proof = proof;
        self.state.since_cut.bound.truncate(bound_count);
        Ok(self.drop_step(place, found, it.call))
    }

    pub(crate) fn replace(
        &mut self,
        place: Place<'a>,
        operand: Operand<'a>,
        witness: Ty<'a>,
    ) -> Result<(), Unsupported> {
        self.check_not_repinned(place)?;
        let (ty, (argument, value)) = (self.type_of(place), self.argument(operand)?);
        self.break_above(place)?;
        let (found, kind, it) = (
            self.reach_pinned(place)?,
            self.kind(&ty),
            self.drop_call(place, witness, true)?,
        );
        if it.release.is_some() {
            self.step(
                "replace_with",
                &[self.debts_variable(), found, kind, argument, it.call],
            );
        } else if self.is_pinned_place(place) {
            let step = self
                .exprs
                .call("replace_pinned", &[found, kind, argument, it.call]);
            self.step("with_pin", &[step]);
        } else {
            self.step("replace_place", &[found, kind, argument, it.call]);
        }

        self.show_drop(place, it)?;
        self.set_value(place, value);
        Ok(())
    }

    /// For a drop after some lifetimes in its type have ended.
    fn dangling_row(
        &mut self,
        place: Place<'a>,
        info: Expr<'a>,
        called: &Called<'a>,
        dangling: Expr<'a>,
    ) -> Result<CalleeRow<'a>, Unsupported> {
        let x = self.exprs;
        let (generics, needs) = (self.limited_generics(called), self.show_needs(called)?);
        let is_plain = self.calling.described.bounds.is_empty() && !self.is_pinned_place(place);
        let rule = match self.reach_of(called.function) {
            Ok(Reached::Lower) if is_plain => x.library("lower_dangling"),
            Ok(Reached::Partial) if is_plain => x.library("partial_dangling"),
            _ => return self.unsupported("this drop of a value whose lifetime has ended"),
        };

        let arguments = [
            self.own_givens(),
            self.offered_contract(called.function),
            x.function(&["regions"], self.at_bound_lifetimes(generics)),
            self.picked(called),
            self.positions(called),
            dangling,
            self.fixed_lifetimes(),
            self.is_offered(called.function),
            self.may_roam(called.function),
            x.function(
                &["regions", "during", "lasts"],
                self.at_bound_lifetimes(needs),
            ),
        ];
        Ok(CalleeRow {
            info: x.call("with_dangling", &[dangling, info]),
            meaning: x.apply(rule, &arguments),
        })
    }

    fn drop_call(
        &mut self,
        place: Place<'a>,
        witness: Ty<'a>,
        runs: bool,
    ) -> Result<Dropping<'a>, Unsupported> {
        let (x, Some(method)) = (self.exprs, self.lang_method(LangItem::Drop, 0)) else {
            return self.unsupported("a drop, with a core that has no `Drop`");
        };
        let (ty, mut regions) = (
            self.type_of(place),
            vec![x.list(&[]); method.1.lifetime_count()],
        );
        regions.extend_from_slice(&self.lifetimes_in(&ty));

        self.calling.described = CallLifetimes::new(&regions);
        self.begin_callee();
        self.calling.assumed = Some(Vec::new());
        let Resolved {
            called,
            code,
            meaning,
        } = self.resolve_implicit(witness, method)?;
        self.check_assumed(&called)?;
        if called.function.summary().has_starred {
            return self.unsupported("a drop with starred clauses");
        }

        let witness = self.general_witness(witness, method.1);
        let subject = self.part_of_witness(&witness, 0);
        let (dropped, unit) = (self.normalized(&subject), self.scalar_type(Scalar::Unit));
        let info = self.in_place_info(code, &called, &dropped, &unit);

        let mut dangling = Vec::new();
        for (index, region) in regions.iter().enumerate() {
            if self.has_ended(*region) {
                dangling.push(x.number(plus(crate::terms::expr::count(index), 1)));
            }
        }
        for (region, lifetime) in &self.lifetimes_of_bounds() {
            if self.has_ended(*region) {
                dangling.push(self.position_of(*lifetime));
            }
        }

        let mut row = if dangling.is_empty() {
            CalleeRow { info, meaning }
        } else {
            self.dangling_row(place, info, &called, x.list(&dangling))?
        };

        let release = if runs && dangling.is_empty() {
            self.release_by_drop(place, &called)
        } else {
            None
        };
        if release.is_some() {
            // It lists the same bounds again.
            self.calling.described.bounds.clear();
            row.meaning = self.locking_meaning(&called)?;
        }

        row.info = self.with_own_lifetimes(row.info, &mut regions);
        let number = if release.is_some() {
            self.changing_number(row)
        } else {
            x.number(self.callee_number(row))
        };
        let call = x.call(
            "drop_call",
            &[
                x.number(self.scratch(CURSOR)),
                x.number(self.scratch(UNIT)),
                number,
                x.list(&regions),
            ],
        );
        Ok(Dropping {
            called,
            call,
            release,
        })
    }

    fn show_drop(&mut self, place: Place<'a>, it: Dropping<'a>) -> Result<(), Unsupported> {
        let Dropping {
            called,
            release,
            ..
        } = it;
        let (name, value) = (
            format!("drop-{}", self.place_name(place)),
            self.value_at(place).typed,
        );
        let ty = self.type_of(place);
        let decoded = self.decode(&ty, self.value_at(place).model);
        if let Some(release) = release {
            return Ok(self.show_guard_drop(release, &called, &name, value, decoded));
        }
        if !self.keeps_numbers {
            self.calling.passed_types = vec![self.value_type(&ty)];
        }
        self.show_call(&called, &name, &[value], &[decoded]);
        self.calling.passed_types.clear();

        let (_, ensured, entry) = (
            self.assume("returned"),
            self.assume("ensured"),
            self.begin_entry(&name),
        );
        let claim = self.clause(
            called.function,
            "ensures",
            &called.arguments,
            &[value, Typed::fixed(self.exprs.unit())],
        );
        let dropped = self.add_fact(entry, "", claim, ensured);
        self.learn_canceled(value, self.exprs.convert(claim.term, dropped, false));
        Ok(())
    }
}
