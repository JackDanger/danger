// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Drop flags, as `Moves.antt` sets them. Where paths that differ in one join, goals get its value
//! as `PLACE-is_full`.

use crate::Unsupported;
use crate::builder::{Builder, Holes};
use crate::handles::steps::Join;
use crate::handles::{Body, Place, Rvalue, Statement, Step, Ty, Variable};
use crate::ownership::values::Typed;
use crate::terms::expr::{Expr, plus};
use derivation::State;
use types::Access;

#[derive(Clone, Copy)]
pub(crate) struct Flag<'a> {
    pub(crate) place: Place<'a>,
    /// The number of the local that holds it.
    pub(crate) local: Expr<'a>,
}

pub(crate) fn flag_in<'a>(flags: &[(Flag<'a>, Typed<'a>)], place: Place<'a>) -> Option<Typed<'a>> {
    Some(flags.iter().find(|it| it.0.place == place)?.1)
}

impl<'a> Builder<'a> {
    pub(crate) fn all_flags(&self) -> Vec<Flag<'a>> {
        let (mut flags, mut number) = (Vec::new(), self.first_flag());
        for place in &self.function.flagged() {
            flags.push(Flag {
                place: *place,
                local: self.exprs.number(number),
            });
            number = plus(number, 1);
        }
        flags
    }

    pub(crate) fn known_flag(&self, place: Place<'a>) -> Option<bool> {
        let (x, term) = (self.exprs, flag_in(&self.state.flags, place)?.term);
        [true, false]
            .iter()
            .copied()
            .find(|is_set| term == x.truth(*is_set))
    }

    pub(crate) fn note_flag(&mut self, flag: Flag<'a>, value: Typed<'a>) {
        self.state.flags.retain(|it| it.0.place != flag.place);
        self.state.flags.push((flag, value));
    }

    /// Stands for a flag until `begin_join_entry` names it.
    pub(crate) fn open_flag(&self) -> Typed<'a> {
        Typed::fixed(self.exprs.unit())
    }

    pub(crate) fn decode_flag(&self, model: Expr<'a>) -> Expr<'a> {
        self.exprs
            .call("decode_scalar", &[self.exprs.library("booleans"), model])
    }

    pub(crate) fn flag_local(&self, place: Place<'a>) -> Option<Expr<'a>> {
        Some(self.exprs.number(plus(self.first_flag(), self.function.places().flag(place)?)))
    }

    fn owner(&self, place: Place<'a>) -> Expr<'a> {
        self.local(self.function.places().root(place))
    }

    // Setting them

    /// Only an owning parameter has any. It starts as if it had just been written.
    pub(crate) fn set_parameter_flags(&mut self) {
        for flag in self.all_flags() {
            let root = self.function.places().root(flag.place);
            if root.index() < self.function.parameter_count() {
                let whole = self.function.places().of(root);
                let is_full = self.fills(
                    Statement::Write(whole, crate::handles::Operand::Move(root)),
                    flag.place,
                );
                self.set_flag(flag, is_full);
            }
        }
    }

    pub(crate) fn clear_flags(&mut self, variables: &[Variable<'a>]) {
        for flag in self.all_flags() {
            if variables.contains(&self.function.places().root(flag.place)) {
                self.set_flag(flag, false);
            }
        }
    }

    /// Those whose variables have left their scope.
    pub(crate) fn forget_inner_flags(&mut self) {
        let mut flags = Vec::new();
        for it in &self.state.flags {
            if self.is_in_scope(self.function.places().root(it.0.place)) {
                flags.push(*it);
            }
        }
        self.state.flags = flags;
    }

    pub(crate) fn update_flags(&mut self, statement: Statement<'a>) {
        for flag in self.all_flags() {
            if self.empties(statement, flag.place) {
                self.set_flag(flag, false);
            }
        }
        for flag in self.all_flags() {
            if self.fills(statement, flag.place) {
                self.set_flag(flag, true);
            }
        }
    }

    fn set_flag(&mut self, flag: Flag<'a>, is_set: bool) {
        let value = self.exprs.truth(is_set);
        self.step("set_flag", &[self.owner(flag.place), flag.local, value]);
        self.note_flag(flag, Typed::fixed(value));
    }

    /// At a loop's head, a flag that its body sets is either clear or unknown.
    pub(crate) fn weaken_flags(&mut self, body: Body<'a>, head: &Join<'a>) {
        for point in body.points() {
            let statement = self.function.statement(point);
            for flag in self.all_flags() {
                let place = flag.place;
                let is_set_there = self.empties(statement, place) || self.fills(statement, place);
                if is_set_there && flag_in(&self.state.flags, place).is_some() {
                    let may_be_set = head
                        .may_be()
                        .iter()
                        .any(|it| it.0.place == place && it.1 == State::NeedsDrop);
                    self.note_flag(
                        flag,
                        if may_be_set {
                            self.open_flag()
                        } else {
                            Typed::fixed(self.exprs.truth(false))
                        },
                    );
                }
            }
        }
    }

    fn empties(&self, statement: Statement<'a>, flagged: Place<'a>) -> bool {
        match statement {
            Statement::Assign(
                _,
                Rvalue::Take(place) | Rvalue::Borrow(Access::Owning | Access::OwningPinned, place),
            ) => {
                let mut next = Some(flagged);
                while let Some(part) = next
                    && part != place
                {
                    next = self.container(part);
                }
                next.is_some()
            }
            Statement::Unpack(place, _) | Statement::Drop(place, _) => place == flagged,
            _ => false,
        }
    }

    fn fills(&self, statement: Statement<'a>, flagged: Place<'a>) -> bool {
        let mut next = Some(flagged);
        while let Some(part) = next
            && !self.fills_exactly(statement, part)
        {
            next = self.container(part);
        }
        next.is_some()
    }

    fn fills_exactly(&self, statement: Statement<'a>, flagged: Place<'a>) -> bool {
        match (statement, self.function.places().split(flagged)) {
            (Statement::Write(place, _), _) => place == flagged,
            (Statement::Unpack(place, unpacked), Some((whole, Step::Payload { variant, .. }))) => {
                place == whole && variant == unpacked
            }
            _ => false,
        }
    }

    /// The fields of a packed value aren't parts of it, since they are empty until it is unpacked.
    fn container(&self, place: Place<'a>) -> Option<Place<'a>> {
        match self.function.places().split(place)? {
            (whole, Step::Field(_) | Step::Deref) => Some(whole),
            _ => None,
        }
    }

    // Testing one

    pub(crate) fn drop_if_full(
        &mut self,
        place: Place<'a>,
        witness: Ty<'a>,
        step: &crate::handles::steps::Step<'a>,
    ) -> Result<(), Unsupported> {
        let (x, owner) = (self.exprs, self.owner(place));
        let Some(flag) = self.flag_local(place) else {
            return self.drop_now(place, witness, step);
        };

        if let Some(is_set) = self.known_flag(place) {
            let dropping = if is_set {
                self.find_leftover(place, x.refl());
                self.drop_value(place, witness, step)?
            } else {
                self.skipped_drop(place, witness)?
            };
            return Ok(self.step("under_flag", &[owner, flag, x.truth(is_set), dropping]));
        }

        let (full, empty) = (Holes::new(x), Holes::new(x));
        let mut fork = self.fork(
            "branch_on_flag",
            &[owner, flag, x.at(full.steps), x.at(empty.steps)],
            &[full, empty],
        );
        self.begin_arm(&fork, full);
        let is_set = self.learn_flag(place, true);
        self.find_leftover(place, is_set);
        self.drop_now(place, witness, step)?;
        self.end_arm(&mut fork);
        self.begin_arm(&fork, empty);
        self.learn_flag(place, false);
        self.end_arm(&mut fork);
        self.join(fork, &format!("if-{}", self.place_name(place)))
    }

    /// It refuses the function if the flag isn't in scope.
    pub(crate) fn flag_on(&self, way: &crate::builder::State<'a>, place: Place<'a>) -> Typed<'a> {
        match flag_in(&way.flags, place) {
            Some(flag) => flag,
            None => self.lost("a drop flag that one of the paths to here lacks"),
        }
    }

    fn learn_flag(&mut self, place: Place<'a>, is_set: bool) -> Expr<'a> {
        let (x, fact) = (self.exprs, self.assume("is"));
        let flag = self.flag_on(&self.state, place);
        let claim = self.equation(x.library("Boolean"), flag, Typed::fixed(x.truth(is_set)));
        let entry = self.begin_entry(&format!("if-{}", self.place_name(place)));
        let is_it = self.add_fact(entry, "is", claim, x.along(self.decode_flag(x.on(fact))));
        self.learn_held(flag.term, is_set, is_it);
        is_it
    }

    fn drop_now(
        &mut self,
        place: Place<'a>,
        witness: Ty<'a>,
        step: &crate::handles::steps::Step<'a>,
    ) -> Result<(), Unsupported> {
        let dropping = self.drop_value(place, witness, step)?;
        Ok(self.add_step(dropping))
    }
}
