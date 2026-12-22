// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function's own starred clauses, which a ghost variable carries.

use super::{AsPassed, Hand, Slot};
use crate::builder::{Builder, State};
use crate::handles::Operand;
use crate::ownership::values::{Value, listed_at};
use crate::terms::expr::{Expr, Hole, Node, count, plus};
use crate::terms::instances::Type;
use crate::{Role, Unsupported};

impl<'a> Builder<'a> {
    /// It is past every local, and the events so far.
    pub(crate) fn rest_variable(&self) -> Expr<'a> {
        self.exprs.number(plus(self.first_ghost(), 1))
    }

    /// Gives the number of its type.
    pub(crate) fn add_rest(&mut self, formula: Expr<'a>) -> Hole {
        let number = self.exprs.hole();
        self.resources.hands.rests.push((number, formula));
        number
    }

    pub(crate) fn rest_types(&self) -> Vec<Expr<'a>> {
        let mut all = Vec::new();
        for (number, _) in &self.resources.hands.rests {
            all.push(self.exprs.at(*number));
        }
        all
    }

    pub(crate) fn change_rest(&mut self, formula: Expr<'a>) -> Hole {
        let number = self.add_rest(formula);
        self.resources.hands.current_rest = Some(number);
        number
    }

    /// Gives its number. The proof may use `handed`.
    pub(crate) fn add_generated_hand(
        &mut self,
        info: Expr<'a>,
        clauses: Expr<'a>,
        proof: Expr<'a>,
    ) -> Expr<'a> {
        let (x, number) = (self.exprs, count(self.resources.hands.infos.len()));
        let hand = Hand {
            name: String::new(),
            site: self.openings.here(),
            inputs: Vec::new(),
            outputs: Vec::new(),
            rest_model: self.models_of(&[]),
            proof: Some(x.function(&["handed"], proof)),
        };
        let hands = &mut self.resources.hands;
        hands.infos.push(info);
        hands.clauses.push(clauses);
        hands.all.push(hand);
        x.number(number)
    }

    pub(crate) fn enter_starred(&mut self) -> Result<(), Unsupported> {
        let x = self.exprs;
        let on_entry = self.change_rest(x.call("rest_on_entry", &[x.the("entry")]));
        let on_return = self.add_rest(x.call("rest_on_return", &[x.the("entry")]));
        self.resources.hands.own_rests = Some((on_entry, on_return));
        self.may_have_hands()
    }

    pub(crate) fn note_passed(&mut self, parameter: u32, ty: &Type<'a>, value: Value<'a>) {
        let is_handed = self.is_starred() && self.lifetimes_in(ty).is_empty();
        if is_handed || self.has_starred_calls() {
            self.state.passed.push(AsPassed {
                is_handed,
                model: value.model,
                parameter,
                term: value.typed.term,
                proof: self.exprs.call("same_model", &[value.model]),
            });
        }
    }

    pub(super) fn parameter_model(&self, it: AsPassed<'a>) -> Expr<'a> {
        listed_at(self.exprs, self.exprs.the("arguments"), it.parameter)
    }

    /// If a model is still a parameter's, gives that parameter's and why they are equal.
    pub(crate) fn as_parameter(&self, model: Expr<'a>) -> Option<(Expr<'a>, Expr<'a>)> {
        for it in &self.state.passed {
            if it.model == model {
                return Some((self.parameter_model(*it), it.proof));
            }
        }
        None
    }

    /// A cut ties each such variable to its parameter.
    pub(crate) fn restate_passed(&mut self, ties: &mut Vec<Expr<'a>>) {
        let (x, mut passed) = (self.exprs, Vec::new());
        for binding in &self.state.variables {
            if let Some(it) = self.state.as_passed(binding.variable) {
                let model = x.apply(x.the("models"), &[self.local(binding.variable)]);
                passed.push(AsPassed {
                    model,
                    proof: crate::certificate::cuts::tie(
                        x,
                        x.library("Model"),
                        model,
                        self.parameter_model(it),
                        ties,
                    ),
                    ..it
                });
            }
        }
        self.state.passed = passed;
    }

    pub(crate) fn arrive_passed(&self, target: &State<'a>, ties: &mut Vec<Expr<'a>>) {
        for binding in target
            .variables
            .iter()
            .filter(|it| target.as_passed(it.variable).is_some())
        {
            ties.push(match self.state.as_passed(binding.variable) {
                Some(it) => it.proof,
                None => self
                    .lost("a parameter that one of the paths to here has changed")
                    .term,
            });
        }
    }

    pub(crate) fn widen_passed(&mut self, other: &State<'a>) {
        for binding in &self.state.variables.clone() {
            if other.as_passed(binding.variable).is_none()
                && other.binding(binding.variable).is_some()
            {
                self.state
                    .passed
                    .retain(|it| it.model != binding.value.model);
            }
        }
    }

    /// For a loop's head.
    pub(crate) fn rest_binding(&self, rest: Hole) -> Expr<'a> {
        self.exprs.call("whole_ghost", &[self.rest_variable(), self.exprs.at(rest)])
    }

    /// The author makes the postcondition from "rest" and the result. Gives that it is of that result.
    pub(crate) fn leave_starred(
        &mut self,
        operand: Operand<'a>,
        name: &str,
        on_return: Hole,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut inputs) = (self.exprs, Vec::new());
        let rest_model = match operand {
            Operand::Copy(variable) | Operand::Move(variable) => {
                inputs.push(Slot {
                    name: String::from("result"),
                    variable,
                    ty: self.binding(variable).ty,
                    is_full: true,
                    same_as: Some(0),
                });
                listed_at(x, x.the("old"), 0)
            }
            _ => self.argument(operand)?.1.model,
        };

        let hand = Hand {
            name: format!("{name}*"),
            site: self.openings.here(),
            outputs: inputs.clone(),
            inputs,
            rest_model,
            proof: None,
        };
        let same = self.hand_over(&hand, x.library("hand_exchange"), Some(on_return), false);
        let is = |position: usize| x.along(listed_at(x, x.on(same), count(position)));
        let is_result = if hand.inputs.is_empty() {
            is(0)
        } else {
            x.call("equal_in_turn", &[is(1), x.call("equal_back", &[is(0)])])
        };
        Ok(x.lifted(is_result))
    }

    pub(crate) fn rest_after_call(&mut self, name: &str) -> Expr<'a> {
        let x = self.exprs;
        if let Some(future) = self.future {
            return x.constantly(self.rest_of_future(
                future.items,
                name,
                x.library("AsyncRestAfterCall"),
            ));
        }
        let formula = self.stated_rest(name, x.library("RestAfterCall"));
        x.call("rest_after_call", &[x.the("entry"), formula])
    }

    pub(super) fn rest_after_hand(&mut self, name: &str) -> Expr<'a> {
        let x = self.exprs;
        if let Some(future) = self.future {
            let formula = self.rest_of_future(future.items, name, x.library("AsyncRestOf"));
            return x.constantly(x.constantly(formula));
        }
        let formula = self.stated_rest(name, x.library("RestOf"));
        x.call("rest_between", &[x.the("entry"), formula])
    }

    /// The author's `NAME-rest`, whose type is `family` of the function's contract.
    fn stated_rest(&mut self, name: &str, family: Expr<'a>) -> Expr<'a> {
        let (x, name) = (self.exprs, format!("{name}-rest"));
        let stated = x.global(&self.modules.invariants, &self.own_name(&name));
        let formula = x.add(Node::LetInstance(x.the("declarations"), stated));
        let ty = x.apply(family, &[x.field(self.subject(), "contract")]);
        let ty = x.add(Node::LetInstance(x.the("declarations"), ty));
        self.declare_inner(&format!("{name}-check"), Role::Check, ty, formula);
        formula
    }
}
