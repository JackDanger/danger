// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proofs by hand of one statement, and of a starred postcondition.
//!
//! The rest of the function sees one as a call, whose clauses the author gives. For a statement `NAME` in `f`:
//!
//! | Definition | What it is |
//! |---|---|
//! | `f-NAME-given` | What `Invariants.antt` exports as `f-NAME`: its `requires` and `ensures`. |
//! | `f-NAME-goal` | What `proofs/` exports as `f-NAME`. Its hypotheses have the variables' names and order. |
//! | `f-NAME-before` | Each variable's address, value and model at the start. |
//! | `f-NAME-after` | What the proof arrives with, from the variables that changed. |
//!
//! A block `'NAME` is proved by hand just if `Invariants.antt` exports `f-NAME`.
//!
//! In a function with starred clauses, "rest" is what those gave. After a statement that is inside no
//! other, it is `f-NAME-rest` from `Invariants.antt`. There "requires" also says which of the variables still
//! have a parameter's model, and each goal first takes `PassedScalars`.
//!
//! While a `dyn` is open, a goal and its two views start by taking the hidden type and its promises.

mod declarations;
mod handwork;
mod rest;

use crate::builder::{Builder, State};
use crate::flow::joins::unused_name;
use crate::handles::steps::{Derivation, Join, Rule};
use crate::handles::{Point, Statement, Variable};
use crate::ownership::places::FIRST_ELEMENT;
use crate::ownership::values::{Typed, Value, listed_at};
use crate::terms::expr::{Binder, Braces, Expr, Hole, Node, count, plus};
use crate::terms::instances::Type;
use crate::{Role, Unsupported};
use antt::Location;

/// A variable that is handed over, or given back.
#[derive(Clone, Drop)]
struct Slot<'a> {
    name: String,
    variable: Variable<'a>,
    ty: Type<'a>,
    is_full: bool,
    /// For one that is given back unchanged, its position among the inputs.
    same_as: Option<u32>,
}

#[derive(Clone, Drop)]
struct Hand<'a> {
    name: String,
    /// The innermost opening around it.
    site: Option<usize>,
    inputs: Vec<Slot<'a>>,
    outputs: Vec<Slot<'a>>,
    /// The model that "rest" ends with, over the inputs' `old`.
    rest_model: Expr<'a>,
    /// Only the exchange that starts "rest" has one. The author writes the others'.
    proof: Option<Expr<'a>>,
}

/// A model that is still a parameter's. Starred clauses are about those, and a goal's values say less.
#[derive(Clone, Copy)]
pub(crate) struct AsPassed<'a> {
    model: Expr<'a>,
    parameter: u32,
    /// What goals call the parameter.
    term: Expr<'a>,
    proof: Expr<'a>,
    /// Whether a proof by hand is told of it. A call's exchange always is.
    is_handed: bool,
}

impl<'a> State<'a> {
    fn as_handed(&self, variable: Variable<'a>) -> Option<AsPassed<'a>> {
        let found = self.as_passed(variable)?;
        if found.is_handed { Some(found) } else { None }
    }

    fn as_passed(&self, variable: Variable<'a>) -> Option<AsPassed<'a>> {
        let it = self.binding(variable)?;
        let found = *self
            .passed
            .iter()
            .find(|other| other.model == it.value.model)?;
        if it.has_value && it.value.typed.term == found.term {
            Some(found)
        } else {
            None
        }
    }
}

#[derive(Default, Drop)]
pub(crate) struct Hands<'a> {
    points: Vec<Point<'a>>,
    all: Vec<Hand<'a>>,
    pub(crate) infos: Vec<Expr<'a>>,
    pub(crate) clauses: Vec<Expr<'a>>,
    /// Each formula that "rest" has been, with the number of its type.
    rests: Vec<(Hole, Expr<'a>)>,
    /// The number of its type now, if there is a "rest".
    pub(crate) current_rest: Option<Hole>,
    /// Those on entry and on return, if the function has starred clauses.
    pub(crate) own_rests: Option<(Hole, Hole)>,
    /// Each name, and where antt is told that it is written.
    pub(crate) hypotheses: Vec<(String, Location)>,
}

impl<'a> Hands<'a> {
    pub(crate) fn new(derivation: &Derivation<'a>) -> Self {
        let mut hands = Hands::default();
        hands.points = derivation
            .steps()
            .iter()
            .filter(|it| matches!(it.rule(), Rule::ByHand(..)))
            .map(|it| it.point())
            .collect();
        hands
    }

    pub(crate) fn has_any(&self) -> bool {
        !self.points.is_empty()
    }
}

fn full_input<'a>(inputs: &[Slot<'a>], variable: Variable<'a>) -> Option<u32> {
    for (position, it) in inputs.iter().enumerate() {
        if it.variable == variable && it.is_full {
            return Some(count(position));
        }
    }
    None
}

impl<'a> Builder<'a> {
    pub(crate) fn is_starred(&self) -> bool {
        self.own.summary().has_starred
    }

    pub(crate) fn may_have_hands(&self) -> Result<(), Unsupported> {
        if self.takes_locks() {
            return self.unsupported(
                "a proof by hand or a starred clause, in a function that releases a lock",
            );
        }
        if !self.has_the_body() {
            return self.unsupported("a proof by hand of what runs when a future is canceled");
        }
        Ok(())
    }

    // Statements

    pub(crate) fn is_left_to_author(&self, point: Point<'a>) -> bool {
        self.resources.hands.points.contains(&point)
    }

    pub(crate) fn by_hand(
        &mut self,
        point: Point<'a>,
        after: Option<&Join<'a>>,
        name: &str,
    ) -> Result<(), Unsupported> {
        self.may_have_hands()?;
        if self.openings.here().is_some() {
            return self.unsupported("a proof by hand of a statement while a `dyn` is open");
        }
        let Some(after) = after else {
            return self.unsupported("a proof by hand of a statement that never ends");
        };

        if self.calls_any_with_io(point.whole()) {
            return self.unsupported("a proof by hand of a statement that does IO");
        }

        let changed: Vec<Variable<'a>> = after.changed().iter().map(|part| part.variable).collect();
        let (mut hand, names) = self.begin_hand(point, name)?;
        for (variable, name) in &names {
            if let Some((ty, is_full)) = self.given_back(*variable, after) {
                let same_as = if is_full && !changed.contains(variable) {
                    full_input(&hand.inputs, *variable)
                } else {
                    None
                };
                hand.outputs.push(Slot {
                    name: name.clone(),
                    variable: *variable,
                    ty,
                    is_full,
                    same_as,
                });
            }
        }
        if self.state.rest_model.is_some() && self.is_nested(point) {
            hand.rest_model = listed_at(
                self.exprs,
                self.exprs.the("old"),
                count(hand.inputs.len()),
            );
        }
        self.finish_hand(&hand, point)
    }

    /// Finds the inputs, and names each variable from outside that the statement mentions.
    fn begin_hand(
        &mut self,
        point: Point<'a>,
        name: &str,
    ) -> Result<(Hand<'a>, Vec<(Variable<'a>, String)>), Unsupported> {
        let reserved = [
            "requires", "ensures", "alive", "thread", "others", "frame", "slots", "rest", "args",
        ];
        let mut used: Vec<String> = reserved.iter().map(|it| String::from(*it)).collect();
        let (mut inputs, mut names) = (Vec::new(), Vec::new());

        let (ids, mut mentioned) = (
            self.function.mentioned_in(point),
            self.function.all_variables(),
        );
        mentioned.retain(|variable| ids.contains(&variable.get()));
        for variable in &mentioned {
            if variable.index() >= self.function.parameter_count()
                && !self.walk.in_scope.contains(variable)
            {
                continue;
            }
            let places = self.function.places();
            let whole = places.of(*variable);
            if self
                .function
                .flagged()
                .iter()
                .any(|place| places.root(*place) == *variable)
            {
                return self.unsupported("a proof by hand that uses a variable with a drop flag");
            }

            let name = unused_name(&self.place_name(whole), &mut used);
            if let Some(it) = self.state.binding(*variable).cloned() {
                if self.is_receiver(whole)
                    || self.kind_of_variable(*variable, &it.ty) != self.kind(&it.ty)
                {
                    return self.unsupported(
                        "a proof by hand that uses a pinned variable, or a receiver in place",
                    );
                }
                inputs.push(Slot {
                    name: name.clone(),
                    variable: *variable,
                    ty: it.ty,
                    is_full: it.has_value && !self.may_be_moved(whole),
                    same_as: None,
                });
            }
            names.push((*variable, name));
        }
        Ok((
            Hand {
                name: String::from(name),
                site: self.openings.here(),
                inputs,
                outputs: Vec::new(),
                rest_model: self.models_of(&[]),
                proof: None,
            },
            names,
        ))
    }

    /// Its type afterwards, and whether it is full. An empty local isn't given back.
    fn given_back(&mut self, variable: Variable<'a>, after: &Join<'a>) -> Option<(Type<'a>, bool)> {
        let (mut regions, is_full) = (Vec::new(), after.has_value(variable));
        while let Some(lifetime) = after.lifetime(variable, regions.len()) {
            regions.push(self.region(lifetime));
        }

        let ty = match self.state.binding(variable) {
            Some(it) if regions.is_empty() => it.ty.clone(),
            _ => self.variable_type(variable, &regions),
        };
        if is_full || !self.is_in_local(variable) {
            Some((ty, is_full))
        } else {
            None
        }
    }

    /// Whether any statement of its MIR has a body.
    fn has_bodies(&self, point: Point<'a>) -> bool {
        for point in point.whole().points() {
            let has_a_body = match self.function.statement(point) {
                Statement::Scope(variables, _) => {
                    !self.are_in_locals(&self.function.variables(variables))
                }
                Statement::Drop(place, _) => self.function.places().flag(place).is_some(),
                Statement::Branch(..) | Statement::Switch(..) => true,
                Statement::Block(_) | Statement::Loop(_) => true,
                _ => false,
            };
            if has_a_body {
                return true;
            }
        }
        false
    }

    fn are_in_locals(&self, variables: &[Variable<'a>]) -> bool {
        for variable in variables {
            if !self.is_in_local(*variable) {
                return false;
            }
        }
        true
    }

    fn finish_hand(&mut self, hand: &Hand<'a>, point: Point<'a>) -> Result<(), Unsupported> {
        let x = self.exprs;
        let Some(lowered) = point.lowered() else {
            return self.unsupported("a statement that can't be lowered");
        };
        let (mut body, mut statements) = (lowered.as_body(), Vec::new());
        while let Some(it) = body.next() {
            statements.push(self.import(&quote::quote_statement(it), &[]));
        }

        let all = match statements.split_first() {
            Some((first, others)) if others.is_empty() || !self.has_bodies(point) => x.call(
                "hand_statements",
                &[*first, x.list(others)],
            ),
            _ => {
                return self.unsupported(
                    "a proof by hand of several statements with branches or storage, unless they are a labeled block",
                );
            }
        };

        let (mut rest, old_model) = (self.resources.hands.current_rest, self.state.rest_model);
        if self.has_rest() && !self.is_nested(point) {
            let formula = self.rest_after_hand(&hand.name);
            rest = Some(self.add_rest(formula));
        }
        let same = self.hand_over(hand, all, rest, true);
        self.resources.hands.current_rest = rest;

        if let Some(old) = old_model
            && self.is_nested(point)
        {
            let unchanged = hand.outputs.iter().filter(|it| it.same_as.is_some());
            let is_old = listed_at(x, x.on(same), count(unchanged.count()));
            self.state.rest_model = Some(self.after_equation(x.along(is_old), old));
        }
        Ok(())
    }

    pub(crate) fn is_nested(&self, point: Point<'a>) -> bool {
        for outer in point.earlier().points() {
            if !matches!(self.function.statement(outer), Statement::Scope(..))
                && self.function.end_of(outer).index() > point.index()
            {
                return true;
            }
        }
        false
    }

    // The step

    /// Gives the equation between the unchanged models, new and old.
    fn hand_over(
        &mut self,
        hand: &Hand<'a>,
        code: Expr<'a>,
        rest: Option<Hole>,
        has_ensures: bool,
    ) -> Expr<'a> {
        let (x, name, mut regions) = (self.exprs, hand.name.as_str(), Vec::new());
        let (inputs, outputs) = (
            self.slots(
                &hand.inputs,
                self.resources.hands.current_rest,
                &mut regions,
            ),
            self.slots(&hand.outputs, rest, &mut regions),
        );
        let kept = self.keep_others(&hand.inputs);

        // It may use what a call gave, so it sees that call's model of "rest".
        let known_rest = self.state.rest_model.take();
        self.step(
            "by_hand",
            &[
                x.number(count(self.resources.hands.infos.len())),
                x.list(&regions),
            ],
        );

        let (precondition, postcondition) = self.declare_hand_clauses(
            hand,
            has_ensures,
            known_rest.is_some(),
        );
        let clauses = self.hand_clauses(hand, precondition, postcondition, known_rest.is_some());
        self.resources
            .hands
            .infos
            .push(x.apply(code, &[inputs, outputs, kept]));
        self.resources.hands.clauses.push(clauses);
        self.resources.hands.all.push(hand.clone());

        let mut fields = vec![(String::from("args"), self.own_arguments(false))];
        for it in hand.inputs.iter().filter(|it| it.is_full) {
            fields.push((
                it.name.clone(),
                self.value_of(&self.state, it.variable).typed,
            ));
        }
        if let Some(model) = known_rest {
            fields.push((String::from("rest"), model));
        }
        let before = Typed::record(x, &fields);
        let required = self.ask(
            &format!("{name}-requires"),
            if self.is_starred() {
                Typed::apply(x, precondition, &[before])
            } else {
                Typed::apply(x, precondition, &[before]).raised(x)
            },
        );
        let mut passed = Vec::new();
        for input in &hand.inputs {
            if let Some(it) = self.state.as_handed(input.variable) {
                passed.push(it.proof);
            }
        }
        self.show(if self.is_starred() {
            x.pair(x.nested(&passed, x.unit()), required)
        } else {
            required
        });
        self.take_back(hand, before, postcondition)
    }

    fn take_back(
        &mut self,
        hand: &Hand<'a>,
        before: Typed<'a>,
        postcondition: Option<Expr<'a>>,
    ) -> Expr<'a> {
        let (x, new, ensured, entry) = (
            self.exprs,
            self.assume("handed"),
            self.assume("ensured"),
            self.begin_entry(&hand.name),
        );
        let (old, same, mut same_count, mut fields) = (
            self.state.copy(),
            x.field(ensured, "0"),
            0u32,
            Vec::new(),
        );
        for it in &hand.inputs {
            self.forget(it.variable);
        }

        for (position, it) in hand.outputs.iter().enumerate() {
            let model = listed_at(x, new, count(position));
            let typed = if it.same_as.is_some()
                && let Some(was) = old.binding(it.variable)
            {
                let is_same = listed_at(x, x.on(same), same_count);
                same_count = plus(same_count, 1);
                if let Some(passed) = old.as_passed(it.variable) {
                    let proof = x.call("equal_in_turn", &[x.along(is_same), passed.proof]);
                    self.state.passed.push(AsPassed {
                        model,
                        proof,
                        ..passed
                    });
                }
                self.after_equation(x.along(self.decode(&it.ty, is_same)), was.value.typed)
            } else if it.is_full {
                let value = self.add_unknown(entry, &it.name, &it.ty, model).typed;
                fields.push((it.name.clone(), value));
                value
            } else {
                Typed::fixed(self.decode(&it.ty, model))
            };

            self.define(it.variable, &it.ty, Value { model, typed });
            if !it.is_full {
                let mut empty = self.binding(it.variable);
                empty.has_value = false;
                self.rebind(&empty);
                self.note_moved(self.function.places().of(it.variable));
            }
        }

        if let Some(clause) = postcondition {
            self.add_fact(
                entry,
                "ensures",
                Typed::apply(x, clause, &[before, Typed::record(x, &fields)]).raised(x),
                x.field(ensured, "1"),
            );
        }
        same
    }

    fn note_hypothesis(&mut self, name: &str) {
        let Some(written) = self.written else {
            self.refuse("a statement that has no step, in a function that nobody wrote");
            return;
        };
        let noted = &mut self.resources.hands.hypotheses;
        if !noted.iter().any(|it| it.0.as_str() == name) {
            noted.push((String::from(name), written.start));
        }
    }

    /// A slot's lifetimes are positions in `regions`, which grows.
    fn slots(
        &mut self,
        all: &[Slot<'a>],
        rest: Option<Hole>,
        regions: &mut Vec<Expr<'a>>,
    ) -> Expr<'a> {
        let (x, mut slots) = (self.exprs, Vec::new());
        for it in all {
            let mut positions = Vec::new();
            for region in &self.lifetimes_in(&it.ty) {
                if !self.keys_in(*region).is_empty() && !regions.contains(region) {
                    regions.push(*region);
                }
                positions.push(x.number(
                    regions
                        .iter()
                        .position(|other| *other == *region)
                        .map_or(0, |found| plus(count(found), 1)),
                ));
            }

            self.note_hypothesis(&it.name);
            let name = x.global(
                &self.modules.needs,
                &self.written_name(&format!("hypothesis-{}", it.name)),
            );
            let scheme = x.call(
                "scheme",
                &[x.number(self.type_number(&it.ty)), x.list(&positions)],
            );
            slots.push(x.call(
                "a_slot",
                &[
                    name,
                    self.local(it.variable),
                    x.truth(!self.is_in_local(it.variable)),
                    x.truth(it.is_full),
                    scheme,
                ],
            ));
        }

        if let Some(number) = rest {
            slots.push(x.call("ghost_slot", &[self.rest_variable(), x.at(number)]));
        }
        x.list(&slots)
    }

    pub(crate) fn keep_all(&mut self) -> Expr<'a> {
        self.keep_others(&[])
    }

    /// Lists the other locals that are in use, and discards whatever else the checker may still have.
    fn keep_others(&mut self, inputs: &[Slot<'a>]) -> Expr<'a> {
        let (x, mut kept, mut handed) = (self.exprs, Vec::new(), Vec::new());
        if self.is_async() {
            // The pointers to the frame and the context.
            kept.extend_from_slice(&[x.number(0), x.number(1)]);
        }
        for it in &self.state.variables {
            if inputs.iter().any(|slot| slot.variable == it.variable) {
                handed.push(self.local(it.variable))
            } else {
                kept.push(self.local(it.variable))
            }
        }
        for place in &self.function.flagged() {
            if self
                .state
                .binding(self.function.places().root(*place))
                .is_some()
                && let Some(flag) = self.flag_local(*place)
            {
                kept.push(flag);
            }
        }

        let end = if self.openings.here().is_some() {
            self.first_ghost()
        } else {
            self.scratch(FIRST_ELEMENT)
        };
        for local in 0..end {
            if !kept.contains(&x.number(local)) && !handed.contains(&x.number(local)) {
                self.step("discard", &[x.number(local)]);
            }
        }
        x.list(&kept)
    }

    // The author's clauses

    fn own_arguments(&self, is_decoded: bool) -> Typed<'a> {
        let mut fields = Vec::new();
        for it in &self.state.parameters {
            fields.push((
                self.parameter_name(it.variable),
                if is_decoded {
                    Typed::fixed(it.original.decoded)
                } else {
                    it.original.typed
                },
            ));
        }
        Typed::record(self.exprs, &fields)
    }

    fn declare_hand_clauses(
        &mut self,
        hand: &Hand<'a>,
        has_ensures: bool,
        sees_rest: bool,
    ) -> (Expr<'a>, Option<Expr<'a>>) {
        let (x, name, claim) = (
            self.exprs,
            hand.name.as_str(),
            self.exprs.add(Node::OwnUniverse),
        );
        let mut old = vec![(
            x.common("args"),
            self.asked.parts.ty(x, self.state.arguments)
        )];
        for it in hand.inputs.iter().filter(|it| it.is_full) {
            old.push((x.fresh(&it.name), self.value_type(&it.ty)));
        }
        if sees_rest {
            old.push((x.fresh("rest"), x.library("Model")));
        }
        if !has_ensures {
            return (
                self.declare_given(&format!("{name}-requires"), &old, claim),
                None,
            );
        }

        let mut new: Vec<(Binder<'a>, Expr<'a>)> = Vec::new();
        for it in hand
            .outputs
            .iter()
            .filter(|it| it.is_full && it.same_as.is_none())
        {
            new.push((x.fresh(&it.name), self.value_type(&it.ty)));
        }
        let changed = self.declare_plain(
            &format!("{name}-changed"),
            Role::Given,
            x.add(Node::UniverseAboveLevel(0)),
            x.record(Braces::Declared, &new),
        );
        let inputs = self.declare_plain(
            &format!("{name}-inputs"),
            Role::Given,
            x.add(Node::UniverseAboveLevel(0)),
            x.record(Braces::Declared, &old),
        );

        let clauses = [
            (x.fresh("requires"), x.arrow(inputs, claim)),
            (x.fresh("ensures"), x.arrow(inputs, x.arrow(changed, claim))),
        ];
        let ty = self.declare_plain(
            &format!("{name}-given"),
            Role::Given,
            x.add(Node::UniverseAboveBothLevels),
            x.record(Braces::Declared, &clauses),
        );
        let (modules, own_name) = (self.modules, self.written_name(name));
        let given = self.at_generics(x.global(&modules.invariants, &own_name));
        self.check_given(&format!("{name}-given-check"), ty, given);
        (x.field(given, "requires"), Some(x.field(given, "ensures")))
    }

    /// As the checker's `CallClauses`, which are about models.
    fn hand_clauses(
        &self,
        hand: &Hand<'a>,
        precondition: Expr<'a>,
        postcondition: Option<Expr<'a>>,
        sees_rest: bool,
    ) -> Expr<'a> {
        let (x, mut old) = (
            self.exprs,
            vec![(String::from("args"), self.own_arguments(true))],
        );
        for (position, it) in hand.inputs.iter().enumerate().filter(|it| it.1.is_full) {
            let ty = self.at_static(&it.ty);
            old.push((
                it.name.clone(),
                Typed::fixed(self.decode(&ty, listed_at(x, x.the("old"), count(position)))),
            ));
        }

        if sees_rest {
            old.push((
                String::from("rest"),
                Typed::fixed(listed_at(x, x.the("old"), count(hand.inputs.len()))),
            ));
        }

        let (mut new, mut now, mut then) = (Vec::new(), Vec::new(), Vec::new());
        for (position, it) in hand.outputs.iter().enumerate().filter(|it| it.1.is_full) {
            let (ty, model) = (
                self.at_static(&it.ty),
                listed_at(x, x.the("new"), count(position)),
            );
            if let Some(input) = it.same_as {
                now.push(model);
                then.push(listed_at(x, x.the("old"), input));
            } else {
                new.push((it.name.clone(), Typed::fixed(self.decode(&ty, model))));
            }
        }
        if self.has_rest() {
            now.push(listed_at(x, x.the("new"), count(hand.outputs.len())));
            then.push(hand.rest_model);
        }

        let before = Typed::record(x, &old).term;
        let same = x.call(
            "Equal",
            &[
                x.library("Model"),
                self.models_of(&now),
                self.models_of(&then),
            ],
        );
        let ensured = postcondition.map_or(x.library("Trivial"), |clause| {
            x.raised(x.apply(clause, &[before, Typed::record(x, &new).term]))
        });
        let mut passed = x.library("Trivial");
        for (position, input) in hand.inputs.iter().enumerate().rev() {
            if let Some(it) = self.state.as_handed(input.variable) {
                let is = x.call(
                    "Equal",
                    &[
                        x.library("Model"),
                        listed_at(x, x.the("old"), count(position)),
                        self.parameter_model(it),
                    ],
                );
                passed = x.call("Both", &[is, passed]);
            }
        }

        let required = x.apply(precondition, &[before]);
        let required = x.function(
            &["ends", "old"],
            if self.is_starred() {
                x.call("Both", &[passed, required])
            } else {
                x.raised(required)
            },
        );
        x.call(
            "call_clauses",
            &[
                required,
                x.function(&["ends", "old", "new"], x.call("Both", &[same, ensured])),
            ],
        )
    }

    fn models_of(&self, all: &[Expr<'a>]) -> Expr<'a> {
        self.exprs.call("listed", &[self.exprs.list(all)])
    }
}
