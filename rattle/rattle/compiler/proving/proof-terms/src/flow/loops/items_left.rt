// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `for` that is given no measure ends by how many items it has left.
//!
//! An iterator says that by its `remaining`. The author shows that this starts out finite, and the
//! member's own law does the rest. A range of integers that is written out leaves nothing to show.

use super::unnamed::{counted, first_borrowed};
use super::{Clause, Loop};
use crate::builder::{Builder, Measure};
use crate::certificate::known::{Entry, Part};
use crate::handles::{Body, Callee, Function, Place, Statement, Ty, Variable};
use crate::items::Member;
use crate::terms::expr::{Expr, Node};
use statements::Library;
use types::{Head, IntTy, Scalar, TraitRef};

/// The part of the loop's entry that says so of its iterator.
pub(super) const IS_FINITE: &str = "is-finite";

#[derive(Clone, Copy)]
pub(super) enum ItemsLeft<'a> {
    InRange(Counting<'a>),
    InIterator(Iterating<'a>),
}

#[derive(Clone, Copy)]
pub(super) struct Counting<'a> {
    pub(super) counter: Variable<'a>,
    pub(super) end: Variable<'a>,
    pub(super) int: IntTy,
}

#[derive(Clone, Copy)]
pub(super) struct Iterating<'a> {
    iterator: Variable<'a>,
    /// Those of its impl of `Iterator`.
    members: Expr<'a>,
    /// The least count that isn't finite.
    endless: Expr<'a>,
}

/// The call of `next` that begins a turn.
#[derive(Clone, Copy)]
struct Next<'a> {
    iterator: Variable<'a>,
    witness: Ty<'a>,
    of: TraitRef<'a>,
    member: Member<'a>,
}

fn first_call<'a>(function: Function<'a>, turn: Body<'a>) -> Option<Callee<'a>> {
    for point in turn.points() {
        if let Statement::Call(_, callee, _) = function.statement(point) {
            return Some(function.callee(callee));
        }
    }
    None
}

fn items_left<'a>(measure: &Option<Clause<'a>>) -> Option<ItemsLeft<'a>> {
    measure.as_ref()?.items_left
}

impl<'a> Builder<'a> {
    // Which loops have it

    /// Whether it has a loop, and none needs a measure from the author.
    pub(super) fn has_only_for_loops(&self) -> bool {
        let mut has_one = false;
        for point in self.function.body().points() {
            if let Statement::Loop(turn) = self.function.statement(point) {
                if self.next_in(turn).is_none() && self.counting_in(turn).is_none() {
                    return false;
                }
                has_one = true;
            }
        }
        has_one
    }

    fn next_in(&self, turn: Body<'a>) -> Option<Next<'a>> {
        let iterator = self.kept_by_a_for(first_borrowed(self.function, turn)?)?;
        match first_call(self.function, turn)? {
            Callee::Method {
                witness,
                of,
                member,
                ..
            } => Some(Next {
                iterator,
                witness,
                of,
                member,
            }),
            _ => None,
        }
    }

    pub(super) fn counting_in(&self, turn: Body<'a>) -> Option<Counting<'a>> {
        let (counter, end) = counted(self.function, turn)?;
        let ty = self.function.declaration(self.kept_by_a_for(end)?).ty;
        match self.function.table().head(ty) {
            Head::Scalar(Scalar::Int(int)) => Some(Counting { counter, end, int }),
            _ => None,
        }
    }

    fn kept_by_a_for(&self, variable: Variable<'a>) -> Option<Variable<'a>> {
        for (kept, _) in &self.walk.unnamed {
            if *kept == variable {
                return Some(variable);
            }
        }
        None
    }

    /// Either the author gives nothing for the function, or a record with just the loop's invariant.
    fn leaves_out_measure(&self, name: &str) -> bool {
        let field = format!("{}.{name}", self.name);
        !self.has_given()
            || self.is_declared(&field) && !self.is_declared(&format!("{field}-measure"))
    }

    // The measure

    pub(super) fn measure_by_items(&mut self, name: &str, turn: Body<'a>) -> Option<Clause<'a>> {
        if !self.is_total() || !self.leaves_out_measure(name) {
            return None;
        }

        let (x, mut variables, mut bound) = (self.exprs, Vec::new(), None);
        let left = if let Some(next) = self.next_in(turn) {
            let witness = self.general_witness(next.witness, next.member);
            let specs = Library::Specs.path(next.of.item().krate());
            let ending = specs.child("Traits").child("Iterator").child("Ending");
            let endless = x.global(&ending, "endless");
            bound = Some(endless);
            ItemsLeft::InIterator(Iterating {
                iterator: next.iterator,
                members: self.goal_members(&witness),
                endless,
            })
        } else {
            let it = self.counting_in(turn)?;
            variables.push((String::from("counter"), self.binding(it.counter)));
            variables.push((String::from("end"), self.binding(it.end)));
            ItemsLeft::InRange(it)
        };
        Some(Clause {
            function: self.counter_of(left),
            variables,
            flags: Vec::new(),
            opened: Vec::new(),
            initial: Vec::new(),
            settled: None,
            bound,
            items_left: Some(left),
        })
    }

    /// A function of the counter and the end, or of the iterator.
    fn counter_of(&self, left: ItemsLeft<'a>) -> Expr<'a> {
        let x = self.exprs;
        match left {
            ItemsLeft::InRange(it) if it.int.is_signed() => x.library("integers_between"),
            ItemsLeft::InRange(_) => x.library("naturals_between"),
            ItemsLeft::InIterator(it) => x.field(x.field(it.members, "remaining"), "at_most"),
        }
    }

    pub(super) fn term_now(&self, variable: Variable<'a>) -> Expr<'a> {
        self.value_of(&self.state, variable).typed.term
    }

    fn remaining_now(&self, it: Iterating<'a>) -> Expr<'a> {
        let at_most = self.counter_of(ItemsLeft::InIterator(it));
        self.exprs.apply(at_most, &[self.term_now(it.iterator)])
    }

    /// An iterator's measure reads all of it, even if it is a reference. Its `is_size` is still to be shown.
    pub(super) fn iterators_measure(&self, measure: &Clause<'a>) -> Option<Measure<'a>> {
        let ItemsLeft::InIterator(it) = measure.items_left? else {
            return None;
        };
        Some(Measure {
            term: self.remaining_now(it),
            has_suspended: None,
            bound: measure.bound,
            is_size: self.exprs.unit(),
        })
    }

    // What the head knows

    fn is_finite_now(&self, it: Iterating<'a>) -> Expr<'a> {
        let x = self.exprs;
        let claim = x.call("NaturalLess", &[self.remaining_now(it), it.endless]);
        match self.reason_to_end() {
            Some(reason) => x.call("Entails", &[reason, claim]),
            None => claim,
        }
    }

    pub(super) fn keep_finite(&mut self, entry: Entry<'a>, measure: &Option<Clause<'a>>) {
        if let Some(ItemsLeft::InIterator(it)) = items_left(measure) {
            let (claim, witness) = (self.is_finite_now(it), self.exprs.unit());
            self.add_part(entry, IS_FINITE, claim, witness);
        }
    }

    /// That part of the head's entry. Only the way into the first turn has a goal.
    pub(super) fn show_finite(&mut self, it: &Loop<'a>) -> Option<Expr<'a>> {
        let (x, ItemsLeft::InIterator(own)) = (self.exprs, items_left(&it.measure)?) else {
            return None;
        };
        Some(match self.stays_finite(it, own) {
            Some(proof) => self.given_reason(proof),
            None => {
                let claim = self.is_finite_now(own);
                let answer = self.answer(&format!("{}-finite", it.name), claim);
                x.convert(claim, answer, false)
            }
        })
    }

    /// That the first turn's measure is within its bound, from that part.
    pub(super) fn starts_finite(
        &self,
        it: &Loop<'a>,
        finite: Option<Expr<'a>>,
    ) -> Option<Expr<'a>> {
        let (x, ItemsLeft::InIterator(own)) = (self.exprs, items_left(&it.measure)?) else {
            return None;
        };
        let mut proof = x.convert(self.is_finite_now(own), finite?, true);
        if !self.has_reason_to_end() {
            proof = x.constantly(proof);
        }
        Some(x.call("countdown_begins_below", &[proof]))
    }

    /// The places whose facts a turn begins with. A counter doesn't wrap because its end is in range.
    pub(super) fn places_at_head(&self, it: &Loop<'a>) -> Vec<Place<'a>> {
        let mut places = it.changed.clone();
        if let Some(ItemsLeft::InRange(own)) = items_left(&it.measure) {
            places.push(self.function.places().of(own.end));
        }
        places
    }

    /// A note for a loop's `-finite` goal.
    pub(crate) fn finite_text(&self, goal: &str) -> String {
        match goal.strip_suffix("-finite") {
            Some(name) =>
                format!("  -- if the iterator has no `remaining`, give the loop `{name}-measure`\n"),
            None => String::new(),
        }
    }

    // A turn leaves fewer

    /// Gives the `-smaller` goal at this position its default answer.
    pub(super) fn answer_smaller(&mut self, it: &Loop<'a>, position: usize, old: Measure<'a>) {
        let found = match items_left(&it.measure) {
            Some(ItemsLeft::InRange(own)) => self.counts_on(it, own),
            Some(ItemsLeft::InIterator(own)) => self.shrinks(it, own),
            None => None,
        };
        if let (x, Some(mut proof)) = (self.exprs, found) {
            if old.has_suspended.is_some() {
                proof = x.constantly(proof);
            }
            let answer = x.function(&["before"], self.given_reason(proof));
            self.set_default_answer(position, answer);
        }
    }

    /// Binds `reason`, if the function has one to end.
    fn given_reason(&self, proof: Expr<'a>) -> Expr<'a> {
        match self.reason_to_end() {
            Some(_) => self.exprs.function(&["reason"], proof),
            None => proof,
        }
    }

    fn counts_on(&self, it: &Loop<'a>, own: Counting<'a>) -> Option<Expr<'a>> {
        let (x, scalar) = (self.exprs, Scalar::Int(own.int));
        let old = self.value_of(&it.head, own.counter).typed;
        let (end, new) = (
            self.value_of(&it.head, own.end).typed,
            self.term_now(own.counter),
        );
        let lemma = if own.int.is_signed() {
            let fits = self.known_proof(self.in_range(scalar, old).term)?;
            let ty = self.int_ty(own.int).term;
            x.call("fewer_integers", &[ty, old.term, fits])
        } else {
            let limit = self.unsigned_limit(own.int).term;
            x.call("fewer_naturals", &[limit, old.term])
        };
        let fits = self.known_proof(self.in_range(scalar, end).term)?;
        Some(x.apply(
            x.apply(lemma, &[end.term, new, fits]),
            &self.counts_one(it, own)?,
        ))
    }

    /// That the turn began with its counter below the end, and that the counter is now the next number.
    pub(super) fn counts_one(&self, it: &Loop<'a>, own: Counting<'a>) -> Option<[Expr<'a>; 2]> {
        let x = self.exprs;
        let is_next = match x.node(self.term_now(own.counter)) {
            Node::Known(entry, _) => self.part_named(entry, "is")?,
            _ => x.refl(),
        };
        let less = if own.int.is_signed() {
            "IntegerLess"
        } else {
            "NaturalLess"
        };
        let sides = [
            self.value_of(&it.head, own.counter).typed.term,
            self.value_of(&it.head, own.end).typed.term,
        ];
        Some([self.known_proof(x.call(less, &sides))?, is_next])
    }

    fn was_finite(&self, it: &Loop<'a>) -> Option<Expr<'a>> {
        let (x, fact) = (self.exprs, self.part_named(it.entry, IS_FINITE)?);
        Some(match self.reason_to_end() {
            Some(_) => x.apply(fact, &[x.the("reason")]),
            None => fact,
        })
    }

    /// There is none before the first turn.
    fn stays_finite(&self, it: &Loop<'a>, own: Iterating<'a>) -> Option<Expr<'a>> {
        let at_most = self.counter_of(ItemsLeft::InIterator(own));
        let (x, old) = (self.exprs, self.value_of(&it.head, own.iterator).typed.term);
        let counts = [
            self.remaining_now(own),
            x.apply(at_most, &[old]),
            own.endless,
        ];
        let proofs = [self.shrinks(it, own)?, self.was_finite(it)?];
        Some(x.apply(x.call("stays_below", &counts), &proofs))
    }

    fn shrinks(&self, it: &Loop<'a>, own: Iterating<'a>) -> Option<Expr<'a>> {
        let call = self.first_entry_after(it.entry, "next")?;
        let (x, arm) = (self.exprs, self.first_entry_after(call, "in-Some")?);
        let old = self.value_of(&it.head, own.iterator).typed.term;
        let (item, new) = (
            self.part_named(arm, "field-0")?,
            self.term_now(own.iterator),
        );

        // With no cut since the arm, its equation is a λ, which needs a type to be applied.
        let is_some = self.find_part(arm, "is")?;
        let result = x.on(x.call("as_typed", &[is_some.ty, is_some.term]));
        let step = x.apply(x.field(own.members, "next_gives"), &[old, result, new]);
        let yields = x.call(
            "forward",
            &[x.along(step), self.part_named(call, "ensures")?],
        );
        let law = x.field(x.field(own.members, "remaining"), "shrinks");
        Some(x.apply(law, &[old, item, new, yields, self.was_finite(it)?]))
    }

    /// On this path, by how its name starts.
    fn first_entry_after(&self, earlier: Entry<'a>, start: &str) -> Option<Entry<'a>> {
        for entry in &self.state.entries() {
            if entry.number > earlier.number
                && self.exprs.text(entry.binder.name).starts_with(start)
            {
                return Some(*entry);
            }
        }
        None
    }

    pub(super) fn part_named(&self, entry: Entry<'a>, name: &str) -> Option<Expr<'a>> {
        Some(self.find_part(entry, name)?.term)
    }

    fn find_part(&self, entry: Entry<'a>, name: &str) -> Option<&Part<'a>> {
        let word = self.exprs.word(name);
        for part in self.asked.parts.of(entry) {
            if part.binder.name == word {
                return Some(part);
            }
        }
        None
    }
}
