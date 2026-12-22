// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pattern calls `core::slice::patterns` to bind its `..`, or to lend several parts at once.
//!
//! The tests meet the callee's `requires`, and what they found of a `&mut [T]` goes on to its parts.

pub(crate) mod variants;

use super::{Item, LEAST, Least, Offset, is_at_least, literal, number, read_offset};
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::certificate::known::Entry;
use crate::handles::{Callee, Operand, Rvalue, Statement, Variable};
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::{Expr, Exprs};
use crate::terms::instances::Type;
use base::ItemId;
use types::{FunctionRef, LangItem};

#[derive(Clone, Copy, PartialEq)]
#[total]
enum Kind {
    SharedMiddle,
    Middle,
    First,
    Last,
}

#[derive(Clone, Copy)]
struct Split<'a> {
    kind: Kind,
    /// How many elements it takes off each end.
    front: u64,
    back: u64,
    /// Those of the elements, and of the slice that is passed.
    ty: Expr<'a>,
    list: Expr<'a>,
    least: Least<'a>,
}

/// What a split leaves.
#[derive(Clone, Copy)]
struct Left<'a> {
    list: Expr<'a>,
    least: Least<'a>,
    /// The callee's clause `count`.
    adds_up: Expr<'a>,
    /// Its `IsPartAt`.
    is_part: Expr<'a>,
}

impl<'a> Split<'a> {
    fn left(self, x: &'a Exprs, returned: Expr<'a>, ensured: Expr<'a>) -> Option<Left<'a>> {
        let (taken, rest) = (
            x.field(x.field(returned, "0"), "old"),
            x.field(returned, "1"),
        );
        let (slice, lemma, given) = match self.kind {
            Kind::SharedMiddle => return None,
            Kind::Middle => (
                returned,
                x.library("part_in_middle"),
                vec![number(x, self.front), number(x, self.back)],
            ),
            Kind::First => (rest, x.library("part_after_first"), vec![taken]),
            Kind::Last => (rest, x.library("part_before_last"), vec![taken]),
        };
        let (list, adds_up) = (x.field(slice, "old"), x.field(ensured, "count"));
        let lemma = x.apply(x.apply(lemma, &[self.ty, self.list, list]), &given);

        let (all, fewer) = (self.least, self.front.checked_add(self.back)?);
        let (counts, length) = (
            x.call("at_least_left", &[number(x, all.count), number(x, fewer)]),
            x.call("length_in", &[self.ty, list]),
        );
        Some(Left {
            list,
            least: Least {
                length,
                count: all.count.checked_sub(fewer)?,
                proof: x.apply(counts, &[length, all.length, adds_up, all.proof]),
            },
            adds_up,
            is_part: x.apply(lemma, &[x.field(ensured, "before")]),
        })
    }

    /// The same element in what is left, if it is surely there.
    fn moved(self, x: &'a Exprs, left: Left<'a>, item: Item<'a>) -> Option<Item<'a>> {
        let lists = [self.ty, self.list, left.list, number(x, self.front)];
        let (index, offset, lemma) = match read_offset(x, item.index, self.least.length)? {
            Offset::FromStart(count) => {
                let offset = count.checked_sub(self.front)?;
                let given = [number(x, offset), item.value, left.is_part];
                let lemma = x.apply(x.call("left_from_start", &lists), &given);
                (number(x, offset), offset, lemma)
            }
            Offset::FromEnd(count) => {
                let (back, offset) = (number(x, self.back), count.checked_sub(self.back)?);
                let given = [
                    back,
                    number(x, offset),
                    item.value,
                    left.is_part,
                    left.adds_up,
                ];
                let lemma = x.apply(x.call("left_from_end", &lists), &given);
                let less = number(x, offset.checked_add(1)?);
                (
                    x.call("natural_sub", &[left.least.length, less]),
                    offset,
                    lemma,
                )
            }
        };
        let is_long = left.least.shows(x, offset.checked_add(1)?)?;
        Some(Item {
            index,
            value: item.value,
            proof: x.apply(lemma, &[is_long, item.proof]),
        })
    }

    /// That the element which it split off is this one.
    fn takes(
        self,
        x: &'a Exprs,
        pair: Expr<'a>,
        ensured: Expr<'a>,
        item: Item<'a>,
    ) -> Option<Expr<'a>> {
        let lemma = match (self.kind, read_offset(x, item.index, self.least.length)?) {
            (Kind::First, Offset::FromStart(0)) => x.library("first_is_item"),
            (Kind::Last, Offset::FromEnd(0)) => x.library("last_is_item"),
            _ => return None,
        };
        let before = x.field(ensured, "before");
        let (element, rest) = (x.field(pair, "0"), x.field(pair, "1"));
        let lists = x.apply(lemma, &[self.ty, self.list, x.field(rest, "old")]);
        Some(x.apply(
            lists,
            &[x.field(element, "old"), item.value, before, item.proof],
        ))
    }
}

impl<'a> Builder<'a> {
    /// Whether a pattern calls it to move elements out of an array. Its `requires` adds up three numbers.
    fn takes_from_array(&self, called: &Called<'a>) -> bool {
        let (item, lengths) = (called.function.item(), called.arguments.iter().skip(1));
        let core = ItemId::root(item.krate());
        for length in lengths {
            if !matches!(length.head, types::Head::Number(_)) {
                return false;
            }
        }
        matches!(item.name(), "take" | "take_several")
            && self.plan.items().lang(LangItem::RefSlice)
                == Some(core.child("slice").child("RefSlice"))
            && item.id() == core.child("patterns").child(item.name())
    }

    fn kind_of_split(&self, function: FunctionRef<'a>) -> Option<Kind> {
        let name = function.item().name();
        let kind = match name {
            "middle" => Kind::SharedMiddle,
            "middle_mut" => Kind::Middle,
            "split_first_mut" => Kind::First,
            "split_last_mut" => Kind::Last,
            _ => return None,
        };
        let core = function.item().krate();
        let slice = ItemId::root(core).child("slice");
        let is_in_core = self.plan.items().lang(LangItem::RefSlice)
            == Some(slice.child("RefSlice"));
        (is_in_core && function.id() == slice.child("patterns").child(name)).then_some(kind)
    }

    fn split_by(&self, called: &Called<'a>, values: &[Typed<'a>]) -> Option<Split<'a>> {
        let (x, kind) = (self.exprs, self.kind_of_split(called.function.declared)?);
        let (front, back) = match kind {
            Kind::First => (1, 0),
            Kind::Last => (0, 1),
            Kind::SharedMiddle | Kind::Middle => (
                literal(x, values.get(1)?.term)?,
                literal(x, values.get(2)?.term)?,
            ),
        };
        let time = if kind == Kind::SharedMiddle {
            "now"
        } else {
            "old"
        };
        let (ty, list) = (
            self.value_type(called.arguments.first()?),
            x.field(values.first()?.term, time),
        );
        Some(Split {
            kind,
            front,
            back,
            ty,
            list,
            least: self.least(&self.state, x.call("length_in", &[ty, list])),
        })
    }

    /// Proves its `requires`, as the checker asks it.
    pub(crate) fn split_fits(
        &self,
        called: &Called<'a>,
        values: &[Typed<'a>],
        claim: Typed<'a>,
    ) -> Option<Expr<'a>> {
        if self.takes_from_array(called) {
            return Some(self.exprs.convert(claim.term, self.exprs.refl(), true));
        }
        if let Some(proof) = self.models_fit(called, values) {
            return Some(proof);
        }
        let (x, split) = (self.exprs, self.split_by(called, values)?);
        let proof = split.least.shows(x, split.front.checked_add(split.back)?)?;
        Some(claim.backward(x, x.convert(claim.term, proof, true)))
    }

    /// After any call that ensures `claim`. Gives its result as later goals see it.
    pub(crate) fn note_split(
        &mut self,
        entry: Entry<'a>,
        called: &Called<'a>,
        values: &[Typed<'a>],
        returned: Value<'a>,
        claim: Expr<'a>,
    ) -> Value<'a> {
        let Some(split) = self.split_by(called, values) else {
            return returned;
        };
        let (x, Some(ensured)) = (self.exprs, self.known_proof(claim)) else {
            return returned;
        };
        let items = self.items_of(split.ty, split.list);
        if let Some(left) = split.left(x, returned.typed.term, ensured) {
            self.note_left(entry, split, left, &items);
        }

        for item in &items {
            if let Some(is_same) = split.takes(x, returned.typed.term, ensured, *item) {
                return Value {
                    model: returned.model,
                    typed: self.note_taken(entry, split.ty, returned.typed, item.value, is_same),
                };
            }
        }
        returned
    }

    fn note_left(
        &mut self,
        entry: Entry<'a>,
        split: Split<'a>,
        left: Left<'a>,
        items: &[Item<'a>],
    ) {
        let x = self.exprs;
        self.note_least(entry, left.least);
        for (position, item) in items.iter().enumerate() {
            if let Some(it) = split.moved(x, left, *item) {
                let claim = x.call("IsItem", &[split.ty, left.list, it.index, it.value]);
                self.add_part(entry, &format!("keeps-{position}"), claim, it.proof);
            }
        }
    }

    fn note_least(&mut self, entry: Entry<'a>, least: Least<'a>) {
        if least.count > 0 {
            let claim = is_at_least(self.exprs, least.length, least.count);
            self.add_part(entry, LEAST, claim, least.proof);
        }
    }

    /// Gives the pair that was returned, with the tested element behind its first reference.
    fn note_taken(
        &mut self,
        entry: Entry<'a>,
        ty: Expr<'a>,
        pair: Typed<'a>,
        tested: Expr<'a>,
        proof: Expr<'a>,
    ) -> Typed<'a> {
        let x = self.exprs;
        let reference = pair.field(x, "0");
        let claim = x.call("Equal", &[ty, x.field(reference.term, "old"), tested]);
        let old = Typed {
            term: tested,
            path: x.on(self.add_part(entry, "is_tested", claim, proof)),
        };
        let fields = [
            (String::from("old"), old),
            (String::from("new"), reference.field(x, "new")),
        ];
        Typed::tuple(x, &[Typed::record(x, &fields), pair.field(x, "1")])
    }

    // Arrays

    /// The temporary that has the slice after this statement. An `async fn` may put it in its frame.
    fn holder_after(&self, statement: Statement<'a>, slice: Variable<'a>) -> Variable<'a> {
        let is_passed = match statement {
            Statement::Write(_, Operand::Copy(from) | Operand::Move(from)) => from == slice,
            Statement::Assign(_, Rvalue::Read(from) | Rvalue::Take(from)) => {
                from == self.function.places().of(slice)
            }
            _ => false,
        };
        match self.receiver_of(statement) {
            Some(next) if is_passed => next,
            _ => slice,
        }
    }

    /// Or indexed in a temporary, since a pattern's last loan needs no split.
    fn is_split(&self, mut slice: Variable<'a>) -> bool {
        for point in self.function.body().points() {
            slice = self.holder_after(self.function.statement(point), slice);
            if let Statement::Call(_, callee, operands) = self.function.statement(point)
                && let Callee::Function(declared, _) = self.function.callee(callee)
                && self.kind_of_split(declared).is_some()
                && let Some(Operand::Copy(it) | Operand::Move(it)) = self
                    .function
                    .operands(operands)
                    .first()
                    .copied()
                && it == slice
            {
                return true;
            }
        }
        self.name_for_goals(slice).is_empty() && self.is_indexed(self.function.places().of(slice))
    }

    /// An array's pattern splits it as a slice, with no test. This runs before `array` becomes `slice`.
    pub(crate) fn note_array_length(
        &mut self,
        slice: Variable<'a>,
        array: Variable<'a>,
        element: &Type<'a>,
        count: Expr<'a>,
    ) {
        let x = self.exprs;
        if let Some(least) = literal(x, count)
            && self.is_split(slice)
        {
            let (it, place) = (self.binding(array), self.function.places().of(array));
            let time = if self.is_mut(place) { "old" } else { "now" };
            let length = self.length_of(element, it.value.typed.field(x, time));
            let claim = self.equation(x.library("Natural"), length, Typed::fixed(count));
            let is = claim.forward(x, self.recall_array_length(array, &it.ty));
            self.carry_from_end(length.term, least, x.call("as_typed", &[claim.term, is]));

            let (entry, proof) = (
                self.begin_entry("array"),
                x.call("at_least_equal", &[count, length.term, is]),
            );
            self.note_least(
                entry,
                Least {
                    length: length.term,
                    count: least,
                    proof,
                },
            );
        }
    }
}
