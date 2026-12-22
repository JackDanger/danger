// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A slice's pattern tests the length once, and has no goals.
//!
//! Each bound that it needs follows from the tests of that length against literals. Those are in the
//! record that goals see, so they need no state of their own, and outlast any cut.

pub(crate) mod splits;

use crate::builder::{Builder, State};
use crate::certificate::known::{Entry, Part, Record};
use crate::flow::joins::unused_name;
use crate::ownership::values::Typed;
use crate::terms::expr::{Binder, Expr, Exprs, Node};

const LEAST: &str = "least_length";

/// That a length is at least `count`.
#[derive(Clone, Copy)]
struct Least<'a> {
    length: Expr<'a>,
    count: u64,
    proof: Expr<'a>,
}

/// What a fact says of a length.
#[derive(Clone, Copy)]
enum Tested<'a> {
    AtLeast(u64),
    Is(u64),
    IsNot(u64),
    /// With the list of a switch's keys.
    IsNoneOf(Expr<'a>),
}

/// How many elements lie between this one and an end.
#[derive(Clone, Copy)]
enum Offset {
    FromStart(u64),
    FromEnd(u64),
}

/// An index that the tests show to be in bounds.
#[derive(Clone, Copy)]
pub(crate) struct Position<'a> {
    offset: Offset,
    /// That the length is more than the offset.
    is_long: Expr<'a>,
    pub(crate) is_inside: Expr<'a>,
}

/// An element that goals have a name for.
#[derive(Clone, Copy)]
struct Item<'a> {
    index: Expr<'a>,
    value: Expr<'a>,
    proof: Expr<'a>,
}

/// A part of a join's entry.
#[derive(Clone, Copy)]
pub(crate) struct KeptLeast<'a> {
    name: Binder<'a>,
    length: Expr<'a>,
    count: u64,
}

fn number<'a>(x: &'a Exprs, value: u64) -> Expr<'a> {
    x.add(Node::Number(value))
}

fn literal<'a>(x: &'a Exprs, term: Expr<'a>) -> Option<u64> {
    match x.node(term) {
        Node::Number(value) => Some(value),
        _ => None,
    }
}

fn is_at_least<'a>(x: &'a Exprs, length: Expr<'a>, count: u64) -> Expr<'a> {
    x.call("NaturalAtMost", &[number(x, count), length])
}

/// The number that a fact compares with literals, and what it says of it.
fn read_test<'a>(x: &'a Exprs, part: &Part<'a>) -> Option<(Expr<'a>, Tested<'a>)> {
    if let Some((count, length)) = x.split(part.ty, "NaturalAtMost") {
        return Some((length, Tested::AtLeast(literal(x, count)?)));
    }
    let Node::Apply(relation, last) = x.node(part.ty) else {
        return None;
    };
    if let Some((_, length)) = x.split(relation, "Equal") {
        return Some((length, Tested::Is(literal(x, last)?)));
    }
    if let Some((_, length)) = x.split(relation, "Unequal") {
        return Some((length, Tested::IsNot(literal(x, last)?)));
    }
    let (_, keys) = x.split(relation, "IsNoneOf")?;
    Some((last, Tested::IsNoneOf(keys)))
}

fn read_offset<'a>(x: &'a Exprs, index: Expr<'a>, length: Expr<'a>) -> Option<Offset> {
    match x.split(index, "natural_sub") {
        Some((from, less)) if from == length => Some(Offset::FromEnd(literal(x, less)?.checked_sub(
            1,
        )?)),
        _ => Some(Offset::FromStart(literal(x, index)?)),
    }
}

/// Of the numbers that a length isn't, each with its proof.
fn ruling_out<'a>(others: &[(u64, Expr<'a>)], count: u64) -> Option<Expr<'a>> {
    Some(others.iter().find(|it| it.0 == count)?.1)
}

impl<'a> Least<'a> {
    /// That the length is at least this.
    fn shows(self, x: &'a Exprs, count: u64) -> Option<Expr<'a>> {
        if count >= self.count {
            return (count == self.count).then_some(self.proof);
        }
        let (fewer, least) = (number(x, count), number(x, self.count));
        Some(x.call(
            "at_least_fewer",
            &[fewer, least, self.length, x.refl(), self.proof],
        ))
    }

    fn raised_to(self, count: u64, proof: Expr<'a>) -> Self {
        if count <= self.count {
            return self;
        }
        Least {
            length: self.length,
            count,
            proof,
        }
    }
}

impl<'a> Builder<'a> {
    /// The least that the tests allow.
    fn least(&self, state: &State<'a>, length: Expr<'a>) -> Least<'a> {
        let (x, mut others) = (self.exprs, Vec::new());
        let mut least = Least {
            length,
            count: 0,
            proof: x.call("at_least_zero", &[length]),
        };
        for &(subject, test, fact) in &self.tests_in(&state.entries()) {
            match test {
                _ if subject != length => {}
                Tested::AtLeast(count) => least = least.raised_to(count, fact),
                Tested::Is(count) => {
                    let proof = x.call("at_least_equal", &[number(x, count), length, fact]);
                    least = least.raised_to(count, proof);
                }
                Tested::IsNot(count) => others.push((count, fact)),
                Tested::IsNoneOf(keys) => add_keys(x, keys, fact, &mut others),
            }
        }

        while let Some(differs) = ruling_out(&others, least.count)
            && let Some(next) = least.count.checked_add(1)
        {
            let arguments = [number(x, least.count), length, least.proof, differs];
            least = least.raised_to(next, x.call("at_least_next", &arguments));
        }
        least
    }

    /// Each has its length, what it says and its proof.
    fn tests_in(&self, entries: &[Entry<'a>]) -> Vec<(Expr<'a>, Tested<'a>, Expr<'a>)> {
        let (x, mut tests) = (self.exprs, Vec::new());
        for entry in entries {
            for part in self.asked.parts.of(*entry) {
                if let Some((length, test)) = read_test(x, part)
                    && x.split(length, "length_in").is_some()
                {
                    tests.push((length, test, part.term));
                }
            }
        }
        tests
    }

    /// That a literal may be subtracted from a length, as the checker asks it.
    pub(crate) fn may_count_back(&self, length: Typed<'a>, count: u64) -> Option<Expr<'a>> {
        let x = self.exprs;
        x.split(length.term, "length_in")?;
        let proof = self.least(&self.state, length.term).shows(x, count)?;
        let sides = [Typed::fixed(number(x, count)), length];
        Some(Typed::apply(x, x.library("NaturalAtMost"), &sides).backward(x, proof))
    }

    // Elements

    pub(crate) fn tested_position(
        &self,
        index: Expr<'a>,
        length: Expr<'a>,
    ) -> Option<Position<'a>> {
        let x = self.exprs;
        x.split(length, "length_in")?;
        let offset = read_offset(x, index, length)?;
        let (lemma, count) = match offset {
            Offset::FromStart(count) => (x.library("inside_from_start"), count),
            Offset::FromEnd(count) => (x.library("inside_from_end"), count),
        };
        let is_long = self
            .least(&self.state, length)
            .shows(x, count.checked_add(1)?)?;
        Some(Position {
            offset,
            is_long,
            is_inside: x.apply(lemma, &[number(x, count), length, is_long]),
        })
    }

    fn items_of(&self, ty: Expr<'a>, list: Expr<'a>) -> Vec<Item<'a>> {
        let (x, mut items) = (self.exprs, Vec::new());
        let wanted = x.call("IsItem", &[ty, list]);
        for entry in &self.state.entries() {
            for part in self.asked.parts.of(*entry) {
                if let Node::Apply(at_index, value) = x.node(part.ty)
                    && let Node::Apply(of_list, index) = x.node(at_index)
                    && of_list == wanted
                {
                    items.push(Item {
                        index,
                        value,
                        proof: part.term,
                    });
                }
            }
        }
        items
    }

    /// An element that is reached again keeps its name. `at` is the type, the list and the index, and
    /// `is_item` says that `decoded` is there.
    pub(crate) fn earlier_item(
        &self,
        at: [Expr<'a>; 3],
        decoded: Expr<'a>,
        is_item: Expr<'a>,
    ) -> Option<Typed<'a>> {
        let (x, [ty, list, index]) = (self.exprs, at);
        let items = self.items_of(ty, list);
        let it = *items.iter().find(|it| it.index == index)?;
        let arguments = [ty, list, index, decoded, it.value, is_item, it.proof];
        Some(Typed {
            term: it.value,
            path: x.on(x.call("same_item", &arguments)),
        })
    }

    /// Adds `starts`: that the list from this element on is the element and then the rest.
    pub(crate) fn note_start(
        &mut self,
        entry: Entry<'a>,
        position: Position<'a>,
        at: [Expr<'a>; 3],
        item: Expr<'a>,
        is_item: Expr<'a>,
    ) {
        let (x, [ty, list, index]) = (self.exprs, at);
        let (rest, proof) = match position.offset {
            Offset::FromStart(count) => (
                x.call("drop", &[number(x, count.saturating_add(1)), list]),
                x.call("starts_with_item", &[ty, list, index, item, is_item]),
            ),
            Offset::FromEnd(0) => (
                x.list(&[]),
                x.call(
                    "ends_with_item",
                    &[ty, list, item, position.is_long, is_item],
                ),
            ),
            Offset::FromEnd(count) => {
                let (length, offset) = (x.call("length_in", &[ty, list]), number(x, count));
                (
                    x.call("drop", &[x.call("natural_sub", &[length, offset]), list]),
                    x.call(
                        "starts_from_end",
                        &[ty, list, offset, item, position.is_long, is_item],
                    ),
                )
            }
        };
        let from_here = match position.offset {
            Offset::FromStart(0) => list,
            _ => x.call("drop", &[index, list]),
        };
        let sides = [
            x.call("ListOf", &[ty]),
            from_here,
            x.call("cons", &[item, rest]),
        ];
        self.add_part(entry, "starts", x.call("Equal", &sides), proof);
    }

    // Joins

    /// Adds `least_length` for each slice that every way in has found to be longer than was known.
    pub(crate) fn keep_least(
        &mut self,
        entry: Entry<'a>,
        before: &Record<'a>,
        ways: &[State<'a>],
    ) -> Vec<KeptLeast<'a>> {
        let (x, kept) = (self.exprs, self.least_to_keep(entry, before, ways));
        for it in &kept {
            let claim = is_at_least(x, it.length, it.count);
            self.add_part(entry, &x.text(it.name.name), claim, x.unit());
        }
        kept
    }

    fn least_to_keep(
        &self,
        entry: Entry<'a>,
        before: &Record<'a>,
        ways: &[State<'a>],
    ) -> Vec<KeptLeast<'a>> {
        let (x, mut seen, mut kept) = (self.exprs, Vec::new(), Vec::new());
        let Some(first) = ways.first() else {
            return kept;
        };
        let mut names = self.part_names(entry);
        for &(length, _, _) in &self.tests_in(&first.entries_after(Some(before.number))) {
            if seen.contains(&length) {
                continue;
            }
            seen.push(length);
            let count = self.least_of_all(ways, length);
            if count > self.least(&self.state, length).count {
                kept.push(KeptLeast {
                    name: x.common(&unused_name(LEAST, &mut names)),
                    length,
                    count,
                });
            }
        }
        kept
    }

    fn least_of_all(&self, ways: &[State<'a>], length: Expr<'a>) -> u64 {
        let mut count = u64::MAX;
        for way in ways {
            count = count.min(self.least(way, length).count);
        }
        count
    }

    /// Proves them on this way in.
    pub(crate) fn show_least(
        &self,
        kept: &[KeptLeast<'a>],
        facts: &mut Vec<(Binder<'a>, Expr<'a>)>,
    ) {
        for it in kept {
            if let Some(proof) = self
                .least(&self.state, it.length)
                .shows(self.exprs, it.count)
            {
                facts.push((it.name, proof));
            }
        }
    }
}

/// `fact` says that a length is none of the keys.
fn add_keys<'a>(
    x: &'a Exprs,
    mut keys: Expr<'a>,
    mut fact: Expr<'a>,
    others: &mut Vec<(u64, Expr<'a>)>,
) {
    while let Some((key, later)) = x.split(keys, "cons")
        && let Some(count) = literal(x, key)
    {
        others.push((count, x.field(fact, "0")));
        (keys, fact) = (later, x.field(fact, "1"));
    }
}
