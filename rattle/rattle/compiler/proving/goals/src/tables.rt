// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The statics that hold impls' constants. `logic/checker/src/Proofs/Constants/Holding.antt` has the rules.

use crate::uses::{of_type, tuple_arity};
use crate::{Layout, Plan, duration_id, linking};
use antt::Term;
use base::ItemId;
use mir::{Constant, Constants};
use quote::{quote_id, quote_index, quote_wide};
use statements::{Named, take_from};
use types::{ItemKind, LangItem};

pub fn of_holding(name: &str) -> Term {
    let proofs = base::ItemPath::root("RattleChecker").child("Proofs");
    Term::global(&proofs.child("Constants").child("Holding"), name)
}

/// What waits for the readings of its parts. The numbers say how many those are.
#[derive(Drop)]
enum Part {
    Whole(Term),
    /// It takes one reading of all of them.
    Each(Term, usize),
    /// It takes one for each field, after none for each field of these earlier variants, and then these.
    Data(Term, Vec<usize>, usize, Vec<Term>),
}

impl<'a> Plan<'a> {
    /// The logic's `Reading` of a static's value.
    pub fn reading(&self, id: ItemId) -> Option<Term> {
        let (mut parts, mut pending) = (Vec::new(), vec![(id, self.values().value_in(id)?)]);
        while let Some((within, constant)) = pending.pop() {
            parts.push(self.part(within, constant, &mut pending)?);
        }

        let mut readings = Vec::new();
        while let Some(part) = parts.pop() {
            let reading = match part {
                Part::Whole(reading) => reading,
                Part::Each(rule, count) => rule.apply(any_of(last(&mut readings, count))),
                Part::Data(rule, earlier, count, more) => {
                    let fields = last(&mut readings, count);
                    statements::apply_all(rule.apply(variants(&earlier, fields)), more)
                }
            };
            readings.push(reading);
        }
        readings.pop()
    }

    fn part<'v>(
        &'v self,
        within: ItemId,
        constant: Constant<'v>,
        pending: &mut Vec<(ItemId, Constant<'v>)>,
    ) -> Option<Part> {
        let (values, model) = (self.values(), self.valid_model(within, &constant));
        match constant {
            Constant::Scalar(..) => Some(Part::Whole(by_refl(of_holding("scalar_reading"), 1))),
            Constant::Static(target, 0) => {
                pending.push((target, values.value_in(target)?));
                let rule = of_holding("reference_reading").apply(self.declared(target)?.mir());
                Some(Part::Each(by_refl(rule, 2), 1))
            }
            Constant::Repeat(_, count, element) => {
                pending.push((within, element.get()));
                Some(Part::Each(array_rule(count), 1))
            }
            Constant::Aggregate(ty, variant, mut fields) => match values.layout(within, ty)? {
                Layout::Array => {
                    let rule = array_rule(fields.len() as u64);
                    Some(Part::Each(rule, add_elements(within, fields, pending)))
                }
                Layout::Slice => self.slice_part(fields.next()?, pending),
                Layout::Fields(id) if let Some(allows) = values.integers_of(id) => {
                    let rule = of_holding("integer_reading").apply(allows);
                    Some(Part::Whole(by_refl(rule, 2)))
                }
                Layout::Fields(id) => {
                    let count = fields.len();
                    for field in fields {
                        pending.push((within, field));
                    }
                    self.data_part(id, variant, count, model)
                }
            },
            _ => None,
        }
    }

    /// The model of a string or a `Duration`, with the proof of its invariant.
    fn valid_model<'v>(&'v self, within: ItemId, constant: &Constant<'v>) -> Option<(Term, Named)> {
        let Constant::Aggregate(ty, _, fields) = constant else {
            return None;
        };
        let Layout::Fields(id) = self.values().layout(within, *ty)? else {
            return None;
        };
        let holds = if self.items().lang(LangItem::RefStr) == Some(id) {
            Named::new().with("is_utf8", linking("refl"))
        } else if self.values().is_string(id) {
            Named::new().with("is_terminated", linking("refl"))
        } else if id == duration_id() {
            Named::new().with("is_normal", below_a_second(fields.clone())?)
        } else {
            return None;
        };
        Some((self.values().model(within, constant)?, holds))
    }

    fn slice_part<'v>(
        &'v self,
        start: Constant<'v>,
        pending: &mut Vec<(ItemId, Constant<'v>)>,
    ) -> Option<Part> {
        let Constant::Static(target, 0) = start else {
            return None;
        };
        let count = match self.values().value_in(target)? {
            Constant::Aggregate(_, _, elements) => add_elements(target, elements, pending),
            Constant::Repeat(_, _, element) => {
                pending.push((target, element.get()));
                1
            }
            _ => return None,
        };
        let rule = of_holding("slice_reading")
            .apply(too_many())
            .apply(self.declared(target)?.mir())
            .apply(uses_slices());
        Some(Part::Each(by_refl(rule, 2), count))
    }

    fn data_part(
        &self,
        id: ItemId,
        variant: u32,
        count: usize,
        model: Option<(Term, Named)>,
    ) -> Option<Part> {
        let mut earlier = Vec::new();
        let data_type = match tuple_arity(id) {
            Some(arity) => quote::cite("RattleDescriptions", "Tuple", "tuple_type")
                .apply(quote_id(id))
                .apply(quote_index(arity)),
            None => {
                let item = self.items().find(id)?;
                if let ItemKind::Type(it) = item.kind() {
                    for other in it.variants().get(..variant as usize)? {
                        earlier.push(other.fields().len());
                    }
                }
                of_type(item, "type")
            }
        };

        let (rule, valid) = match model {
            Some((model, holds)) => {
                let valid = Named::new().with("lower", holds.into_record());
                (
                    "valid_reading",
                    vec![model, Term::lambda("_", valid.into_record())],
                )
            }
            None => (
                "data_reading",
                vec![Term::lambda("_", Term::lambda("_", unit()))],
            ),
        };
        let rule = of_holding(rule)
            .apply(data_type.apply(self.declared(id)?.mir()))
            .apply(quote_index(variant.saturating_add(1)));
        Some(Part::Data(by_refl(rule, 3), earlier, count, valid))
    }
}

fn below_a_second(mut fields: Constants<'_>) -> Option<Term> {
    let (_seconds, Constant::Scalar(_, nanos)) = (fields.next()?, fields.next()?) else {
        return None;
    };
    let proofs = base::ItemPath::root("RattleTyping").child("Proofs");
    let rule = Term::global(&proofs.child("Citations"), "literal_below");
    Some(
        rule.apply(quote_wide(nanos))
            .apply(quote_wide(1_000_000_000))
            .apply(linking("refl")),
    )
}

/// One scalar's reading serves them all. Returns how many it adds.
fn add_elements<'v>(
    within: ItemId,
    elements: Constants<'v>,
    pending: &mut Vec<(ItemId, Constant<'v>)>,
) -> usize {
    let mut count = 0usize;
    for element in elements {
        if count == 0 || !matches!(element, Constant::Scalar(..)) {
            pending.push((within, element));
            count = count.saturating_add(1);
        }
    }
    count
}

fn array_rule(count: u64) -> Term {
    let rule = of_holding("array_reading")
        .apply(too_many())
        .apply(Term::Number(count))
        .apply(uses_slices());
    by_refl(rule, 1)
}

fn any_of(mut readings: Vec<Term>) -> Term {
    let mut all = readings.pop().unwrap_or(of_holding("no_reading"));
    while let Some(one) = readings.pop() {
        all = of_holding("either_reading").apply(one).apply(all);
    }
    all
}

fn variants(earlier: &[usize], fields: Vec<Term>) -> Term {
    let mut all = Vec::new();
    for &count in earlier {
        let mut unread = Vec::new();
        for _ in 0..count {
            unread.push(of_holding("no_reading"));
        }
        all.push(nested(unread));
    }
    all.push(nested(fields));
    nested(all)
}

fn nested(mut parts: Vec<Term>) -> Term {
    let mut all = unit();
    while let Some(part) = parts.pop() {
        all = Term::pair(part, all);
    }
    all
}

fn unit() -> Term {
    Named::new().into_record()
}

fn by_refl(mut rule: Term, count: usize) -> Term {
    for _ in 0..count {
        rule = rule.apply(linking("refl"));
    }
    rule
}

fn uses_slices() -> Term {
    Term::pair(
        linking("refl"),
        Term::pair(linking("refl"), linking("refl")),
    )
}

/// One more than the most leaves that a model writes out.
fn too_many() -> Term {
    Term::Number((limits::MAX_PROVED_ELEMENTS as u64).saturating_add(1))
}

fn last(readings: &mut Vec<Term>, count: usize) -> Vec<Term> {
    let first = readings.len().saturating_sub(count);
    take_from(readings, first)
}
