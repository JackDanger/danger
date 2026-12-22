// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What goals know of a constant or a static, and what they ask of it.
//!
//! Computing a value owes no proof, so each part of it that has an invariant is a goal.

use super::shared::Shown;
use crate::Unsupported;
use crate::builder::Builder;
use crate::items::Callable;
use crate::ownership::values::{Typed, field_model};
use crate::terms::expr::{Expr, Exprs, Hole, Node, count};
use crate::terms::forms::lang_of;
use crate::terms::instances::Type;
use base::ItemId;
use mir::Constant;
use std::collections::BTreeSet;
use types::{Head, Item, LangItem};

const NO_MODEL: &str =
    "a constant or a static with an invariant, whose value is recursive, very large or not just its fields";

/// The invariant of one value, or that one function keeps a pointer's contract.
#[derive(Clone, Drop)]
pub(super) struct Claim<'a> {
    goal: String,
    pub(super) claim: Expr<'a>,
    /// It is no goal if it has this.
    pub(super) proof: Option<Expr<'a>>,
}

/// The values that one reader takes, of a type with an invariant.
#[derive(Drop)]
pub(super) struct Tested<'a> {
    pub(super) ty: Type<'a>,
    pub(super) is_declared: Expr<'a>,
    /// Each one's model, variant and claim.
    pub(super) values: Vec<(Expr<'a>, u32, Claim<'a>)>,
    /// For the two parts of its `Valid`.
    pub(super) models: Hole,
    pub(super) proof: Hole,
    /// The proof of its claims, from `valid`.
    from_valid: Expr<'a>,
}

/// A list for each reader of a type with an invariant, and for each function. The laws take all of these, as `valid`.
#[derive(Drop)]
pub(super) struct Claims<'a> {
    lists: Vec<Vec<Claim<'a>>>,
    pub(super) tested: Vec<Tested<'a>>,
    /// Whether one is about a `dyn`'s table.
    pub(super) has_tables: bool,
}

impl<'a> Claims<'a> {
    pub(super) fn new() -> Self {
        Claims {
            lists: Vec::new(),
            tested: Vec::new(),
            has_tables: false,
        }
    }

    /// Gives the proof of them all, from `valid`.
    fn add_list(&mut self, x: &'a Exprs, list: Vec<Claim<'a>>) -> Expr<'a> {
        let mut rest = x.the("valid");
        for _ in &self.lists {
            rest = x.field(rest, "1");
        }
        self.lists.push(list);
        x.field(rest, "0")
    }

    /// The same, for one goal.
    pub(super) fn add(&mut self, x: &'a Exprs, goal: &str, claim: Expr<'a>) -> Expr<'a> {
        let only = Claim {
            goal: String::from(goal),
            claim,
            proof: None,
        };
        x.field(self.add_list(x, vec![only]), "0")
    }

    /// The same, for a claim whose proof needs the answers to goals.
    pub(super) fn add_shown(&mut self, x: &'a Exprs, claim: Expr<'a>, proof: Expr<'a>) -> Expr<'a> {
        let only = Claim {
            goal: String::new(),
            claim,
            proof: Some(proof),
        };
        x.field(self.add_list(x, vec![only]), "0")
    }

    /// Has each reader take just its own values, by `valid`.
    pub(super) fn test_separately(&self, x: &'a Exprs) {
        for it in &self.tested {
            let models: Vec<Expr<'a>> = it.values.iter().map(|value| value.0).collect();
            let shown = [x.list(&models), it.is_declared, x.constantly(it.from_valid)];
            x.fill(it.models, x.list(&models));
            x.fill(it.proof, x.call("are_valid", &shown));
        }
    }
}

/// The list of the models that a reader takes, and the logic's `AreValid` for them.
#[derive(Clone, Copy)]
pub(super) struct Valid<'a> {
    pub(super) models: Expr<'a>,
    pub(super) proof: Expr<'a>,
}

impl<'a> Builder<'a> {
    // Values

    /// Its `NAME-value`, if it is the function of a constant that has one.
    pub(crate) fn value_of_constant(&self, function: Callable<'a>) -> Option<Expr<'a>> {
        let item = function.item().get();
        if item.constant().is_some()
            && function.summary().has_ensures
            && !self.plan.is_table_reader(function.id())
        {
            Some(self.stated_value(item))
        } else {
            None
        }
    }

    /// Like `show_static`, but the law says only that the value can be owned.
    pub(super) fn own_constant(
        &mut self,
        id: ItemId,
        ty: &Type<'a>,
    ) -> Result<(&'a goals::Declared, Shown<'a>), Unsupported> {
        let x = self.exprs;
        if let Some(owned) = self.owns_nothing(ty) {
            let (declared, _) = self.enter_static(id, &mut Vec::new())?;
            let shown = Shown {
                reader: x.library("any_reader"),
                claim: x.library("Trivial"),
                valid: x.unit(),
                law: x.constantly(x.call("owns_any", &[self.type_name(ty), owned])),
                is_accepted: x.refl(),
                lends: None,
                has_tables: false,
                reads_by_name: false,
            };
            return Ok((declared, shown));
        }

        let (declared, shown) = self.show_static(id, ty)?;
        let law = x.call(
            "owns_as_read",
            &[self.type_name(ty), shown.reader, shown.claim, shown.law],
        );
        Ok((declared, Shown { law, ..shown }))
    }

    pub(super) fn value_of_static(&self, held_in: ItemId) -> Option<Expr<'a>> {
        let id = self.constant_in(held_in).unwrap_or(held_in);
        let item = self.plan.items().find(id)?;
        if self.plan.valued.contains(&id) {
            Some(self.stated_value(item))
        } else {
            None
        }
    }

    /// What the model that the compiler computes reads as.
    pub(super) fn value_by_model(&self, id: ItemId, ty: &Type<'a>) -> Option<Expr<'a>> {
        let (values, (mut terms, stated, _)) = (self.plan.values(), self.in_own_scope(ty).ok()?);
        let whole = values.value_in(id)?;
        let model = values.model_as(&mut terms.scope, stated, id, &whole)?;
        Some(self.value_with(ty, self.import(&model, &[])).term)
    }

    /// The constant with a value that this static holds, if the function reads one in place.
    fn constant_in(&self, id: ItemId) -> Option<ItemId> {
        self.source
            .closures()
            .iter()
            .find(|it| it.id() == id && it.name() == lower::VALUE)?;
        self.plan
            .valued
            .iter()
            .copied()
            .find(|it| lower::value_id(*it) == id)
    }

    fn stated_value(&self, item: &Item) -> Expr<'a> {
        self.import(&statements::cite_value(item), &[])
    }

    /// The type's `SourceType`, as a function of the declarations.
    pub(super) fn source_anywhere(&self, ty: &Type<'a>) -> Expr<'a> {
        let x = self.exprs;
        x.function(
            &["declarations"],
            x.given("generics", self.no_generics(), self.source_type(ty)),
        )
    }

    /// Fills in the size of its pointers if that is known, so that a negative `isize` computes.
    pub(crate) fn with_known_size(&self, target: Typed<'a>) -> Typed<'a> {
        let x = self.exprs;
        if !self.planned.has_wide_pointers() && !self.plan.knows_word_size {
            return target;
        }
        let size = Typed {
            term: x.library("bits64"),
            path: x.on(self.wide_pointers()),
        };
        Typed::apply(x, x.library("resized"), &[target, size])
    }

    // Invariants

    /// Adds a list for these values of a type, which are in that static.
    pub(super) fn claim_invariants(
        &mut self,
        claims: &mut Claims<'a>,
        ty: &Type<'a>,
        within: ItemId,
        constants: &[Constant<'a>],
    ) -> Result<Valid<'a>, Unsupported> {
        // This refuses one that depends on a type parameter's values.
        self.invariant_of_models(ty);

        let (mut terms, stated, _) = self.in_own_scope(ty)?;
        let (x, mut seen, mut values) = (self.exprs, BTreeSet::new(), Vec::new());
        for constant in constants {
            if lang_of(ty.named) == Some(LangItem::RefStr) {
                self.check_text(constant)?;
            }
            let (&Constant::Aggregate(_, variant, _), Some(term)) = (
                constant,
                self.plan
                    .values()
                    .model_as(&mut terms.scope, stated.clone(), within, constant),
            ) else {
                return self.unsupported(NO_MODEL);
            };
            let model = self.import(&term, &[]);
            if seen.insert(model.number()) {
                values.push((model, variant, self.claim_of(ty, variant, model)));
            }
        }

        let (models, proof) = (x.hole(), x.hole());
        let from_valid = claims.add_list(x, values.iter().map(|it| it.2.clone()).collect());
        claims.tested.push(Tested {
            ty: ty.clone(),
            is_declared: self.declared(ty),
            values,
            models,
            proof,
            from_valid,
        });
        Ok(Valid {
            models: x.at(models),
            proof: x.at(proof),
        })
    }

    fn claim_of(&mut self, ty: &Type<'a>, variant: u32, model: Expr<'a>) -> Claim<'a> {
        let (x, mut fields) = (self.exprs, Vec::new());
        if let Some(types) = self.field_types(ty).get(variant as usize) {
            for field in types {
                fields.push(self.value_with(field, field_model(x, model, count(fields.len()))));
            }
        }

        let name = self.data(ty).map_or("", |it| it.item().name());
        let value = self.value_with(ty, model);
        let (claim, proof) = match self.invariant_of(ty, value, variant, &fields) {
            Some(it) => (it.term, self.invariant_of_constant(ty, value.term)),
            None => (x.library("Trivial"), Some(x.unit())),
        };
        Claim {
            goal: format!("invariant_of-{name}"),
            claim,
            proof,
        }
    }

    fn value_with(&self, ty: &Type<'a>, model: Expr<'a>) -> Typed<'a> {
        let read = self.import(&statements::logic("constant_value"), &[]);
        Typed::fixed(self.exprs.apply(read, &[self.source_anywhere(ty), model]))
    }

    /// A string's invariant is one equation, which holds of known bytes by computing.
    fn invariant_of_string(&self, ty: &Type<'a>) -> Option<Expr<'a>> {
        let field = match lang_of(ty.named)? {
            LangItem::RefStr => "is_utf8",
            LangItem::RefCStr => "is_terminated",
            _ => return None,
        };
        Some(self.exprs.value(&[(field, self.exprs.refl())]))
    }

    /// A `Duration`'s holds by computing too, so a program with no proofs can have one as a constant.
    fn invariant_of_constant(&self, ty: &Type<'a>, value: Expr<'a>) -> Option<Expr<'a>> {
        if ty.head != Head::Named(goals::duration_id()) {
            return self.invariant_of_string(ty);
        }
        let (x, nanos) = (self.exprs, self.exprs.field(value, "nanos"));
        let second = x.call("natural_power", &[x.number(10), x.number(9)]);
        let is_normal = x.call("literal_below", &[nanos, second, x.refl()]);
        Some(x.value(&[("is_normal", is_normal)]))
    }

    /// A string literal is built from a borrow of a static that has no name.
    pub(crate) fn invariant_of_literal(
        &self,
        ty: &Type<'a>,
        fields: &[Typed<'a>],
    ) -> Option<Expr<'a>> {
        let (x, mut term) = (self.exprs, fields.first()?.term);
        loop {
            term = match x.node(term) {
                Node::Record(_, Some(now)) => now.value,
                Node::Project(inner, _) | Node::Apply(inner, _) => inner,
                _ if term == x.library("static_value") => return self.invariant_of_string(ty),
                _ => return None,
            };
        }
    }

    /// The type of `valid`.
    pub(super) fn all_claims(&self, claims: &Claims<'a>) -> Expr<'a> {
        let (x, mut all) = (self.exprs, self.exprs.library("Trivial"));
        for list in claims.lists.iter().rev() {
            let mut each = x.library("Trivial");
            for it in list.iter().rev() {
                each = x.call("Both", &[it.claim, each]);
            }
            all = x.call("Both", &[each, all]);
        }
        all
    }

    /// Gives `valid`.
    pub(super) fn ask_claims(&mut self, claims: &Claims<'a>) -> Expr<'a> {
        let (x, mut all) = (self.exprs, Vec::new());
        for list in &claims.lists {
            let mut each = Vec::new();
            for it in list {
                let proof = match it.proof {
                    Some(proof) => proof,
                    None => self.ask_once(&it.goal, x.as_written(it.claim)),
                };
                each.push(x.convert(it.claim, proof, true));
            }
            all.push(x.nested(&each, x.unit()));
        }
        x.nested(&all, x.unit())
    }

    /// The claim depends on no step, so every borrow in the function shares its goal.
    pub(super) fn ask_once(&mut self, name: &str, claim: Expr<'a>) -> Expr<'a> {
        let x = self.exprs;
        match self.asked.goals.iter().find(|it| it.claim == claim) {
            Some(goal) => x.project(x.the("needs"), goal.binder.name),
            None => self.add_goal(&self.unused_goal_name(name), claim, None),
        }
    }
}
