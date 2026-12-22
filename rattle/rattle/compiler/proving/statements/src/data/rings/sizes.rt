// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The induction on a ring that its derives need, as core's `Recursive`. The first derive adds it.
//!
//! A member gets `size` and `layer`, which gives its fields as a sum of products. `layer-Some` says what that
//! makes of a variant that holds a copy. The leader gets `leaves` and `recursive`.

use crate::Error;
use crate::data::held::described_in;
use crate::data::rings::copies::{InBlock, equation, path, pattern_name, rings, variable};
use crate::data::rings::{Constructor, Content, Copied, Held, Member, Mention, Ring};
use crate::data::values::locals;
use crate::names::{Library, Named, apply_all, list, logic};
use crate::scope::{Arguments, Region, Scope, Value};
use crate::stating::{Stated, Written};
use crate::terms::{Selection, Terms};
use antt::Term;
use base::ItemPath;
use types::DataRef;

#[derive(Drop)]
struct Sizing<'w, 'a> {
    written: &'w Written<'a>,
    leader: DataRef<'a>,
    /// These are the leader's, since every member has the same parameters.
    terms: Terms<'a>,
    in_block: InBlock<'a>,
}

impl<'a> Mention<'a> {
    /// `at` is any member's arguments. Values don't depend on lifetimes, so those are all `'static`.
    pub(crate) fn evaluate(
        self,
        scope: &mut Scope<'a>,
        at: &Arguments<'a>,
    ) -> Result<Value<'a>, Error> {
        let mut anywhere = at.clone();
        anywhere.regions = vec![Region::Static; self.holder.item().generics().lifetimes().len()];
        scope.evaluate(self.ty, &anywhere)
    }
}

impl<'a> Ring<'a> {
    /// `module` is core's for derives.
    pub(crate) fn define_induction(
        &self,
        written: &Written<'a>,
        module: &ItemPath,
        stated: &mut Stated,
    ) -> Result<(), Error> {
        let mut terms = Terms::new(self.leader.item())?;
        let in_block = InBlock {
            variables: terms.bind(Selection::Types, 0)?.len(),
            described: described_in(self.leader, &stated.described),
        };
        let mut it = Sizing {
            written,
            leader: self.leader,
            terms,
            in_block,
        };

        let mut leaves = Vec::new();
        for leaf in &self.leaves {
            leaves.push(it.value_type(*leaf)?);
        }
        let of_types = quote::cite("std", "List", "List").apply(Term::Universe(0));
        it.define(stated, self.leader, "leaves", of_types, list(leaves));

        for copy in &self.copies {
            it.define_weights(copy, stated);
        }

        let end = || Named::new().into_record();
        let (mut outlines, mut layers, mut sizes, mut proofs) = (Vec::new(), end(), end(), end());
        for member in self.members.iter().rev() {
            it.define_member(member, stated)?;
            outlines.push(it.part(member.ty, "outline"));
            layers = Term::pair(it.part(member.ty, "layer"), layers);
            sizes = Term::pair(it.part(member.ty, "size"), sizes);

            let mut cases = Vec::new();
            for constructor in &member.constructors {
                cases.push(path(it.size_of(constructor, true)));
            }
            proofs = Term::pair(by_cases(member, cases), proofs);
        }
        outlines.reverse();

        let types = || vec![it.part(self.leader, "leaves"), it.part(self.leader, "ring")];
        let induction = apply_all(Term::global(module, "recursive"), types());
        it.define(
            stated,
            self.leader,
            "recursive",
            apply_all(Term::global(module, "Recursive"), types()),
            apply_all(induction, vec![list(outlines), layers, sizes, proofs]),
        );
        Ok(())
    }
}

impl<'w, 'a> Sizing<'w, 'a> {
    fn define(&self, stated: &mut Stated, owner: DataRef<'a>, part: &str, ty: Term, body: Term) {
        let mut binders = Named::new();
        for _ in 0..self.in_block.variables {
            binders.push("_", Term::Universe(0));
        }
        let named = self.written.for_item(owner.item());
        named.define(stated, Library::Contracts, part, binders, ty, body);
    }

    fn form(&self, held: &Held<'_>) -> Term {
        match held {
            Held::Leaf(position, _) => rings("a_leaf").apply(Term::Number(*position as u64)),
            Held::Member(position, _) => rings("a_member").apply(Term::Number(*position as u64)),
            Held::Copy(name) => self.part(name.owner, &format!("{}-form", name.part)),
        }
    }

    fn part(&self, owner: DataRef<'_>, part: &str) -> Term {
        apply_all(
            Library::Contracts.cite(owner.item().path(), part),
            locals(0, self.in_block.variables),
        )
    }

    fn value_type(&mut self, mention: Mention<'a>) -> Result<Term, Error> {
        let own = self.terms.scope.own();
        let value = mention.evaluate(&mut self.terms.scope, &own)?;
        self.terms.value_type(&value)
    }

    /// A function to a number. A copy has `size`, and `weight` for what it is a copy of.
    fn measure(&self, held: &Held<'_>, of_copy: &str) -> Term {
        match held {
            Held::Leaf(..) => Term::lambda("_", Term::Number(0)),
            Held::Member(_, member) => self.part(*member, "size"),
            Held::Copy(name) => self.part(name.owner, &format!("{}-{of_copy}", name.part)),
        }
    }

    /// With `is_path`, it goes along `this-i` from a copy's size to the weight of its view.
    fn size(&self, held: &Held<'_>, value: Term, is_path: bool) -> Term {
        match held {
            Held::Leaf(..) => Term::Number(0),
            Held::Copy(_) if is_path => self
                .measure(held, "weighs")
                .apply(value)
                .apply(variable("this-i")),
            _ => self.measure(held, "size").apply(value),
        }
    }

    fn size_of(&self, constructor: &Constructor<'_>, is_path: bool) -> Term {
        let mut sum = Term::Number(0);
        for (field, held) in constructor.fields.iter().rev() {
            let one = self.size(held, variable(&pattern_name(*field)), is_path);
            sum = rings("sum_of").apply(one).apply(sum);
        }
        rings("one_more").apply(sum)
    }

    fn size_of_copy(&self, copy: &Copied<'_>, is_path: bool) -> Term {
        let mut sum = None;
        for (held, value) in &copy.parts() {
            let one = self.size(held, variable(value), is_path);
            sum = Some(match sum {
                Some(earlier) => rings("sum_of").apply(earlier).apply(one),
                None => one,
            });
        }
        sum.unwrap_or(Term::Number(0))
    }

    fn define_weights(&self, copy: &Copied<'a>, stated: &mut Stated) {
        let (name, itself) = (&copy.name, Held::Copy(copy.name.clone()));
        let own = || self.in_block.given_to(name.cite(Library::Values, ""));
        let view = || self.in_block.given_to(name.cite(Library::Values, "-view"));

        let form = match &copy.content {
            Content::List(inner) => rings("in_list").apply(self.form(inner)),
            Content::Option(inner) => rings("in_option").apply(self.form(inner)),
            Content::Pair(left, right) => rings("in_pair")
                .apply(self.form(left))
                .apply(self.form(right)),
        };
        let weight = match &copy.content {
            Content::List(inner) => rings("list_weight").apply(self.measure(inner, "weight")),
            Content::Option(inner) => rings("option_weight").apply(self.measure(inner, "weight")),
            Content::Pair(left, right) => rings("pair_weight")
                .apply(self.measure(left, "weight"))
                .apply(self.measure(right, "weight")),
        };
        let claim = equation(
            self.size(&itself, variable("this-value"), false),
            self.measure(&itself, "weight")
                .apply(view().apply(variable("this-value"))),
        );
        let size = copy.by_cases(Term::Number(0), self.size_of_copy(copy, false));
        let proof = copy.by_cases(
            quote::cite("std", "Path", "refl"),
            path(self.size_of_copy(copy, true)),
        );

        for (suffix, ty, body) in [
            ("size", Term::pi("_", own(), logic("ℕ")), size),
            ("weight", rings("WeightAfter").apply(view()), weight),
            ("weighs", Term::pi("this-value", own(), claim), proof),
            ("form", rings("Form"), form),
        ] {
            self.define(
                stated,
                name.owner,
                &format!("{}-{suffix}", name.part),
                ty,
                body,
            );
        }
    }

    fn define_member(&mut self, member: &Member<'a>, stated: &mut Stated) -> Result<(), Error> {
        let (ty, mut sizes, mut layers, mut rows) = (member.ty, Vec::new(), Vec::new(), Vec::new());
        for constructor in &member.constructors {
            if constructor.has_copy() {
                self.define_layer_of(ty, constructor, layers.len(), stated)?;
            }
            let (mut fields, mut row) = (Vec::new(), Vec::new());
            for (field, held) in &constructor.fields {
                fields.push(held.through("-view", &self.in_block, variable(&pattern_name(*field))));
                row.push(self.form(held));
            }
            rows.push(list(row));
            let layer = at_position(layers.len(), fields);
            sizes.push(self.size_of(constructor, false));
            layers.push(layer);
        }

        let from_values = |to: Term| Term::pi("_", self.part(ty, "Value"), to);
        self.define(
            stated,
            ty,
            "size",
            from_values(logic("ℕ")),
            by_cases(member, sizes),
        );
        self.define(
            stated,
            ty,
            "layer",
            from_values(self.part(ty, "Layer")),
            by_cases(member, layers),
        );

        let layer = rings("Layer")
            .apply(self.part(self.leader, "leaves"))
            .apply(self.part(self.leader, "ring"))
            .apply(self.part(ty, "outline"));
        self.define(stated, ty, "outline", rings("Outline"), list(rows));
        self.define(stated, ty, "Layer", Term::Universe(0), layer);
        Ok(())
    }

    /// It takes the fields as the variant's maker does.
    fn define_layer_of(
        &mut self,
        holder: DataRef<'a>,
        constructor: &Constructor<'a>,
        position: usize,
        stated: &mut Stated,
    ) -> Result<(), Error> {
        let name = constructor.variant.name();
        let (mut binders, mut made) = (Named::new(), self.part(holder, &format!("make-{name}")));
        for &(field, ty) in &constructor.parameters {
            binders.push(
                &pattern_name(field),
                self.value_type(Mention { holder, ty })?,
            );
            made = made.apply(variable(&pattern_name(field)));
        }

        let (mut fields, mut undone) = (Vec::new(), Vec::new());
        for (field, held) in &constructor.fields {
            fields.push(variable(&pattern_name(*field)));
            undone.push(held.undone(&self.in_block, variable(&pattern_name(*field))));
        }

        let claim = equation(
            self.part(holder, "layer").apply(made),
            at_position(position, fields),
        );
        let proof = binders.lambdas(path(at_position(position, undone)));
        self.define(
            stated,
            holder,
            &format!("layer-{name}"),
            binders.into_pis(claim),
            proof,
        );
        Ok(())
    }
}

/// Each body sees its constructor's fields by `pattern_name`.
fn by_cases(member: &Member<'_>, bodies: Vec<Term>) -> Term {
    let mut cases = Named::new();
    for (constructor, body) in member.constructors.iter().zip(bodies) {
        cases.push(&constructor.name, constructor.lambdas(body));
    }
    let module = Library::Values.path(member.ty.item().krate());
    Term::Cases(module, Box::new(cases.into_fields()))
}

/// A variant's fields, at their place in a sum of products.
fn at_position(position: usize, mut fields: Vec<Term>) -> Term {
    let mut layer = Named::new().into_record();
    while let Some(value) = fields.pop() {
        layer = Term::pair(value, layer);
    }

    layer = quote::cite("std", "Logic", "inl").apply(layer);
    for _ in 0..position {
        layer = quote::cite("std", "Logic", "inr").apply(layer);
    }
    layer
}
