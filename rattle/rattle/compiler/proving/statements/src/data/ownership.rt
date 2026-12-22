// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type's name in the logic, and what a value of it owns.

use crate::Error;
use crate::data::kept::{invariants_in, kept_invariant};
use crate::data::{
    Data, Meaning, heads_in_fields, ignoring, is_among, is_dyn_pointer, member, member_over_types,
};
use crate::names::{Library, Named, leveled_logic, list, logic, quote_bool, quote_id};
use crate::scope::implicit::levels_number;
use crate::scope::{Slot, Sort};
use crate::stating::Stated;
use crate::terms::{Binding, Selection};
use crate::traits::ghost_members;
use antt::Term;
use types::{DataRef, Head, HeadRef, LangItem, ParameterRef, Variance};

/// The variables of `λ D fixed parameters. let slots.. in ..`.
const FIXED: usize = 1;

const PARAMETERS: usize = 2;

impl<'w, 'a> Data<'w, 'a> {
    /// `X-source D lifetime.. T..`
    pub(crate) fn define_source(&mut self, stated: &mut Stated) -> Result<(), Error> {
        self.define_ghosts(stated)?;
        self.define_head(stated)?;
        self.define_name(stated)?;
        self.define_reader(stated)?;

        let binders = Named::new()
            .with("the-declarations", logic("Declarations"))
            .then(self.terms.bind(Selection::Identity, 1)?);
        let ends = binders.len();

        let mut value = self.read_values();
        let mut reader = self.own("read").apply(Term::Local(0));
        for slot in &self.type_slots() {
            value = value.apply(Term::project(self.terms.variable(slot), "Value"));
            reader = reader.apply(Term::project(self.terms.variable(slot), "Value"));
        }
        reader = reader.apply(Term::Local(ends));
        for slot in &self.type_slots() {
            reader = reader.apply(Term::project(self.terms.variable(slot), "decode").apply(
                Term::Local(ends),
            ));
        }

        let is_raised = self.definition.has_ghost_parameters() && self.has_levels();
        let mut name = self.early("name");
        for slot in self.terms.scope.slots() {
            let variable = self.terms.variable(slot);
            name = name.apply(if slot.sort == Sort::Type {
                Term::project(variable, "name")
            } else if slot.sort == Sort::TypeGhosts && is_raised {
                self.own("raised").apply(variable)
            } else {
                variable
            });
        }

        let source = Named::new()
            .with("name", name)
            .with("Value", value)
            .with("decode", Term::lambda("the-ends", reader));
        self.written.define(
            stated,
            Library::Contracts,
            "source",
            binders,
            logic("SourceType"),
            source.into_record(),
        );
        Ok(())
    }

    pub(crate) fn define_ownership(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let ownership = match (self.meaning, self.special_name()) {
            (Meaning::BuiltIn(name), _) => logic(&format!("{name}-ownership")),
            (Meaning::Owns(description), special) => {
                let written = Term::LetInstance(
                    Box::new(Term::Local(0)),
                    Box::new(member(description, "definition")?),
                );
                let definition = self.names_for_author()?.into_lets(written);
                let owns = match special {
                    None => "owns_use",
                    Some(name) if name == "simd" => "owns_use",
                    Some(name) if name == "table" => "table-owns",
                    Some(_) => "pointer_owns",
                };
                logic(owns)
                    .apply(self.own("head"))
                    .apply(self.under_parameters(definition))
            }
            _ => {
                self.define_data_type(stated)?;
                logic("fields_use").apply(self.own("type").apply(logic("no_layout")))
            }
        };

        self.written.define(
            stated,
            Library::Contracts,
            "ownership",
            Named::new(),
            logic("Use"),
            ownership,
        );
        Ok(())
    }

    /// Its id and variances.
    fn define_head(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let is_elastic = match self.meaning {
            Meaning::Owns(description) => member_over_types(description, "is_elastic").unwrap_or(
                quote_bool(false),
            ),
            // A `&str` is a reference, though its field is private.
            _ if self.written.item.lang() == Some(LangItem::RefStr) => quote_bool(true),
            // With no parameters the answer is false, and the head then takes no level.
            _ if self.shows_its_fields() && !self.definition.variances().is_empty() =>
                leveled_logic("can_be_elastic")
                    .apply(self.variances())
                    .apply(self.variants()?),
            _ => quote_bool(false),
        };
        let head = Named::new()
            .with("id", quote_id(self.id()))
            .with("declared", quote_id(self.id()))
            .with("variances", self.variances())
            .with("is_elastic", is_elastic)
            .into_record();
        let head = if self.has_levels() {
            logic("head_at")
                .apply(levels_number(self.written.item))
                .apply(head)
        } else {
            head
        };

        self.written.define(
            stated,
            Library::Values,
            "head",
            Named::new(),
            logic("TypeHead"),
            head,
        );
        self.written.define(
            stated,
            Library::Contracts,
            "head",
            Named::new(),
            logic("TypeHead"),
            self.early("head"),
        );
        Ok(())
    }

    pub(super) fn has_levels(&self) -> bool {
        !self.written.item.get().generics().levels().is_empty()
    }

    /// Whether its head may depend on its fields: they are public, and have no code, no type of this crate
    /// and none that another hides.
    fn shows_its_fields(&self) -> bool {
        let krate = self.written.item.krate();
        let needs_contracts = heads_in_fields(self.ty).iter().any(|head| match head {
            HeadRef::Named(it) => {
                it.item().krate() == krate
                    || is_dyn_pointer(it.item().lang())
                    || it.get().keeps_invariants()
                    || may_be_hidden(*it)
            }
            _ => matches!(head.get(), Head::Function { .. } | Head::Dyn),
        });
        let is_public = self.definition.variants().iter().all(|variant| variant
            .fields()
            .iter()
            .all(|field| field.is_public()));

        matches!(self.meaning, Meaning::Fields)
            && is_public
            && !needs_contracts
            && !crate::data::derived::cycles::leads_to(self.ty, self.ty)
    }

    /// Lifetimes come first.
    fn outlasts(&self, index: usize) -> bool {
        match index.checked_sub(self.written.item.generics().lifetimes().len()) {
            Some(parameter) => self.ty.outlasts_parameter(base::checked::to_u32(parameter)),
            None => self.ty.outlasts_lifetime(base::checked::to_u32(index)),
        }
    }

    fn variances(&self) -> Term {
        let (generics, parameters) = (self.written.item.generics(), self.written.item.parameters());
        let mut variances = Vec::new();

        for (index, variance) in self.definition.variances().iter().enumerate() {
            let parameter = index
                .checked_sub(generics.lifetimes().len())
                .and_then(|position| parameters.get(position));
            if let Some(ParameterRef::Witness(bound)) = parameter {
                if crate::is_relied_on(bound.of) {
                    variances.push(logic("unvarying"));
                }
            } else {
                variances.push(logic(match variance {
                    // The logic's `life_in` skips a contravariant parameter.
                    _ if self.outlasts(index) => "contravariant",
                    _ if self.written.summaries.is_unvarying(self.id(), index) => "unvarying",
                    Variance::Covariant => "covariant",
                    Variance::Contravariant => "contravariant",
                    Variance::Invariant => "unvarying",
                }));
            }
        }

        for slot in self.terms.scope.slots() {
            if slot.is_inner() {
                let is_idle = slot
                    .path
                    .first()
                    .is_some_and(|root| self.ty.outlasts_parameter(*root));
                variances.push(logic(if is_idle {
                    "contravariant"
                } else {
                    "unvarying"
                }));
            }
        }
        list(variances)
    }

    fn special_name(&self) -> Option<&'static str> {
        match (self.meaning, self.written.item.lang()?) {
            (Meaning::BuiltIn(name), _) => Some(name),
            (_, LangItem::Simd) => Some("simd"),
            (_, LangItem::Table) => Some("table"),
            (_, LangItem::RefDyn) => Some("ref_dyn"),
            (_, LangItem::MutDyn | LangItem::PinDyn) => Some("mut_dyn"),
            (_, LangItem::BoxDyn | LangItem::PinBoxDyn) => Some("box_dyn"),
            _ => None,
        }
    }

    /// `X-name lifetime.. T..` takes names, and precedes the specs so that they can cite it.
    fn define_name(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let (mut binders, mut slots) = (Named::new(), Named::new());
        for (index, slot) in self.terms.scope.slots().iter().enumerate() {
            let (ty, value) = match slot.sort {
                Sort::Const => (logic("ℕ"), Term::Local(index)),
                Sort::Lifetime => (logic("Lifetime"), Term::Local(index)),
                Sort::Witness => (logic("Concrete"), Term::Local(index)),
                Sort::TypeGhosts => (self.ghosts_at(slot).0, Term::Local(index)),
                Sort::Kept => (logic("TypeName"), Term::Local(index)),
                Sort::Invariants => (logic("Predicate"), Term::Local(index)),
                _ => (
                    logic("TypeName"),
                    logic("only_named").apply(Term::Local(index)),
                ),
            };
            binders.push(&slot.name, ty);
            slots.push("_", value);
        }

        self.terms.binding = Binding::Curried(Selection::Identity, binders.len());
        let name = slots.into_lets(self.name()?);
        self.written.define(
            stated,
            Library::Values,
            "name",
            binders,
            logic("TypeName"),
            name,
        );
        Ok(())
    }

    /// The members of its `impl Owns` that have a type and no value.
    fn ghost_parameters(&self) -> Vec<(&'a str, Term)> {
        let mut found = Vec::new();
        if let Meaning::Owns(description) = self.meaning {
            for it in ghost_members(description.syntax) {
                if let (Some(ty), None) = (it.ty, it.value) {
                    found.push((it.name, description.snippet(ty)));
                }
            }
        }
        found
    }

    /// A name can hold only predicates on models, so `X-ghost-name` checks that each is written as one.
    fn define_ghosts(&mut self, stated: &mut Stated) -> Result<(), Error> {
        if !self.definition.has_ghost_parameters() {
            return Ok(());
        }

        let (mut fields, mut defaults) = (Named::new(), Named::new());
        for (name, ty) in self.ghost_parameters() {
            fields.push(name, logic("Predicate"));
            defaults.push(name, Term::lambda("_", Term::lambda("_", logic("Trivial"))));
            if self.has_levels() {
                continue;
            }
            let record = Named::new().with("these-ghosts", self.early("Ghosts"));
            self.written.define(
                stated,
                Library::Contracts,
                &format!("ghost-{name}"),
                record,
                ty,
                Term::project(Term::Local(0), name),
            );
        }

        self.written.define(
            stated,
            Library::Values,
            "Ghosts",
            Named::new(),
            Term::UniverseAboveLevel(1),
            Term::Declared(Box::new(fields.into_fields())),
        );
        if self.has_levels() {
            self.define_written_ghosts(stated);
        } else {
            // Only generated proofs cite this.
            self.written.define(
                stated,
                Library::Values,
                "default_ghosts",
                Named::new(),
                self.early("Ghosts"),
                defaults.into_record(),
            );
        }
        Ok(())
    }

    /// Clauses see these. A name has them at the logic's level, and so does the type's `definition`.
    fn define_written_ghosts(&self, stated: &mut Stated) {
        let (mut fields, mut raised) = (Named::new(), Named::new());
        for (name, ty) in self.ghost_parameters() {
            fields.push(name, ty);
            raised.push(
                name,
                logic("raised_predicate").apply(Term::project(Term::Local(0), name)),
            );
        }

        let library = Library::Contracts;
        self.written.define(
            stated,
            library,
            "Ghosts",
            Named::new(),
            Term::UniverseAboveLevel(1),
            Term::Declared(Box::new(fields.into_fields())),
        );
        self.written.define(
            stated,
            library,
            "raised",
            Named::new().with("these-ghosts", self.own("Ghosts")),
            self.early("Ghosts"),
            raised.into_record(),
        );
    }

    /// A slot's type, and each of its fields with its position among the predicates in the name.
    fn ghosts_at(&self, slot: &Slot) -> (Term, Vec<(&'a str, u64)>) {
        let (mut ty, mut fields) = (self.early("Ghosts"), Vec::new());
        let mut position = self.definition.keeps_invariants() as u64;
        let slots = self.terms.scope.slots_of(Sort::TypeGhosts);
        let sources = self.ty.ghost_sources().unwrap_or(Vec::new());

        for (other, (source, names)) in slots.iter().zip(sources.iter()) {
            for name in names {
                if other.index == slot.index {
                    ty = Library::Values.cite(source.item().path(), "Ghosts");
                    fields.push((*name, position));
                }
                position = position.saturating_add(1);
            }
        }
        (ty, fields)
    }

    fn ghosts_in_name(&self) -> Term {
        let mut predicates = Vec::new();
        if let Some(kept) = self.terms.own_invariants() {
            predicates.push(kept);
        }
        for slot in &self.terms.scope.slots_of(Sort::TypeGhosts) {
            for (name, _) in self.ghosts_at(slot).1 {
                predicates.push(Term::project(self.terms.variable(slot), name));
            }
        }

        logic("predicate_names").apply(list(predicates))
    }

    fn ghosts_from_name(&self, slot: &Slot) -> Term {
        let (ty, positions) = self.ghosts_at(slot);
        let mut fields = Named::new();
        for (name, position) in positions {
            fields.push(
                name,
                logic("predicate_in")
                    .apply(Term::Local(FIXED))
                    .apply(Term::Number(position)),
            );
        }
        logic("as_ghosts").apply(ty).apply(fields.into_record())
    }

    fn early(&self, part: &str) -> Term {
        Library::Values.cite(self.written.item, part)
    }

    fn name(&mut self) -> Result<Term, Error> {
        if let Some(special) = self.special_name() {
            let mut name = logic(&format!("{special}-name")).apply(quote_id(self.id()));
            for slot in self.terms.scope.slots() {
                name = name.apply(self.terms.variable(slot));
            }
            return Ok(name);
        }

        let is_closure = matches!(self.definition.origin(), types::Origin::Closure(_));
        let mut parameters = Vec::new();
        for slot in self.terms.scope.slots() {
            match slot.sort {
                // Its captures' types are parameters, so no field has one of its function's lifetimes.
                Sort::Lifetime if is_closure => {
                    parameters.push(logic("region").apply(logic("nil")))
                }
                Sort::Lifetime => parameters.push(logic("region").apply(self.terms.variable(slot))),
                Sort::Type => parameters.push(Term::project(self.terms.variable(slot), "name")),
                Sort::Const => parameters.push(logic("no_name")),
                Sort::Kept => parameters.push(self.terms.variable(slot)),
                Sort::Witness if slot.is_inner() => {
                    parameters.push(logic("witness_name").apply(self.terms.variable(slot)))
                }
                _ => {}
            }
        }

        let own = self.terms.scope.own();
        Ok(
            logic("type_name")
                .apply(self.early("head"))
                .apply(self.terms.generic_args(&own)?)
                .apply(self.marked(self.ghosts_in_name()))
                .apply(list(parameters)),
        )
    }

    /// The names of each variant's fields.
    fn variants(&mut self) -> Result<Term, Error> {
        self.terms.binding = Binding::Curried(Selection::Identity, PARAMETERS + 1);

        let mut variants = Vec::new();
        for (_, fields) in self.ty.variants() {
            let mut names = Vec::new();
            for field in fields {
                let ty = self.field_type(field)?;
                names.push(Term::project(self.terms.source(&ty)?, "name"));
            }
            variants.push(list(names));
        }
        Ok(self.under_parameters(list(variants)))
    }

    /// The name of a type with a `pin` field says so.
    fn marked(&self, ghosts: Term) -> Term {
        if self.definition.pin_fields().is_empty() {
            return ghosts;
        }
        logic("with_pin_mark").apply(ghosts)
    }

    fn pins(&self) -> Term {
        let mut pins = Vec::new();
        for (variant, index) in self.definition.pin_fields() {
            pins.push(Term::pair(Term::Number(variant as u64), Term::Number(index as u64)));
        }
        list(pins)
    }

    fn define_data_type(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let description = Named::new()
            .with("head", self.own("head"))
            .with("mir", Term::Local(0))
            .with("variants", self.own("variants"))
            .with("pins", self.pins())
            .with("Invariant", self.invariant_of_model())
            .with("is_as_declared", ignoring(3, logic("refl")));

        let (variants, mir) = (
            self.variants()?,
            Named::new().with("mir", logic("TypeDefinition")),
        );
        self.written.define(
            stated,
            Library::Contracts,
            "variants",
            Named::new(),
            logic("Variants"),
            variants,
        );
        self.written.define(
            stated,
            Library::Contracts,
            "type",
            mir,
            logic("DataType"),
            description.into_record(),
        );
        Ok(())
    }

    /// What MIR passes for a slot, given the variable for a name's `Fixed`.
    pub(crate) fn as_passed(&self, fixed: usize, slot: usize) -> Term {
        let earlier = self
            .terms
            .scope
            .slots()
            .iter()
            .take(slot)
            .filter(|it| matches!(it.sort, Sort::Type | Sort::Const | Sort::Witness))
            .count();
        logic("generic_arg")
            .apply(Term::Local(fixed))
            .apply(Term::Number(earlier as u64))
    }

    /// Binds each slot to what the logic reads back from a name.
    fn under_parameters(&self, body: Term) -> Term {
        let mut slots = Named::new();

        let mut position = 0u64;

        for (index, slot) in self.terms.scope.slots().iter().enumerate() {
            let parameter = |field: &str| {
                Term::project(Term::Local(PARAMETERS), field).apply(Term::Number(position))
            };
            let value = match slot.sort {
                Sort::Lifetime => parameter("lifetime"),
                Sort::Witness if slot.is_inner() => logic("concrete_of").apply(parameter("type")),
                Sort::Witness => self.as_passed(FIXED, index),
                Sort::Const => logic("number_in").apply(self.as_passed(FIXED, index)),
                Sort::TypeGhosts => self.ghosts_from_name(slot),
                Sort::Kept => parameter("type"),
                Sort::Invariants => invariants_in(FIXED),
                _ => logic("only_named").apply(parameter("type")),
            };

            slots.push(&self.terms.binder_of(slot, Selection::Identity), value);
            if slot.is_in_name() {
                position = position.saturating_add(1);
            }
        }
        Term::lambda(
            "the-declarations",
            Term::lambda(
                "Self-fixed",
                Term::lambda("Self-parameters", slots.into_lets(body)),
            ),
        )
    }

    /// What an `impl Owns` may name in its definition, besides its lifetimes.
    fn names_for_author(&mut self) -> Result<Named, Error> {
        self.terms.binding = Binding::Curried(Selection::Identity, PARAMETERS + 1);

        let mut names = Named::new().with("Self-mir", Term::project(Term::Local(FIXED), "self"));
        for slot in &self.type_slots() {
            names.push(
                &format!("{}-name", slot.name),
                Term::project(self.terms.variable(slot), "name"),
            );
        }

        for slot in &self.terms.scope.slots_of(Sort::Kept) {
            let own = self.terms.scope.own();
            let witness = self.terms.scope.follow(&slot.path, &own)?;
            let read = self.terms.cite_trait(&witness, "kept_in")?;
            names.push(
                &slot.name.replace("-kept", ""),
                read.apply(self.terms.variable(slot)),
            );
        }

        if self.definition.keeps_invariants() {
            let mut index = 0u64;
            for name in &self.ty.names_of_kept() {
                index = index.saturating_add(1);
                names.push(name, kept_invariant(index, invariants_in(FIXED)));
            }
        }
        Ok(names)
    }
}

/// Whether it may be or hold a type whose reader only its own crate knows.
fn may_be_hidden(ty: DataRef<'_>) -> bool {
    let (mut seen, mut pending) = (vec![ty], vec![ty]);
    while let Some(next) = pending.pop() {
        let definition = next.get();
        match definition.proof_view() {
            types::ProofView::Custom => continue,
            types::ProofView::Modeled => return true,
            _
                if definition
                    .variants()
                    .iter()
                    .any(|it| it.has_hidden_fields()) => {
                return true;
            }
            _ => {}
        }

        for other in &crate::data::types_in_fields(next) {
            if !is_among(*other, &seen) {
                seen.push(*other);
                pending.push(*other);
            }
        }
    }
    false
}
