// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a value is read off its model.
//!
//! A type's reader takes its parameters' readers, so it mentions no lifetime and no name.

mod agreeing;
mod together;

use crate::data::rings::{Piece, pieces_of};
use crate::data::values::locals;
use crate::data::{Data, Meaning, ignoring, member};
use crate::names::{Library, Named, apply_all, list, logic};
use crate::scope::implicit::at_levels;
use crate::scope::{Form, Shape, Slot, Sort, Value, is_data};
use crate::stating::Stated;
use crate::terms::Selection;
use crate::writing::draft_list;
use crate::{Error, Feature, if_stated};
use antt::Term;
use base::ItemId;
use drafts::{Part, Writer};
use std::marker::PhantomData;
pub(crate) use together::note_carriers;
use types::{Access, Head, HeadRef, ItemRef, TypeRef, Variant};

/// The variables that hold readers.
#[derive(Clone, Drop)]
struct Readers {
    /// Of each type parameter, with its slot.
    parameters: Vec<(usize, usize)>,
    /// Of the type itself, inside its own fields. In a ring of several, it is of each by its position.
    own: Option<usize>,
}

/// Two sets of readers that agree on models below a limit. The proof for a pair is the variable after it.
#[derive(Drop)]
struct Agreeing {
    limit: usize,
    left: Readers,
    right: Readers,
}

#[derive(Drop)]
enum Wanted<'r, 'a> {
    Reader(Value<'a>, &'r Readers),
    ValueType(Value<'a>),
    Agreement(Value<'a>, &'r Agreeing),
}

type Draft<'r, 'a> = drafts::Draft<Wanted<'r, 'a>, (), Error>;

#[derive(Drop)]
struct Reading<'d, 'r, 'w, 'a>(&'d mut Data<'w, 'a>, PhantomData<&'r Readers>);

impl<'d, 'r, 'w, 'a> Writer for Reading<'d, 'r, 'w, 'a> {
    type Wanted = Wanted<'r, 'a>;

    type After = ();

    type Error = Error;

    fn draft(&mut self, wanted: Wanted<'r, 'a>) -> Draft<'r, 'a> {
        match &wanted {
            Wanted::Reader(ty, readers) => self.0.draft_reader(ty, *readers).draft(),
            Wanted::ValueType(ty) => self.0.terms.value_type(ty).draft(),
            Wanted::Agreement(ty, both) => self.0.draft_agreement(ty, *both).draft(),
        }
    }
}

fn reader_of<'r, 'a>(ty: &Value<'a>, readers: &'r Readers) -> Draft<'r, 'a> {
    Draft::Wanted(Wanted::Reader(ty.clone(), readers))
}

impl<'w, 'a> Data<'w, 'a> {
    /// `X-read D T .. ends T-read ..`
    pub(crate) fn define_reader(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let (binders, readers) = self.reader_binders()?;
        let at_binders = |term: Term| apply_all(term, locals(0, binders.len()));

        let body = match self.meaning {
            Meaning::BuiltIn(name) => at_binders(logic(&format!("{name}-read"))),
            Meaning::Owns(description) => {
                let decode = logic("decoding")
                    .apply(self.own_value())
                    .apply(member(description, "decode")?);
                self.decoders(&readers).into_lets(decode.apply(self.ends()))
            }
            Meaning::Empty => ignoring(1, Named::new().into_record()),
            Meaning::Unseen => Term::lambda("model", logic("unseen").apply(Term::Innermost(0))),
            _ if self.is_recursive() => {
                self.define_cases("cases", true, stated)?;
                self.define_equation("cases", stated)?;
                self.define_unfolding(stated)?;

                let (any, own) = (self.any_value(&readers, binders.len())?, self.own_value());
                self.written.define(
                    stated,
                    Library::Contracts,
                    "any",
                    self.reader_binders()?.0,
                    own,
                    any,
                );
                match self.position_among_several(self.id()) {
                    Some(position) => self.all_readers(binders.len()).apply(position),
                    None => logic("recursively")
                        .apply(at_binders(self.own("any")))
                        .apply(at_binders(self.own("cases"))),
                }
            }
            _ => {
                if !self.between.is_empty() {
                    self.define_cases("layer-cases", true, stated)?;
                    self.define_equation("layer-cases", stated)?;
                }
                self.define_cases("cases", false, stated)?;
                logic("by_cases").apply(at_binders(self.own("cases")))
            }
        };

        self.written.define(
            stated,
            Library::Contracts,
            "read",
            binders,
            self.own_reader_type(),
            body,
        );
        if self.has_invariant_by_variant() {
            self.define_holds(stated)?;
        }
        self.define_agreement(stated)
    }

    /// `X-holds D T .. ends T-read ..`, which reads each field as `X-read` does.
    /// The const parameters follow the readers.
    fn define_holds(&mut self, stated: &mut Stated) -> Result<(), Error> {
        let (mut binders, mut readers) = self.reader_binders()?;
        let count = binders.len();

        let (mut parameters, mut types) = (Vec::new(), 0usize);
        for slot in self.terms.scope.slots() {
            if slot.sort == Sort::Type {
                types = types.saturating_add(1);
                parameters.push(types);
            } else if slot.sort == Sort::Const {
                parameters.push(binders.len());
                binders.push(&slot.name, logic("ℕ"));
            }
        }
        let bounds = binders.len();
        if self.takes_members() {
            let mut ty = self.own("Bounds");
            for parameter in &parameters {
                ty = ty.apply(Term::Local(*parameter));
            }
            binders.push("Self-bounds", ty);
        }
        readers.own = Some(binders.len());
        let depth = binders.len().saturating_add(1);

        let mut each = Vec::new();
        for (variant, fields) in self.ty.variants() {
            let mut claim = self.own(&format!("invariant-{}", variant.name()));
            for parameter in &parameters {
                claim = claim.apply(Term::Local(*parameter));
            }
            if self.takes_members() {
                claim = claim.apply(Term::Local(bounds));
            }

            let mut body = logic("holding").apply(apply_all(
                claim,
                locals(depth, variant.fields().len()),
            ));
            for field in fields.iter().rev() {
                let ty = self.field_type(*field)?;
                body = logic("holds_of_field")
                    .apply(self.reader(&ty, &readers)?)
                    .apply(Term::lambda("_", body));
            }
            each.push(body);
        }

        let mut each = each.into_iter();
        let first = each.next().ok_or(Error::Unsupported(Feature::OtherType))?;
        let body = logic("by_variant").apply(first).apply(list(each.collect()));

        let own = match self.position_among_several(self.id()) {
            Some(_position) => self.all_readers(count),
            None => apply_all(self.own("read"), locals(0, count)),
        };
        self.written.define(
            stated,
            Library::Contracts,
            "holds",
            binders,
            logic("OfModels"),
            Term::let_in("Self-read", own, body),
        );
        Ok(())
    }

    pub(super) fn open_reader(&mut self, ty: &Value<'a>) -> Result<Term, Error> {
        let (_, readers) = self.reader_binders()?;
        self.reader(ty, &readers)
    }

    /// An opaque type's reader also takes its bounds' associated types.
    fn draft_opaque_reader<'r>(
        &mut self,
        item: ItemRef<'a>,
        at: &crate::Arguments<'a>,
        readers: &'r Readers,
    ) -> Result<Draft<'r, 'a>, Error> {
        let values = self.terms.instantiate(item, at, Selection::Values)?;
        let read = at_levels(Library::Contracts.cite(item, "read"), &at.levels).apply(Term::Local(
            0,
        ));
        let mut reader = crate::terms::apply_named(read, values)
            .apply(self.ends())
            .draft();

        for slot in &crate::scope::Scope::new(item)?.slots_of(Sort::Type) {
            reader = reader.apply(reader_of(&self.terms.scope.follow(&slot.path, at)?, readers));
        }
        Ok(reader)
    }

    /// A reader of each variant's fields. With `is_open` they also take the readers that are being tied.
    fn define_cases(
        &mut self,
        part: &str,
        is_open: bool,
        stated: &mut Stated,
    ) -> Result<(), Error> {
        let (mut binders, mut readers) = self.reader_binders()?;
        if is_open {
            readers.own = Some(binders.len());
            binders.push("Self-read", self.inner_reader_type());
        }

        let variants = self.ty.variants();
        let [earlier @ .., last] = variants.as_slice() else {
            return Err(Error::Unsupported(Feature::OtherType));
        };
        let mut cases = logic("last_case").apply(self.variant_reader(
            last.0,
            &last.1,
            &readers,
            binders.len(),
        )?);
        for variant in earlier.iter().rev() {
            cases = logic("next_case")
                .apply(self.variant_reader(variant.0, &variant.1, &readers, binders.len())?)
                .apply(cases);
        }

        self.written.define(
            stated,
            Library::Contracts,
            part,
            binders,
            logic("Cases").apply(self.own_value()),
            cases,
        );
        Ok(())
    }

    /// `a_field r λ x. .. making (make x ..)`, under `depth` variables.
    fn variant_reader(
        &mut self,
        variant: &Variant,
        fields: &[TypeRef<'a>],
        readers: &Readers,
        depth: usize,
    ) -> Result<Term, Error> {
        let mut body = self.making(variant, depth);
        for field in fields.iter().rev() {
            let ty = self.field_type(*field)?;
            body = logic("a_field")
                .apply(self.reader(&ty, readers)?)
                .apply(Term::lambda("_", body));
        }
        Ok(body)
    }

    fn making(&self, variant: &Variant, depth: usize) -> Term {
        let make = apply_all(
            self.own(&format!("make-{}", variant.name())),
            locals(1, self.type_slots().len()),
        );
        logic("making").apply(apply_all(make, locals(depth, variant.fields().len())))
    }

    /// What a recursive type's reader gives for a model that no value has.
    fn any_value(&mut self, readers: &Readers, depth: usize) -> Result<Term, Error> {
        if self.ring.is_some() {
            return self.smallest_value(readers, depth);
        }
        for (variant, fields) in self.ty.variants() {
            if let Some(reader) = if_stated(self.variant_reader(variant, &fields, readers, depth))?
            {
                return Ok(reader.apply(logic("no_model")));
            }
        }

        match self.meaning {
            Meaning::Model(description) => match member(description, "any") {
                Err(Error::MissingGhostMember) => Err(Error::MissingAny),
                found => found,
            },
            _ => Err(Error::Unsupported(Feature::RecursiveType)),
        }
    }

    fn smallest_value(&mut self, readers: &Readers, depth: usize) -> Result<Term, Error> {
        let ring = self.ring.as_ref().ok_or(Error::NeedsModel)?;
        let (ids, variants) = (ring.ids(), self.ty.variants());
        let smallest = ring.member(self.id()).ok_or(Error::NeedsModel)?.smallest;
        let (variant, fields) = variants.get(smallest).ok_or(Error::NeedsModel)?;
        let make = self.own(&format!("make-{}", variant.name()));

        let mut value = apply_all(make, locals(1, self.type_slots().len()));
        for field in fields {
            value = value.apply(self.smallest_field(&ids, *field, readers, depth)?);
        }
        Ok(value)
    }

    /// Each list and option in it is empty.
    fn smallest_field(
        &mut self,
        ids: &[ItemId],
        field: TypeRef<'a>,
        readers: &Readers,
        depth: usize,
    ) -> Result<Term, Error> {
        let mut pieces = pieces_of(ids, field).ok_or(Error::NeedsModel)?;
        let mut values: Vec<Option<Term>> = Vec::new();
        while let Some((piece, leaf)) = pieces.pop() {
            let value = match piece {
                Piece::Leaf => {
                    let ty = self.field_type(leaf)?;
                    Some(self.reader(&ty, readers)?.apply(logic("no_model")))
                }
                Piece::Member(_, member) => {
                    let any = Library::Contracts.cite(member.item().path(), "any");
                    Some(apply_all(any, locals(0, depth)))
                }
                Piece::List => {
                    values.pop();
                    Some(list(Vec::new()))
                }
                Piece::Option => {
                    values.pop();
                    Some(logic("None"))
                }
                Piece::Pair => match (values.pop(), values.pop()) {
                    (Some(Some(left)), Some(Some(right))) => Some(Term::pair(left, right)),
                    _ => None,
                },
            };
            values.push(value);
        }

        match values.pop() {
            Some(Some(value)) => Ok(value),
            _ => Err(Error::NeedsModel),
        }
    }

    fn reader(&mut self, ty: &Value<'a>, readers: &Readers) -> Result<Term, Error> {
        drafts::write(&mut Reading(self, PhantomData), reader_of(ty, readers))
    }

    fn draft_reader<'r>(
        &mut self,
        ty: &Value<'a>,
        readers: &'r Readers,
    ) -> Result<Draft<'r, 'a>, Error> {
        if let Some(level) = self.variable_for(ty, readers) {
            return Ok(self.at_member(ty, Term::Local(level)).draft());
        }

        Ok(match ty.form() {
            // Each other type variable has a reader.
            Form::Variable(_) | Form::Assumed(_) => {
                return Err(Error::Unsupported(Feature::FamilyBesideOpaque));
            }
            Form::Reference(Access::Shared, target) => logic("read_ref")
                .draft()
                .apply(reader_of(target, readers)),
            Form::Reference(Access::Unique | Access::Pinned, target) => logic("read_mut")
                .draft()
                .apply(self.ends())
                .apply(reader_of(target, readers)),
            Form::Array(element, _) => logic("list_reader")
                .draft()
                .apply(reader_of(element, readers)),
            Form::Function { .. } => logic("read_code").draft(),
            Form::Tuple(first) => {
                let mut types: Vec<Draft<'r, 'a>> = Vec::new();
                for field in &ty.arguments().values {
                    types.push(Draft::Wanted(Wanted::ValueType(field.clone())));
                }
                let read: Draft<'r, 'a> = logic("read_tuple").draft().apply(draft_list(types));
                parts_reader(first, ty.others(), readers).pass_to(read)
            }

            Form::Other(HeadRef::Plain(Head::Dyn)) => logic("read_dyn").apply(self.ends()).draft(),
            Form::Other(HeadRef::Plain(Head::Scalar(_) | Head::Never | Head::Pointer { .. })) =>
                Term::project(self.terms.source(ty)?, "decode")
                    .apply(self.ends())
                    .draft(),
            Form::Other(HeadRef::Named(it))
                if let Some(own) = readers.own
                    && self.is_between(ty) => logic("by_cases")
                .apply(
                    self.over(*it, "layer-cases", readers)
                        .apply(Term::Local(own)),
                )
                .draft(),
            Form::Other(HeadRef::Named(it))
                if it.id() == self.id()
                    || self.is_recursive() && (self.is_tied(ty) || self.is_between(ty)) => {
                return Err(Error::Unsupported(Feature::RecursiveType));
            }
            Form::Other(HeadRef::Named(it)) if !is_data(it.item()) => self.draft_opaque_reader(
                it.item(),
                &ty.arguments(),
                readers,
            )?,
            Form::Other(HeadRef::Named(_)) => {
                let mut reader = self.cite_with_values(ty, "read")?.draft();
                for argument in &self.type_arguments(ty)? {
                    reader = reader.apply(reader_of(argument, readers));
                }
                match self.given_reader(ty)? {
                    Some(applying) => reader.pass_to(applying.draft()),
                    None => reader,
                }
            }
            _ => return Err(Error::Unsupported(Feature::OtherType)),
        })
    }

    pub(super) fn define_plain(&self, part: &str, ty: Term, body: Term, stated: &mut Stated) {
        self.written
            .define(stated, Library::Contracts, part, Named::new(), ty, body);
    }

    fn variable_for(&self, ty: &Value<'a>, readers: &Readers) -> Option<usize> {
        if self.is_self(ty) || self.is_tied(ty) {
            return readers.own;
        }
        for (slot, level) in &readers.parameters {
            if ty.shape() == Shape::Variable(*slot) {
                return Some(*level);
            }
        }
        None
    }

    /// `Y-part D values.. ends`, for a struct or an enum `Y`.
    fn cite_with_values(&mut self, ty: &Value<'a>, part: &str) -> Result<Term, Error> {
        let Some(it) = ty.as_data() else {
            return Err(Error::Unsupported(Feature::RecursiveType));
        };

        let mut term = Library::Contracts
            .cite(it.item(), part)
            .apply(Term::Local(0));
        for argument in self.type_arguments(ty)? {
            term = term.apply(self.terms.value_type(&argument)?);
        }
        Ok(term.apply(self.ends()))
    }

    fn type_arguments(&mut self, ty: &Value<'a>) -> Result<Vec<Value<'a>>, Error> {
        let it = ty
            .as_data()
            .ok_or(Error::Unsupported(Feature::RecursiveType))?;
        self.terms.scope.type_arguments(it, &ty.arguments())
    }

    /// `(D : Declarations) (T : Type 0) .. (ends : Ends)`
    fn value_binders(&mut self) -> Result<Named, Error> {
        let selection = self.selection();
        let values = self.terms.bind(selection, 1)?;
        Ok(
            Named::new()
                .with("the-declarations", logic("Declarations"))
                .then(values)
                .with("the-ends", logic("Ends")),
        )
    }

    fn reader_binders(&mut self) -> Result<(Named, Readers), Error> {
        let mut binders = self.value_binders()?;
        let mut readers = Readers::none();

        for slot in &self.type_slots() {
            readers.parameters.push((slot.index, binders.len()));
            binders.push(
                &format!("{}-read", slot.name),
                logic("Reader").apply(self.terms.variable(slot)),
            );
        }
        Ok((binders, readers))
    }

    /// An `impl Owns` reads a parameter's model with `T-decode`.
    fn decoders(&self, readers: &Readers) -> Named {
        let mut names = Named::new();
        for (slot, (_, level)) in self.type_slots().iter().zip(readers.parameters.iter()) {
            names.push(
                &format!("{}-decode", slot.name),
                logic("at_any_ends").apply(Term::Local(*level)),
            );
        }
        names
    }

    fn at_readers(&self, part: &str, readers: &Readers) -> Term {
        self.over(self.ty, part, readers)
    }

    /// A definition of a type that has the same parameters.
    fn over(&self, ty: types::DataRef<'_>, part: &str, readers: &Readers) -> Term {
        let mut term = apply_all(
            Library::Contracts.cite(ty.item(), part),
            locals(0, readers.parameters.len().saturating_add(2)),
        );
        for (_, level) in &readers.parameters {
            term = term.apply(Term::Local(*level));
        }
        term
    }

    pub(crate) fn type_slots(&self) -> Vec<Slot> {
        self.terms.scope.slots_of(Sort::Type)
    }

    fn ends(&self) -> Term {
        let selection = self.selection();
        Term::Local(
            self.terms
                .scope
                .slots()
                .iter()
                .filter(|it| selection.has(it.sort))
                .count()
                .saturating_add(1),
        )
    }

    /// An opaque type's reader also takes its constants.
    fn selection(&self) -> Selection {
        if is_data(self.written.item) {
            Selection::Types
        } else {
            Selection::Values
        }
    }

    fn own_value(&self) -> Term {
        apply_all(self.read_values(), locals(1, self.type_slots().len()))
    }

    fn own_reader_type(&self) -> Term {
        logic("Reader").apply(self.own_value())
    }
}

impl Readers {
    fn none() -> Self {
        Readers {
            parameters: Vec::new(),
            own: None,
        }
    }
}

/// For a tuple's fields.
fn parts_reader<'r, 'a>(
    first: &Value<'a>,
    others: &[Value<'a>],
    readers: &'r Readers,
) -> Draft<'r, 'a> {
    let (mut earlier, mut last) = (Vec::new(), first);
    for field in others {
        earlier.push(last);
        last = field;
    }

    let mut fields = logic("last_part").draft().apply(reader_of(last, readers));
    for field in earlier.into_iter().rev() {
        let next: Draft<'r, 'a> = logic("next_part").draft().apply(reader_of(field, readers));
        fields = fields.pass_to(next);
    }
    fields
}
