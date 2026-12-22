// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The written arguments of a generic associated type.

ghost { from Rattle.resolve.specs.Scopes use Continues, IsReady, Stays, items_of };
ghost {
  from Rattle.resolve.specs.Steps.Written use AreBindings, AreForFamily, HasSameTerms, IsNext
};
ghost { from Rattle.resolve.specs.Terms use IsFact, IsFamily };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Results use IfOk };

use crate::error::{Outcome, at};
use crate::scope::bound::{Bindings, OpenBound};
use crate::scope::path::no_arguments;
use crate::scope::written::{Frame, Next, Task, call, done};
use crate::scope::{Fact, Omitted, Scope};
use crate::terms::Arguments;
use crate::{Error, Feature};
use syntax::{GenericArgument, Segment, SegmentArguments, Type};
use types::proved::Inference;
use types::{Family, Lifetime, Ty};

/// The arguments that `segment` gives a family, as far as they have been read.
#[derive(Drop)]
pub(crate) struct FamilyArguments<'a> {
    used: FamilyUse<'a>,
    family: Family<'a>,
    segment: Segment<'a>,
    position: usize,
    /// The first term is the fact's witness or the binding's value.
    own: Arguments,
}

#[derive(Drop)]
enum FamilyUse<'a> {
    Part(Fact, Omitted),
    /// With the bindings before it.
    Binding(Bindings<'a>),
}

impl<'a> FamilyArguments<'a> {
    fn new(used: FamilyUse<'a>, family: Family<'a>, segment: Segment<'a>, first: Ty) -> Self
        ensures same { (result.used ≡ used) × (result.family ≡ family) }
        ensures has { (table : _) → Has table first → HasAll table result.own.terms }
    {
        let mut own = Arguments::new();
        own.push(first);
        FamilyArguments {
            used,
            family,
            segment,
            position: 0,
            own,
        }
    }

    fn type_count(&self) -> usize {
        self.own.terms.len().saturating_sub(1)
    }

    /// After the last argument, adds any omitted lifetimes and checks the counts.
    fn complete(&mut self) -> Result<(), Error>
        ensures { HasSameTerms self.old self.new }
    {
        let lifetime_count = self.family.lifetime_count();
        if matches!(self.used, FamilyUse::Part(_, Omitted::Inferred))
            && self.own.lifetimes.is_empty()
        {
            for _ in 0..lifetime_count {
                self.own.lifetimes.push(Lifetime::Inferred);
            }
        }
        if self.own.lifetimes.len() == lifetime_count
            && self.type_count() == self.family.type_count()
        {
            Ok(())
        } else {
            Err(Error::WrongArguments)
        }
    }
}

impl<'a> Scope<'a> {
    /// A fact's associated type, with any arguments that `segment` gives it. `written` is the bound
    /// that the path starts with, if any.
    pub(crate) fn start_part(
        &mut self,
        types: &mut Inference,
        fact: Fact,
        written: Option<Ty>,
        index: u32,
        segment: Segment<'a>,
        omitted: Omitted,
    ) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires fact { IsFact (items_of self.old) types.old.table fact }
        requires written { HasAny types.old.table written }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        let span = segment.name().span();
        let Some(family) = at(span, self.family(fact.trait_id, index))? else {
            no_arguments(segment)?;
            let ty = at(span, self.project_as_written(types, fact, written, index))?;
            at(span, self.check_normal_size(types, ty))?;
            return done(ty);
        };

        let used = FamilyUse::Part(fact, omitted);
        self.next_family_argument(
            types,
            FamilyArguments::new(used, family, segment, fact.witness),
        )
    }

    fn next_family_argument(
        &mut self,
        types: &mut Inference,
        mut family: FamilyArguments<'a>,
    ) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires family { AreForFamily (items_of self.old) types.old.table family }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        if let Some(written) = self.take_family_type(&mut family)? {
            return call(Task::Type(written), Frame::FamilyArgument(Box::new(family)));
        }

        let name = family.segment.name();
        at(name.span(), family.complete())?;
        let FamilyArguments {
            used,
            family,
            own,
            ..
        } = family;
        match used {
            FamilyUse::Part(fact, _) => done(at(
                name.span(),
                self.applied_part(types, fact, family, own),
            )?),
            FamilyUse::Binding(bindings) => {
                at(name.span(), check_supported(family, bindings.bound))?;
                self.add_binding(types, bindings, name, &own)
            }
        }
    }

    /// The next type argument, after reading any lifetimes before it.
    fn take_family_type(&mut self, family: &mut FamilyArguments<'a>) -> Outcome<Option<Type<'a>>>
        ensures keeps { Stays self.old self.new }
        ensures family { HasSameTerms family.old family.new }
    {
        let SegmentArguments::Angle(written) = family.segment.arguments() else {
            no_arguments(family.segment)?;
            return Ok(None);
        };
        while family.position < written.len() {
            let argument = written.element(family.position);
            family.position += 1;
            match argument {
                GenericArgument::Lifetime(name) if family.type_count() == 0 => family
                    .own
                    .lifetimes
                    .push(self.lifetime(name)?),
                GenericArgument::Type(ty) => return Ok(Some(ty)),
                _ => return Err((family.segment.name().span(), Error::WrongArguments)),
            }
        }
        Ok(None)
    }

    pub(crate) fn after_family_argument(
        &mut self,
        types: &mut Inference,
        mut family: FamilyArguments<'a>,
        argument: Ty,
    ) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires family { AreForFamily (items_of self.old) types.old.table family }
        requires has { Has types.old.table argument }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        family.own.push(argument);
        self.next_family_argument(types, family)
    }

    fn applied_part(
        &mut self,
        types: &mut Inference,
        fact: Fact,
        family: Family<'_>,
        mut own: Arguments,
    ) -> Result<Ty, Error>
        requires ready { IsReady self.old types.old }
        requires fact { IsFact (items_of self.old) types.old.table fact }
        requires family { IsFamily (items_of self.old) family }
        requires own { HasAll types.old.table own.terms }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures has { IfOk result (Has types.new.table) }
    {
        self.tie_lifetimes(&mut own)?;
        let ty = self.apply(types, fact, family, own)?;
        self.check_normal_size(types, ty)?;
        Ok(ty)
    }

    /// For `left = value` among a bound's arguments.
    pub(crate) fn after_binding_value(
        &mut self,
        types: &mut Inference,
        bindings: Bindings<'a>,
        left: Segment<'a>,
        value: Ty,
    ) -> Next<'a>
        requires ready { IsReady self.old types.old }
        requires bindings { AreBindings (items_of self.old) types.old.table bindings }
        requires has { Has types.old.table value }
        ensures keeps { Continues self.old self.new types.old types.new }
        ensures next { IsNext (items_of self.old) types.new.table result }
    {
        let (trait_id, name) = (bindings.bound.item.id(), left.name());
        let Some(family) = at(name.span(), self.family_named(trait_id, name.as_str()))? else {
            no_arguments(left)?;
            let mut own = Arguments::new();
            own.push(value);
            return self.add_binding(types, bindings, name, &own);
        };
        self.next_family_argument(
            types,
            FamilyArguments::new(FamilyUse::Binding(bindings), family, left, value),
        )
    }
}

fn check_supported(family: Family<'_>, bound: OpenBound<'_>) -> Result<(), Error> {
    if !family.parameters().is_empty() && !bound.is_in_dyn {
        Err(Error::Unsupported(Feature::BindingWithTypes))
    } else if family.parameters().len() > family.type_count() {
        Err(Error::Unsupported(Feature::BindingWithWitnesses))
    } else {
        Ok(())
    }
}
