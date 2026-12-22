// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Associated types that take types.
//!
//! The type, and the witness and members of each of its bounds, have a slot that is a function of the
//! arguments. A family's witness at some arguments is a *root*, and each use makes a new one.

use super::evaluating::{At, Frame, Next, Task, UseOfBound, start_bound};
use super::{Ancestors, Arguments, Form, Scope, Slot, Sort, Value, fixed_part, then};
use crate::names::take_from;
use crate::{Error, Feature, Flaw, is_generic_method};
use base::checked;
use stack::{Stack, Step, run};
use types::{BoundRef, FAMILY_TYPE, FamilyRef, HeadRef, PartRef, TraitImplRef, TraitRef, TypeRef};

/// A root, or something that comes from one.
#[derive(Clone, Drop)]
pub struct Applied<'a> {
    pub(super) value: Value<'a>,
    pub root: Value<'a>,
    /// That of its slots. The parts that lead to it from the root start at `from_root`.
    pub path: Vec<u32>,
    pub from_root: usize,
}

/// A part of a witness that is such a family.
#[derive(Clone, Drop)]
pub struct TypeFamily<'a> {
    pub family: FamilyRef<'a>,
    outer: Value<'a>,
    /// If the witness is an impl, the family's impl in it.
    hidden: Option<TraitImplRef<'a>>,
}

impl<'a> TypeFamily<'a> {
    pub(crate) fn of_assumed(outer: Value<'a>, family: FamilyRef<'a>) -> Self {
        TypeFamily {
            family,
            outer,
            hidden: None,
        }
    }

    pub(crate) fn outer(&self) -> &Value<'a> {
        &self.outer
    }
}

/// A root whose parts from `index` on are still to be started.
#[derive(Drop)]
pub(crate) struct RootParts<'c, 'a> {
    root: Applied<'a>,
    own: Vec<Value<'a>>,
    inside: At<'c, 'a>,
    parts: Vec<PartRef<'a>>,
    index: usize,
}

/// A bound whose witness will come from a root.
#[derive(Drop)]
pub(crate) struct BoundOfRoot<'a> {
    bound: BoundRef<'a>,
    root: Value<'a>,
    path: Vec<u32>,
    from_root: usize,
    ghost has_path: { 0 < length path },
}

/// The witness of a `BoundOfRoot`, whose parts from `index` on are still to be started.
#[derive(Drop)]
pub(crate) struct AppliedParts<'c, 'a> {
    witness: Applied<'a>,
    bound: TypeRef<'a>,
    at: At<'c, 'a>,
    inside: At<'c, 'a>,
    parts: Vec<PartRef<'a>>,
    index: usize,
    ghost has_path: { 0 < length witness.path },
}

/// A bound whose parts before `index` have their slots.
#[derive(Drop)]
struct OpenBound<'a> {
    ty: TypeRef<'a>,
    of: TraitRef<'a>,
    /// It is empty until `named`.
    name: String,
    path: Vec<u32>,
    parts: Vec<PartRef<'a>>,
    index: usize,
    ghost has_path: { 0 < length path },
}

impl<'a> Applied<'a> {
    fn bound_of_part(&self, bound: BoundRef<'a>, index: usize) -> BoundOfRoot<'a> {
        BoundOfRoot {
            bound,
            root: self.root.clone(),
            path: then(&self.path, checked::to_u32(index)),
            from_root: self.from_root,
        }
    }
}

impl<'a> BoundOfRoot<'a> {
    pub(super) fn start<'c>(self, at: At<'c, 'a>) -> Next<'c, 'a> {
        start_bound(self.bound, at, UseOfBound::Apply(self))
    }
}

impl<'a> OpenBound<'a> {
    fn new(ty: TypeRef<'a>, path: Vec<u32>) -> Result<Self, Error>
        requires { 0 < length path }
    {
        let HeadRef::Bound { of, binds: 0, .. } = ty.head_ref() else {
            return Err(Error::Unsupported(Feature::BoundOfFamily));
        };
        Ok(OpenBound {
            ty,
            of,
            name: String::new(),
            path,
            parts: of.parts(),
            index: 1,
        })
    }

    fn next_inner_bound(&mut self) -> Result<Option<Self>, Error> {
        while let Some(part) = self.parts.get(self.index).copied() {
            let index = checked::to_u32(self.index);
            self.index += 1;

            match (part, fixed_part(self.ty, index)) {
                (PartRef::Family(_), _) => return Err(Error::Unsupported(Feature::NestedFamily)),
                (PartRef::Type(_), Some(_)) => {}
                (PartRef::Witness(inner), None) => {
                    return Ok(Some(OpenBound::new(inner.ty, then(&self.path, index))?));
                }
                _ => return Err(Error::Unsupported(Feature::BoundOfFamily)),
            }
        }
        Ok(None)
    }
}

impl<'a> Scope<'a> {
    /// A part of a witness, if that is a family that takes types.
    pub fn type_family(&self, witness: &Value<'a>, index: u32) -> Option<TypeFamily<'a>> {
        let (family, hidden) = match witness.form() {
            Form::Assumed(of) => (of.family(index)?, None),
            Form::Impl(it) => {
                let (family, hidden) = it.implementation.hidden_impl(index as usize)?;
                (family, Some(hidden))
            }
            _ => return None,
        };
        if family.type_count() == 0 {
            return None;
        }
        Some(TypeFamily {
            family,
            outer: witness.clone(),
            hidden,
        })
    }

    pub fn applied(&self, value: &Value<'a>) -> Option<Applied<'a>> {
        self.applied.iter().find(|it| it.value.is(value)).cloned()
    }

    /// A root's family, its outer witness, and then its own arguments.
    pub fn arguments_of_root(
        &mut self,
        root: &Value<'a>,
    ) -> Result<(FamilyRef<'a>, Value<'a>, Vec<Value<'a>>), Error> {
        let (of, at) = self.bound_of(root)?;
        split_root(of, at)
    }

    pub(crate) fn slot_at(&self, sort: Sort, path: &[u32]) -> Result<Slot, Error> {
        self.slots()
            .iter()
            .find(|slot| slot.sort == sort && slot.path.as_slice() == path)
            .cloned()
            .ok_or(Error::BoundsOutOfOrder)
    }

    pub fn root(&mut self, of: &TypeFamily<'a>, own: &[Value<'a>]) -> Result<Value<'a>, Error> {
        run(self, Task::Root(of.clone(), own.to_vec()))
    }

    pub(super) fn start_root<'c>(
        &mut self,
        of: TypeFamily<'a>,
        own: Vec<Value<'a>>,
    ) -> Result<Next<'c, 'a>, Error> {
        let TypeFamily {
            family,
            outer,
            hidden,
        } = of;
        if family.lifetime_count() > 0 {
            return Err(Error::Unsupported(Feature::Family));
        }

        let mut at = outer.arguments();
        if let Some(hidden) = hidden {
            at.values.extend_from_slice(&own);
            return Ok(Step::Done(Ok(self.witness_of(hidden, at))));
        }

        let table = self.held_part(&outer, family.index())?;
        let path = self
            .tables
            .iter()
            .find(|it| it.0.is(&table))
            .ok_or(Error::Unsupported(Feature::OtherType))?
            .1
            .clone();
        at.values.push(outer);
        let self_type = at.values[0].clone();
        at.values.extend_from_slice(&own);
        let root = self.add_node(Form::Assumed(family.as_trait()), at.clone(), &[]);
        let applied = Applied {
            value: root.clone(),
            root: root.clone(),
            from_root: path.len(),
            path,
        };
        self.add_part(&root, self_type);
        self.applied.push(applied.clone());
        at.values.push(root);

        self.next_part_of_root(RootParts {
            root: applied,
            own,
            inside: At::made(at),
            parts: family.as_trait().parts(),
            index: 1,
        })
    }

    fn next_part_of_root<'c>(&mut self, mut it: RootParts<'c, 'a>) -> Result<Next<'c, 'a>, Error> {
        while let Some(part) = it.parts.get(it.index).copied() {
            let index = it.index;
            it.index += 1;

            if let PartRef::Witness(bound) = part {
                let inner = it.root.bound_of_part(bound, index);
                return Ok(Step::Call(
                    Task::AppliedBound(inner, it.inside.clone()),
                    Frame::PartOfRoot(it),
                ));
            }

            let path = then(&it.root.path, checked::to_u32(index));
            let slot = self.slot_at(Sort::Family, &path)?;
            let value = self.add_node(
                Form::Variable(slot),
                Arguments {
                    values: it.own.clone(),
                    regions: Vec::new(),
                    levels: Vec::new(),
                },
                &[],
            );
            self.applied.push(Applied {
                value: value.clone(),
                root: it.root.value.clone(),
                path,
                from_root: it.root.from_root,
            });
            self.add_part(&it.root.value, value);
        }
        Ok(Step::Done(Ok(it.root.value.clone())))
    }

    pub(super) fn after_part_of_root<'c>(
        &mut self,
        it: RootParts<'c, 'a>,
        part: Value<'a>,
    ) -> Result<Next<'c, 'a>, Error> {
        self.add_part(&it.root.value, part);
        self.next_part_of_root(it)
    }

    pub(super) fn after_applied_bound<'c>(
        &mut self,
        it: BoundOfRoot<'a>,
        at: At<'c, 'a>,
        self_type: Value<'a>,
        mut inside: Arguments<'a>,
    ) -> Result<Next<'c, 'a>, Error> {
        let BoundOfRoot {
            bound,
            root,
            path,
            from_root,
        } = it;
        // These witnesses get no slots, so the limit in `add_slot` doesn't cover them.
        if self.applied.iter().filter(|it| it.root.is(&root)).count()
            >= self.items.get().limits().max_implied_bounds
        {
            return Err(Error::Reached(limits::Limit::ImpliedBounds));
        }

        let witness = Applied {
            value: self.add_node(Form::Assumed(bound.of), inside.clone(), &[]),
            root,
            path,
            from_root,
        };
        self.applied.push(witness.clone());
        inside.values.push(witness.value.clone());

        let parts = bound.of.parts();
        if parts.is_empty() {
            return Ok(Step::Done(Ok(witness.value.clone())));
        }
        let rest = AppliedParts {
            witness,
            bound: bound.ty,
            at,
            inside: At::made(inside),
            parts,
            index: 1,
        };
        self.after_part_of_applied(rest, self_type)
    }

    pub(super) fn after_part_of_applied<'c>(
        &mut self,
        mut it: AppliedParts<'c, 'a>,
        part: Value<'a>,
    ) -> Result<Next<'c, 'a>, Error> {
        self.add_part(&it.witness.value, part);

        let index = it.index;
        let Some(next) = it.parts.get(index).copied() else {
            self.add_applied_route(&it.witness.value, &it.witness.root, &it.witness.path);
            return Ok(Step::Done(Ok(it.witness.value.clone())));
        };
        it.index += 1;

        let task = match (next, fixed_part(it.bound, checked::to_u32(index))) {
            (PartRef::Type(_), Some(fixed)) => Task::Evaluate(fixed, it.at.clone()),
            (PartRef::Witness(_), None) if self.is_inside_part(&it.witness, index) => {
                return Err(Error::EndlessBound);
            }
            (PartRef::Witness(inner), None) => Task::AppliedBound(
                it.witness.bound_of_part(inner, index),
                it.inside.clone(),
            ),
            _ => return Err(Error::Unsupported(Feature::BoundOfFamily)),
        };
        Ok(Step::Call(task, Frame::PartOfApplied(it)))
    }

    /// Whether a witness comes from this part of another witness of its trait.
    fn is_inside_part(&self, witness: &Applied<'a>, index: usize) -> bool {
        for outer in &self.applied {
            if let (Form::Assumed(of), Form::Assumed(other)) = (
                witness.value.form(),
                outer.value.form(),
            )
                && let Some(part) = witness.path.get(outer.path.len())
                && of.id() == other.id()
                && *part as usize == index
                && outer.root.is(&witness.root)
                && witness.path.starts_with(&outer.path)
            {
                return true;
            }
        }
        false
    }

    /// Adds the slots of a family's table and of its type.
    pub(super) fn assume_type_family(
        &mut self,
        family: FamilyRef<'a>,
        self_type: &Value<'a>,
        outer: &Arguments<'a>,
        path: &[u32],
    ) -> Result<Value<'a>, Error>
        requires { 0 < length path.now }
    {
        if family.lifetime_count() > 0
            || family.has_type() && family.parameters().len() > family.type_count()
        {
            return Err(Error::Unsupported(Feature::Family));
        }

        let subject = self.name_for(self_type);
        if family.has_type() {
            let name = self.name_type(format!("{subject}-{}", family.item().name()));
            self.add_slot(&name, Sort::Family, &then(path, FAMILY_TYPE))?;
        }
        self.add_slot(
            &self.unused_name(format!("{subject}-table")),
            Sort::Witness,
            path,
        )?;

        let table = self.add_node(Form::Assumed(family.as_trait()), outer.clone(), &[]);
        self.add_part(&table, self_type.clone());
        self.tables.push((table.clone(), path.to_vec()));
        Ok(table)
    }

    /// Adds the slots of the bounds' family, which is a part of the witness at this path.
    pub(super) fn assume_bounds_of_type(
        &mut self,
        family: FamilyRef<'a>,
        outer: &[u32],
    ) -> Result<(), Error> {
        for (index, part) in family.as_trait().parts().iter().enumerate() {
            if let PartRef::Witness(bound) = part {
                let ty = self.slot_at(
                    Sort::Family,
                    &then(&then(outer, family.index().saturating_sub(1)), FAMILY_TYPE),
                )?;
                self.add_bound_slots(
                    bound.ty,
                    &ty.name,
                    then(&then(outer, family.index()), checked::to_u32(index)),
                )?;
            }
        }
        Ok(())
    }

    /// Those of its supertraits come first.
    fn add_bound_slots(
        &mut self,
        bound: TypeRef<'a>,
        stem: &str,
        path: Vec<u32>,
    ) -> Result<(), Error>
        requires { 0 < length path }
    {
        let (mut open, mut above) = (Stack::new(), Ancestors::new());
        open.push(self.named(OpenBound::new(bound, path)?, stem));

        while let Some(mut last) = open.pop() {
            if above.repeats(last.path.len(), last.of.id()) {
                return Err(Error::Unsupported(Feature::BoundOfFamily));
            }
            match last.next_inner_bound()? {
                Some(inner) => {
                    open.push(last);
                    open.push(self.named(inner, stem));
                }
                None => self.add_slots_of_trait(last.of, &last.name, &last.path)?,
            }
        }
        Ok(())
    }

    fn named(&mut self, mut bound: OpenBound<'a>, stem: &str) -> OpenBound<'a> {
        bound.name = self.name_bound(stem, bound.of, false);
        bound
    }

    fn add_slots_of_trait(
        &mut self,
        of: TraitRef<'a>,
        name: &String,
        path: &[u32],
    ) -> Result<(), Error>
        requires { 0 < length path.now }
    {
        self.reserved.retain(|other| other != name);
        if of.get().is_marker() {
            return Ok(());
        }

        self.add_slot(&format!("{name}-witness"), Sort::FamilyWitness, path)?;
        self.add_slot(name, Sort::FamilyMembers, path)?;
        for (index, method) in of.methods().iter().enumerate() {
            if !is_generic_method(*method) {
                let given = format!("{name}-{}-given", method.item().name());
                self.add_slot(&given, Sort::IsGiven, &then(path, checked::to_u32(index)))?;
            }
        }
        Ok(())
    }
}

/// Takes apart the arguments of a root's trait.
pub(crate) fn split_root<'a>(
    of: TraitRef<'a>,
    mut at: Arguments<'a>,
) -> Result<(FamilyRef<'a>, Value<'a>, Vec<Value<'a>>), Error> {
    let family = of.as_family().ok_or(Error::IllFormed(Flaw::MissingMember))?;

    at.values.pop();
    let own = take_from(
        &mut at.values,
        family.item().generics().inherited() as usize,
    );
    Ok((
        family,
        at.values
            .pop()
            .ok_or(Error::IllFormed(Flaw::MissingArgument))?,
        own,
    ))
}
