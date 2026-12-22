// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Adds the slots of a bound, after those of the bounds inside it.

use super::by_lifetimes::lifetimes_taken;
use super::routes::Sharing;
use super::{Ancestors, Arguments, Form, Region, Scope, Sort, Value, bindings, then};
use crate::functions::idle_bounds::may_dangle;
use crate::scope::lives::Components;
use crate::scope::outlives::has_hidden_lifetime;
use crate::{Error, Feature};
use base::{ItemId, checked};
use stack::{Machine, Step, run};
use types::{BoundRef, ContentRef, PartRef, TraitRef, TypeRef};

/// What bounds give, each after the index of each part on the way to it.
type Fixed<'a> = Vec<(Vec<u32>, Given<'a>)>;

/// The `&'a u8` and the `'a` of `Item<'a> = &'a u8`.
#[derive(Clone, Drop)]
pub(super) struct Given<'a> {
    pub(super) value: Value<'a>,
    pub(super) regions: Vec<Region>,
}

#[derive(Drop)]
struct Assumption<'a> {
    bound: BoundRef<'a>,
    at: Arguments<'a>,
    /// The lifetimes that its subject takes.
    taken: Vec<Region>,
    path: Vec<u32>,
    /// The parts that a subtrait's bound fixes.
    outer: Fixed<'a>,
    /// How many bounds lead to it.
    depth: usize,
    sharing: Sharing,
    /// Its impl, if that is known.
    known: Option<Value<'a>>,
    ghost has_path: { 0 < length path },
}

/// All that decides which bounds a bound leads to.
#[derive(Drop, PartialEq)]
struct Outline {
    of: ItemId,
    has_lifetimes: bool,
    fixed: Vec<Vec<u32>>,
}

impl Assumption<'_> {
    fn outline(&self) -> Outline {
        let mut fixed = Vec::new();
        for (route, _) in bindings(self.bound.ty) {
            fixed.push(route);
        }
        for (route, _) in &self.outer {
            fixed.push(route.clone());
        }
        Outline {
            of: self.bound.of.id(),
            has_lifetimes: !self.taken.is_empty() || !lifetimes_taken(self.bound).is_empty(),
            fixed,
        }
    }
}

/// A witness whose own slots are still to come.
#[derive(Drop)]
struct Assumed<'a> {
    witness: Value<'a>,
    of: TraitRef<'a>,
    subject: String,
    name: String,
    path: Vec<u32>,
    /// How many parts it has so far.
    count: u32,
    /// The depth of the bounds inside it.
    deeper: usize,
    sharing: Sharing,
    known: Option<Value<'a>>,
    ghost has_path: { 0 < length path },
}

/// What its parts are made from.
#[derive(Drop)]
struct Inside<'a> {
    parts: Vec<PartRef<'a>>,
    self_type: Value<'a>,
    arguments: Arguments<'a>,
    given: Vec<Region>,
    fixed: Fixed<'a>,
}

#[derive(Drop)]
struct FamilyBounds<'a> {
    /// Those of the last family, each with the family's witness. The next is last.
    pending: Vec<(Value<'a>, Assumption<'a>)>,
    next_part: u32,
}

#[derive(Drop)]
enum Frame<'a> {
    Part(Assumed<'a>, Inside<'a>),
    /// With the family's witness.
    BoundOfFamily(Assumed<'a>, FamilyBounds<'a>, Value<'a>),
}

type Next<'a> = Step<Assumption<'a>, Frame<'a>, Result<Value<'a>, Error>>;

#[derive(Drop)]
struct Assuming<'s, 'a> {
    scope: &'s mut Scope<'a>,
    above: Ancestors<Outline>,
}

impl<'a> Machine<Assumption<'a>> for Assuming<'_, 'a> {
    type Frame = Frame<'a>;

    type Value = Result<Value<'a>, Error>;

    fn start(&mut self, task: Assumption<'a>) -> Next<'a> {
        if self.above.repeats(task.depth, task.outline()) {
            return Step::Done(Err(Error::EndlessBound));
        }
        Step::or_error(self.scope.start_assuming(task, self.above.len()))
    }

    fn resume(&mut self, frame: Frame<'a>, value: Result<Value<'a>, Error>) -> Next<'a> {
        let value = match value {
            Ok(value) => value,
            Err(error) => return Step::Done(Err(error)),
        };
        Step::or_error(self.scope.resume_assuming(frame, value))
    }
}

impl<'a> Scope<'a> {
    /// Adds a bound's slots, and returns its witness.
    pub(super) fn assume(
        &mut self,
        bound: BoundRef<'a>,
        at: Arguments<'a>,
        path: &[u32],
        may_use_impls: bool,
    ) -> Result<Value<'a>, Error>
        requires { 0 < length path.now }
    {
        let task = Assumption {
            bound,
            at,
            taken: Vec::new(),
            path: path.to_vec(),
            outer: Vec::new(),
            depth: 0,
            sharing: Sharing::outermost(may_use_impls),
            known: None,
        };
        let earlier = self.reserved.len();
        let mut assuming = Assuming {
            scope: self,
            above: Ancestors::new(),
        };
        let witness = run(&mut assuming, task);
        assuming.scope.reserved.truncate(earlier);
        witness
    }

    fn start_assuming(&mut self, task: Assumption<'a>, deeper: usize) -> Result<Next<'a>, Error> {
        let Assumption {
            bound,
            at,
            taken,
            path,
            mut outer,
            depth,
            sharing,
            known,
        } = task;
        let (of, written) = (bound.of, self.evaluate_bound(bound, &at)?);
        let (subject, opened) = (self.name_for(&written.values[0]), lifetimes_taken(bound));
        if !opened.is_empty() && !taken.is_empty() {
            return Err(Error::Unsupported(Feature::BoundOfFamily));
        }
        let mut arguments = self.open_binder(&written, &opened);
        let self_type = arguments.values[0].clone();
        let given = if opened.is_empty() {
            taken
        } else {
            opened.clone()
        };

        let witness = self.add_node(Form::Assumed(of), arguments.clone(), &given);
        arguments.values.push(witness.clone());

        let mut fixed = Vec::new();
        for (route, ty) in bindings(bound.ty) {
            let mut binding = self.evaluate_given(ty, &at)?;
            binding.value = self.without_binder(&binding.value, &opened);
            fixed.push((route, binding));
        }
        fixed.append(&mut outer);

        let name = self.name_bound(&subject, of, depth == 0);

        let it = Assumed {
            witness,
            of,
            subject,
            name,
            path,
            count: 0,
            deeper,
            sharing: sharing.at(of),
            known,
        };
        let inside = Inside {
            parts: of.parts(),
            self_type,
            arguments,
            given,
            fixed,
        };
        self.assume_parts(it, inside)
    }

    /// Only a generic associated type's is still a binding.
    fn evaluate_given(&mut self, ty: TypeRef<'a>, at: &Arguments<'a>) -> Result<Given<'a>, Error> {
        let Some(ContentRef::Binding(_, inner)) = ty.content() else {
            let value = self.evaluate(ty, at)?;
            return Ok(Given {
                value,
                regions: Vec::new(),
            });
        };

        let value = self.evaluate(inner, at)?;
        let Arguments { regions, .. } = self.evaluate_after(ty, 1, at)?;
        Ok(Given { value, regions })
    }

    fn assume_parts(&mut self, mut it: Assumed<'a>, inside: Inside<'a>) -> Result<Next<'a>, Error> {
        while let Some(part) = inside.parts.get(it.count as usize).copied() {
            let (index, given) = (it.count, inside.given.as_slice());
            let (longer, within) = (then(&it.path, index), fixed_within(&inside.fixed, index));

            let value = match (part, within.first()) {
                _ if index == 0 => inside.self_type.clone(),
                (PartRef::Family(_), None)
                    if given.is_empty()
                        && let Some(of) = self.type_family(&it.witness, index) =>
                    self.assume_type_family(
                        of.family,
                        &inside.self_type,
                        &inside.arguments,
                        &longer,
                    )?,
                (PartRef::Family(_), binding) => {
                    let (Some(family), []) = (self.family_in(&it.witness, index)?, given) else {
                        return Err(Error::Unsupported(Feature::NestedFamily));
                    };
                    self.assume_family(
                        family,
                        &inside.self_type,
                        &inside.arguments,
                        binding.map(|it| &it.1),
                        &longer,
                    )?
                }
                (_, Some((route, ty))) if route.is_empty() => ty.value.clone(),
                (PartRef::Type(name), _) => self.add_open_type(
                    format!("{}-{name}", it.subject),
                    given,
                    &longer,
                )?,
                (PartRef::Witness(bound), _) if it.of.leaves_out(index as usize) => {
                    let arguments = self.evaluate_bound(bound, &inside.arguments)?;
                    let witness = self.add_node(Form::Assumed(bound.of), arguments, given);
                    self.left_out.push(witness.clone());
                    witness
                }
                (PartRef::Witness(bound), _) => {
                    let (sharing, at) = (
                        it.sharing.in_part(it.of, &it.witness, index),
                        &inside.arguments,
                    );
                    let known = self.known_part(
                        sharing,
                        it.known.as_ref(),
                        it.of,
                        index,
                        bound,
                        at,
                    )?;
                    let inner = Assumption {
                        bound,
                        at: inside.arguments.clone(),
                        taken: given.to_vec(),
                        path: longer,
                        outer: within,
                        depth: it.deeper,
                        sharing,
                        known,
                    };
                    return Ok(Step::Call(inner, Frame::Part(it, inside)));
                }
            };
            self.add_next_part(&mut it, value);
        }

        let all = FamilyBounds {
            pending: Vec::new(),
            next_part: 0,
        };
        self.assume_family_bounds(it, all)
    }

    fn add_next_part(&mut self, it: &mut Assumed<'a>, part: Value<'a>) {
        self.add_part(&it.witness, part);
        it.count = it.count.saturating_add(1);
    }

    /// These come after a trait's other parts, since they may mention any of those.
    fn assume_family_bounds(
        &mut self,
        it: Assumed<'a>,
        mut rest: FamilyBounds<'a>,
    ) -> Result<Next<'a>, Error> {
        loop {
            if let Some((family, inner)) = rest.pending.pop() {
                return Ok(Step::Call(inner, Frame::BoundOfFamily(it, rest, family)));
            }
            if rest.next_part >= it.count {
                return Ok(Step::Done(self.add_own_slots(it)));
            }
            rest.pending = self.bounds_of_family(&it, rest.next_part)?;
            rest.next_part += 1;
        }
    }

    /// There are none unless the part is a family that takes no type. The first is last.
    fn bounds_of_family(
        &mut self,
        outer: &Assumed<'a>,
        index: u32,
    ) -> Result<Vec<(Value<'a>, Assumption<'a>)>, Error> {
        let mut all = Vec::new();
        let Some(family) = self.family_in(&outer.witness, index)? else {
            return Ok(all);
        };
        let witness = self.part(&outer.witness, index)?;
        let inside = self.bound_of(&witness)?.1;
        self.add_provisos(&then(&outer.path, index), family.provisos(), &inside)?;

        for (position, part) in family.as_trait().parts().iter().enumerate().rev() {
            if let PartRef::Witness(bound) = part {
                let inner = Assumption {
                    bound: *bound,
                    at: inside.clone(),
                    taken: witness.given(),
                    path: then(&then(&outer.path, index), checked::to_u32(position)),
                    outer: Vec::new(),
                    depth: outer.deeper,
                    sharing: outer.sharing.in_family(),
                    known: None,
                };
                all.push((witness.clone(), inner));
            }
        }
        Ok(all)
    }

    fn resume_assuming(&mut self, frame: Frame<'a>, value: Value<'a>) -> Result<Next<'a>, Error> {
        match frame {
            Frame::Part(mut it, inside) => {
                self.add_next_part(&mut it, value);
                self.assume_parts(it, inside)
            }
            Frame::BoundOfFamily(it, rest, family) => {
                self.add_part(&family, value);
                self.assume_family_bounds(it, rest)
            }
        }
    }

    fn shared_bounds(&self) -> Vec<Value<'a>> {
        let mut shared = Vec::new();
        for bound in self.bounds.iter().skip(self.first_shared) {
            shared.push(bound.clone());
        }
        shared
    }

    fn add_own_slots(&mut self, it: Assumed<'a>) -> Result<Value<'a>, Error> {
        for part in 0..it.count {
            if let Some(of) = self.type_family(&it.witness, part) {
                self.assume_bounds_of_type(of.family, &it.path)?;
            }
        }

        self.reserved.retain(|other| *other != it.name);
        self.lives.note_bound(&it.witness);
        if !it.of.get().is_marker() {
            let name = it.name.clone();
            self.add_slot(&format!("{name}-witness"), Sort::Witness, &it.path)?;
            let can_last = self.lives.is_open && !may_dangle(self.item, &it.path);
            let has_others = Components::of_bound(&it.witness).has_others;
            if can_last && has_others {
                self.lives.with_families.push(it.witness.clone());
            }
            if can_last && !has_others {
                self.lives.bounds.push(it.witness.clone());
            } else if self.lives.is_on_static(&it.witness) {
                // Its lifetime is `'static`.
            } else if self.lives.is_on_outliving(&it.witness) {
                let slot = self.add_slot(
                    &format!("{name}-lifetime"),
                    Sort::HiddenLifetime,
                    &it.path,
                )?;
                self.lives
                    .of_witnesses
                    .push((it.witness.clone(), slot.index));
            } else if has_hidden_lifetime(it.of) {
                self.add_slot(&format!("{name}-lifetime"), Sort::HiddenLifetime, &it.path)?;
            }

            let earlier = self.shared_bounds();
            self.add_route(
                &it.witness,
                &it.path,
                it.sharing,
                &earlier,
                it.known.as_ref(),
            );
            let first = self.first_route(&it.witness);
            self.naming.set_record(&name, first.number() as u64);
            if first.is(&it.witness) {
                self.add_slot(&name, Sort::Members, &it.path)?;
            }
        }
        self.bounds.push(it.witness.clone());
        Ok(it.witness.clone())
    }
}

/// Those whose route starts with this part, each with the rest of its route.
fn fixed_within<'a>(fixed: &[(Vec<u32>, Given<'a>)], index: u32) -> Fixed<'a> {
    let mut within = Vec::new();
    for (route, value) in fixed {
        if let [first, rest @ ..] = route.as_slice()
            && *first == index
        {
            within.push((rest.to_vec(), value.clone()));
        }
    }
    within
}
