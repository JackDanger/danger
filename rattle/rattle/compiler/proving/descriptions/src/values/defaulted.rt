// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A witness that a `dyn` hides. Its trait's clauses see it at its default members.

use super::inherited::open_routes;
use super::{
    Arguments, Node, Region, Trail, Value, Values, bindings, fixed_part, fixed_within, if_described,
};
use crate::Error;
use types::{Awaited, BoundRef, Head, HeadRef, Part, PartRef, TraitRef};
use walk::OwnedPreorder;

/// `Future`'s part after `Self`.
const OUTPUT: usize = 1;

/// What is fixed below a witness, each after its route from there.
type Below<'a> = Vec<(Vec<usize>, Value<'a>)>;

/// Each completes the witness that it names first. The number is how many bounds lead to its parts.
#[derive(Drop)]
enum Job<'a> {
    AddPart(Value<'a>, Value<'a>),
    AddBound(Value<'a>, BoundRef<'a>, Arguments<'a>, Below<'a>, usize),
    /// The arguments are the trait's, and then the witness.
    FillTables(Value<'a>, Arguments<'a>, usize),
}

impl<'a> Values<'a> {
    /// `subject` is the first argument, and `types` are its associated types, in order. They end
    /// with one for each of the trait's [`open_routes`].
    pub fn defaulted(
        &mut self,
        of: TraitRef<'a>,
        subject: &Value<'a>,
        arguments: &Arguments<'a>,
        types: &[Value<'a>],
    ) -> Result<Value<'a>, Error> {
        self.defaulted_with(of, subject, arguments, types, None)
    }

    /// The same, but a bound on another type may leave an associated type open if no method reads it. The
    /// subject then stands in for it.
    pub fn defaulted_in_dyn(
        &mut self,
        of: TraitRef<'a>,
        subject: &Value<'a>,
        arguments: &Arguments<'a>,
        types: &[Value<'a>],
    ) -> Result<Value<'a>, Error> {
        let unread = if of.methods_read_a_bound() {
            None
        } else {
            Some(subject)
        };
        self.defaulted_with(of, subject, arguments, types, unread)
    }

    fn defaulted_with(
        &mut self,
        of: TraitRef<'a>,
        subject: &Value<'a>,
        arguments: &Arguments<'a>,
        types: &[Value<'a>],
        unread: Option<&Value<'a>>,
    ) -> Result<Value<'a>, Error> {
        if !of.can_spell_out_members() {
            return Err(Error::AtSearchLimit);
        }

        let (routes, mut below) = (open_routes(of), Vec::new());
        let mut position = types.len().saturating_sub(routes.len());
        for route in routes {
            below.push((
                route,
                types.get(position).cloned().ok_or(Error::NotDescribedYet)?,
            ));
            position = position.saturating_add(1);
        }

        let mut trail = Trail::new(self.items);
        let (witness, jobs) = self.start_defaulted(
            of,
            subject,
            arguments,
            types,
            &below,
            trail.enter(0, of)?,
        )?;
        let mut agenda = OwnedPreorder::over(jobs);
        while let Some(job) = agenda.next() {
            match &job {
                Job::AddPart(owner, part) => self.add_part(owner, part),
                Job::AddBound(owner, bound, at, below, depth) => {
                    let deeper = trail.enter(*depth, bound.of)?;
                    agenda.enter(self.add_bound(
                        owner,
                        *bound,
                        at,
                        (below.clone(), unread),
                        deeper,
                    )?);
                }
                Job::FillTables(owner, inside, depth) => agenda.enter(self.fill_tables(
                    owner, inside, *depth,
                )?),
            }
        }
        Ok(witness)
    }

    /// The witness, and the jobs that complete it.
    fn start_defaulted(
        &mut self,
        of: TraitRef<'a>,
        subject: &Value<'a>,
        arguments: &Arguments<'a>,
        types: &[Value<'a>],
        below: &Below<'a>,
        depth: usize,
    ) -> Result<(Value<'a>, Vec<Job<'a>>), Error> {
        let mut types = types.iter();
        let witness = self.add(Node::Defaulted(of, arguments.clone(), vec![subject.clone()]));
        let mut inside = arguments.clone();
        inside.values.push(witness.clone());

        let mut jobs = Vec::new();
        for (index, part) in of.parts().into_iter().enumerate().skip(1) {
            let owner = witness.clone();
            jobs.push(match part {
                PartRef::Type(_) => Job::AddPart(
                    owner,
                    types.next().cloned().ok_or(Error::NotDescribedYet)?,
                ),
                PartRef::Witness(bound) if of.leaves_out(index) => Job::AddPart(
                    owner,
                    self.left_out(bound.of),
                ),
                PartRef::Witness(_) if let Some(shared) = part_in(below, index) => Job::AddPart(
                    owner, shared,
                ),
                PartRef::Witness(bound) => Job::AddBound(
                    owner,
                    bound,
                    inside.clone(),
                    fixed_within(below, index),
                    depth,
                ),
                PartRef::Family(family) => {
                    let (family, mut parts) = (if_described(family)?, vec![subject.clone()]);
                    if family.get().has_type() && of.awaited_at(family.index()).is_none() {
                        parts.push(types.next().cloned().ok_or(Error::NotDescribedYet)?);
                    }
                    let table = Node::Defaulted(family.as_trait(), Arguments::none(), parts);
                    Job::AddPart(owner, self.add(table))
                }
            });
        }
        jobs.push(Job::FillTables(witness.clone(), inside, depth));
        Ok((witness, jobs))
    }

    fn fill_tables(
        &mut self,
        witness: &Value<'a>,
        inside: &Arguments<'a>,
        depth: usize,
    ) -> Result<Vec<Job<'a>>, Error> {
        let mut jobs = Vec::new();
        for (family, table) in self.families_of(witness)? {
            let at = inside.clone().with_arguments(family.get().lifetime_count());
            if let Some(of) = self.trait_of(witness)
                && let Some(it) = of.awaited_at(family.index())
                && family.get().has_type()
            {
                let object = self.object_for(it, &at)?;
                self.add_part(&table, &object);
            }
            for part in family.as_trait().parts() {
                if let PartRef::Witness(bound) = part {
                    jobs.push(Job::AddBound(table.clone(), bound, at.clone(), Vec::new(), depth));
                }
            }
        }
        Ok(jobs)
    }

    /// The `dyn Future<Output = ..> + Drop` that stands for a method's future.
    fn object_for(&mut self, it: Awaited<'a>, at: &Arguments<'a>) -> Result<Value<'a>, Error> {
        let output = fixed_part(it.future.1.ty, OUTPUT).ok_or(Error::NotDescribedYet)?;
        let (mut listed, fixed) = (Arguments::none(), vec![self.evaluate(output, at)?]);
        listed.regions.push(Region::Static);
        listed.values.push(self.listed_as(it.future.1, fixed, at));
        listed
            .values
            .push(self.listed_as(it.drop.1, Vec::new(), at));
        Ok(self.add(Node::Built(HeadRef::Plain(Head::Dyn), listed)))
    }

    fn listed_as(
        &mut self,
        bound: BoundRef<'a>,
        fixed: Vec<Value<'a>>,
        at: &Arguments<'a>,
    ) -> Value<'a> {
        let mut own = Arguments::none();
        own.values = fixed;
        own.levels = at.levels_of(bound.ty);
        self.add(Node::Built(
            HeadRef::Bound {
                of: bound.of,
                binds: 0,
                has_self: false,
            },
            own,
        ))
    }

    fn add_bound(
        &mut self,
        owner: &Value<'a>,
        bound: BoundRef<'a>,
        at: &Arguments<'a>,
        (mut below, unread): (Below<'a>, Option<&Value<'a>>),
        depth: usize,
    ) -> Result<Vec<Job<'a>>, Error> {
        let open = open_routes(bound.of);
        for (route, ty) in bindings(bound.ty) {
            if leads_to_any(&route, &open) {
                below.push((route, self.evaluate(ty, at)?));
            }
        }

        let mut types = Vec::new();
        for (index, part) in bound.of.get().parts().iter().enumerate().skip(1) {
            if let Part::Type(_) = part {
                types.push(match fixed_part(bound.ty, index) {
                    Some(fixed) => self.evaluate(fixed, at)?,
                    None => match part_in(&below, index) {
                        Some(given) => given,
                        None => unread.cloned().ok_or(Error::NotDescribedYet)?,
                    },
                });
            }
        }
        let (subject, arguments) = self.first_and_arguments(bound.ty, bound.subject, at)?;
        let (witness, mut jobs) = self.start_defaulted(
            bound.of, &subject, &arguments, &types, &below, depth,
        )?;
        jobs.push(Job::AddPart(owner.clone(), witness));
        Ok(jobs)
    }
}

fn part_in<'a>(below: &Below<'a>, index: usize) -> Option<Value<'a>> {
    for (route, value) in below {
        if let &[only] = route.as_slice()
            && only == index
        {
            return Some(value.clone());
        }
    }
    None
}

fn leads_to_any(start: &[usize], routes: &[Vec<usize>]) -> bool {
    for route in routes {
        if route.as_slice().starts_with(start) {
            return true;
        }
    }
    false
}
