// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a derivation states at a join. It holds no handle, so reading it needs no table.

ghost { from Rattle.derivation.specs.Handles.Steps use HasJoin, HasPart };
ghost { from Rattle.derivation.specs.Handles.Tables use HasPath, most, path_needs };
ghost { from Rattle.derivation.specs.Handles.Walk use HasContext };

use crate::Derivation;
use crate::context::{Context, State};
use crate::lifetime::Atoms;
use crate::path::{Path, Paths, Projection};
use crate::set::Set;
use body::{Place, Variable};
use borrowck::LocalLifetime;

/// All or part of a variable, or what it points to.
#[derive(Clone, Copy)]
pub struct Part {
    pub variable: Variable,
    pub place: Place,
    /// A slice's elements have no place of their own, so they have the slice's.
    pub is_elements: bool,
}

impl Part {
    fn of(paths: &Paths, path: Path) -> Self
        requires { HasPath paths.now path }
        ensures { HasPart paths.now result }
    {
        let entry = *paths.at(path);
        let is_elements = match entry.from {
            Some((outer, Projection::Behind(_))) => paths.at(outer).place == entry.place,
            _ => false,
        };
        Part {
            variable: entry.root,
            place: entry.place,
            is_elements,
        }
    }
}

/// One of the lifetimes in a variable's type.
#[derive(Drop)]
struct StatedLifetime {
    variable: Variable,
    position: usize,
    atoms: Atoms,
}

/// A point where the context is stated.
#[derive(Drop)]
pub struct Join {
    alive: Vec<LocalLifetime>,
    variables: Set<Variable>,
    lifetimes: Vec<StatedLifetime>,
    /// Those with a lifetime that has ended.
    expired: Vec<Variable>,
    may_be: Vec<(Part, State)>,
    changed: Vec<Part>,
}

impl Join {
    pub(crate) fn new(out: &Derivation, context: &Context, paths: &[Path]) -> Box<Self>
        requires context { HasContext out.now context.now }
        requires paths { most path_needs paths.now ≤ out.now.paths.len }
        ensures { HasJoin out.now.paths result }
    {
        let (mut lifetimes, mut expired) = (Vec::new(), Vec::new());
        for slot in context.slots() {
            match slot.lifetime {
                Some(lifetime) => lifetimes.push(StatedLifetime {
                    variable: slot.variable,
                    position: slot.position,
                    atoms: out.lifetimes.atoms(lifetime),
                }),
                None => expired.push(slot.variable),
            }
        }

        let (mut may_be, mut changed) = (Vec::new(), Vec::new());
        for (path, state) in context.may_be() {
            may_be.push((Part::of(&out.paths, *path), *state));
        }
        for path in paths {
            if context.has(out.paths.at(*path).root) {
                changed.push(Part::of(&out.paths, *path));
            }
        }

        Box::new(Join {
            alive: context.alive().to_vec(),
            variables: context.variable_set().clone(),
            lifetimes,
            expired,
            may_be,
            changed,
        })
    }

    /// The local lifetimes that have begun and not ended.
    pub fn alive(&self) -> &[LocalLifetime] {
        self.alive.as_slice()
    }

    pub fn has(&self, variable: Variable) -> bool {
        self.variables.contains(variable)
    }

    pub fn has_value(&self, variable: Variable) -> bool {
        self.has(variable) && !self.expired.contains(&variable)
    }

    /// One of the lifetimes in a variable's type, unless it has ended.
    pub fn lifetime(&self, variable: Variable, position: usize) -> Option<&Atoms> {
        for it in &self.lifetimes {
            if it.variable == variable && it.position == position {
                return Some(&it.atoms);
            }
        }
        None
    }

    pub fn may_be(&self) -> &[(Part, State)]
        ensures { result.now ≡ self.now.may_be }
    {
        self.may_be.as_slice()
    }

    /// The outermost places that may have been written or uniquely lent since its statement began.
    /// None has a variant or an index.
    pub fn changed(&self) -> &[Part]
        ensures { result.now ≡ self.now.changed }
    {
        self.changed.as_slice()
    }
}
