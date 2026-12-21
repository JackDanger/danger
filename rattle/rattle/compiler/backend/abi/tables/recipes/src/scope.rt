// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A scope's terms. They follow those of its function, and of each scope around it.

ghost { from Rattle.recipes.specs.Functions use Enters, EntersOne, IsOutermost, IsScopeGraph };
ghost { from Rattle.recipes.specs.Loops use Reaches };
ghost { from Rattle.recipes.specs.Slots use is_function };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::Error;
use crate::graph::Graph;
use crate::slots::{Owner, Slots, Wants};
use limits::MAX_NESTED_OPENINGS;
use mir::Generics;

/// The terms as far as `owner`'s, whose table is `levels` out from the scope's.
#[derive(Drop)]
pub struct Descent {
    graph: Graph,
    owner: Owner,
    levels: usize,
}

pub fn scope_graph(generics: &Generics<'_>, slots: &Slots, scope: &Wants) -> Result<Graph, Error>
    ensures { IfOk result (IsScopeGraph generics.now slots.now.scopes scope.now) }
{
    let path = path_to(slots.scopes.as_slice(), scope.within);
    if path.len() >= MAX_NESTED_OPENINGS {
        return Err(Error::TooLarge);
    }
    let mut descent = Descent::new(generics, path.len() + 1)?;

    descent.enter_all(slots, path.as_slice())?;
    descent.enter(scope)?;
    Ok(descent.graph)
}

impl Descent {
    fn new(generics: &Generics<'_>, levels: usize) -> Result<Descent, Error>
        ensures outermost { IfOk result (IsOutermost generics.now) }
        ensures levels { IfOk result λ it. it.levels ≡ levels }
    {
        let mut graph = Graph::new();
        graph.start(generics, levels)?;
        Ok(Descent {
            graph,
            owner: Owner::Function,
            levels,
        })
    }

    /// The path has the innermost scope first.
    fn enter_all(&mut self, slots: &Slots, path: &[usize]) -> Result<(), Error>
        requires inside { All (λ index. index < length slots.now.scopes) path.now }
        requires levels { length path.now ≤ self.old.levels }
        ensures reaches { OnOk result (Reaches (EntersOne slots.now.scopes) self.old self.new) }
        ensures levels { OnOk result (self.new.levels + length path.now ≡ self.old.levels) }
    {
        for item in 0..path.len() {
            self.enter_at(slots, path[path.len() - 1 - item])?;
        }
        Ok(())
    }

    fn enter_at(&mut self, slots: &Slots, index: usize) -> Result<(), Error>
        requires { index < length slots.now.scopes × 0 < self.old.levels }
        ensures { OnOk result (EntersOne slots.now.scopes self.old self.new) }
    {
        self.enter(slots.scope(index))
    }

    fn enter(&mut self, scope: &Wants) -> Result<(), Error>
        requires { 0 < self.old.levels }
        ensures { OnOk result (Enters scope.now self.old self.new) }
    {
        check_nesting(scope, self.owner)?;
        self.owner = scope.owner;
        self.levels -= 1;

        // Its first argument is its witness.
        self.graph.add_arguments(self.levels, 1);
        self.graph.add_terms(scope.terms.as_list())
    }
}

fn check_nesting(scope: &Wants, outer: Owner) -> Result<(), Error>
    ensures is_within { OnOk result (scope.now.within ≡ outer) }
    ensures is_scope { OnOk result (is_function scope.now.owner ≡ false) }
    ensures is_closed { OnOk result (scope.now.parameter_count ≡ 0) }
{
    let Owner::Scope(_) = scope.owner else {
        return Err(Error::Inconsistent);
    };
    if scope.within != outer || scope.parameter_count > 0 {
        return Err(Error::Inconsistent);
    }
    Ok(())
}

/// The positions of this scope and of those around it.
fn path_to(scopes: &[Wants], innermost: Owner) -> Vec<usize>
    ensures { All (λ index. index < length scopes.now) result }
{
    let (mut path, mut owner) = (Vec::new(), innermost);
    for _level in 0..scopes.len() {
        let index = position_of(scopes, owner);
        if index >= scopes.len() {
            break;
        }
        path.push(index);
        owner = scopes[index].within;
    }
    path
}

/// Gives their count if none is this one.
fn position_of(scopes: &[Wants], owner: Owner) -> usize {
    for index in 0..scopes.len() {
        if scopes[index].owner == owner {
            return index;
        }
    }
    scopes.len()
}
