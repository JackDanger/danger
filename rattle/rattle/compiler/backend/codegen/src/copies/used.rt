// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function that points to a generic one puts the copy behind its descriptor itself, when it first
//! runs, so that the program's start needn't.

ghost { from Rattle.codegen.specs.Internal.Copies use IsKept, IsUsable, UsesOnly };
ghost { from Rattle.codegen.specs.Internal.Descriptions use Describes, IsDescribedIn, Stands };
ghost { from Rattle.codegen.specs.Internal.Index use Every };
ghost { from Rattle.codegen.specs.Internal.Maps use ValuesMeet };
ghost { from Rattle.codegen.specs.Internal.Pieces use UsesNone };
ghost { from Rattle.codegen.specs.Internal.Sides use IsPlaced };
ghost { from Rattle.mir.specs.Items use function_of, generics_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::compare::{Sides, is_same_function};
use crate::copies::spelling::{are_among, are_indices_at};
use crate::copies::values::have_arguments;
use crate::copies::{is_small, last_name, present};
use crate::files::Origin;
use crate::{BuildError, Named};
use base::ItemId;
use limits::CompilationConfig;
use mir::{Entry, Function, FunctionRef, Generics, List, PackedFunction, Term, TermIndex};
use recipes::{Copies, Slots, Use};
use std::collections::HashMap;

/// The copies that recipes may use.
#[derive(Drop)]
pub struct Usable {
    by_callee: Copies,
    descriptions: HashMap<u64, Named<PackedFunction>>,
}

#[derive(Drop)]
pub(crate) struct Uses {
    pub(crate) all: Vec<Use>,
    pub(crate) descriptions: Vec<Named<PackedFunction>>,
}

impl Uses {
    #[never_panics]
    pub(crate) fn none(function: &Function<'_>) -> Self
        ensures {
            Every (IsDescribedIn (function_of function.now).generics result.descriptions) result.all
        }
    {
        Uses {
            all: Vec::new(),
            descriptions: Vec::new(),
        }
    }

    #[never_panics]
    fn add(
        &mut self,
        function: &Function<'_>,
        it: Use,
        description: &Named<PackedFunction>,
        places: &[u32],
    )
        requires {
            Every
              (IsDescribedIn (function_of function.now).generics self.old.descriptions)
              self.old.all
        }
        ensures {
            Every
              (IsDescribedIn (function_of function.now).generics self.new.descriptions)
              self.new.all
        }
    {
        if !stands(&function.generics, &it, description, places) {
            return;
        }
        self.all.push(it);
        self.descriptions.push(copied(description));
    }
}

impl Usable {
    #[never_panics]
    pub fn none() -> Self {
        Usable {
            by_callee: Copies::new(),
            descriptions: HashMap::new(),
        }
    }

    /// Each copy has to be linked, with its thunk.
    #[never_panics]
    pub fn new(descriptions: &[&Named<PackedFunction>], limits: CompilationConfig) -> Self {
        let mut usable = Usable::none();
        for it in descriptions {
            if is_small(it, limits) {
                usable.add(it);
            }
        }
        usable
    }

    #[never_panics]
    fn add(&mut self, it: &Named<PackedFunction>) {
        let Function { generics, body, .. } = it.item().get();
        if let Some(FunctionRef::Function(callee, arguments)) = last_name(body)
            && let Ok(()) = self.by_callee.add(&generics, callee, arguments, it.id())
        {
            self.descriptions.insert(it.id().to_bits(), copied(it));
        }
    }

    #[never_panics]
    pub(crate) fn uses(&self, function: &Function<'_>, slots: &Slots) -> Uses
        ensures {
            Every (IsDescribedIn (function_of function.now).generics result.descriptions) result.all
        }
    {
        let mut uses = Uses::none(function);
        let found = self.by_callee.uses(&function.generics, slots);
        if found.len() == 0 {
            return uses;
        }
        let firsts = self.firsts(&function.generics);
        for it in found {
            if let Some(description) = self.descriptions.get(&it.copy().to_bits())
                && let Some(places) = self.places(&firsts, description)
            {
                uses.add(function, it, description, places.as_slice());
            }
        }
        uses
    }

    /// Where the function first has each term, by its number.
    #[never_panics]
    fn firsts(&self, generics: &Generics<'_>) -> HashMap<u64, u32> {
        let mut firsts = HashMap::new();
        for (place, number) in self.by_callee.known_terms(generics).iter().enumerate() {
            // No index names a term that lies further on.
            if let Some(number) = number
                && let Ok(place) = u32::try_from(place)
            {
                firsts.entry(*number).or_insert(place);
            }
        }
        firsts
    }

    /// Where the function has each of the description's terms, if it has them all.
    #[never_panics]
    fn places(
        &self,
        firsts: &HashMap<u64, u32>,
        description: &Named<PackedFunction>,
    ) -> Option<Vec<u32>> {
        let mut places = Vec::new();
        for number in self
            .by_callee
            .known_terms(&description.item().get().generics)
        {
            places.push(*firsts.get(&number?)?);
        }
        Some(places)
    }
}

#[never_panics]
fn copied(it: &Named<PackedFunction>) -> Named<PackedFunction>
    ensures { result ≡ it.now }
{
    Named::new(it.id(), it.name().clone(), it.item().clone())
}

#[never_panics]
fn stands(
    generics: &Generics<'_>,
    it: &Use,
    description: &Named<PackedFunction>,
    places: &[u32],
) -> bool
    ensures { IsTrue result → Stands (generics_of generics.now) it.now description.now }
{
    let Some((callee, terms)) = described(description) else {
        return false;
    };
    let other = description.item().get().generics;
    let count = other.terms.len();
    if generics.parameter_count != 0 || other.parameter_count != 0 || count > u32::MAX as usize {
        return false;
    }
    if description.id().to_bits() != it.copy().to_bits() {
        return false;
    }
    if callee.to_bits() != it.callee().to_bits() {
        return false;
    }
    let own = listed(generics.terms.clone());
    if !are_among(places, own.as_slice(), other.terms) {
        return false;
    }
    let (wanted, found) = (List::new(terms.as_slice()), List::new(it.terms()));
    are_indices_at(places, count as u32, u32::MAX, wanted, found)
}

#[never_panics]
fn listed<'a>(mut terms: List<'a, Term<'a>>) -> Vec<Term<'a>>
    ensures { result ≡ terms }
{
    let mut all = Vec::new();
    while let Some(term) = terms.next() {
        all.push(term);
    }
    all
}

/// The callee that it stands for, and the terms that are its arguments.
#[never_panics]
fn described(it: &Named<PackedFunction>) -> Option<(ItemId, Vec<TermIndex>)>
    ensures { IfSome result λ found. Describes it.now found.0 found.1 }
{
    let Function {
        generics,
        entry,
        body,
        ..
    } = it.item().get();
    let Entry::Start = entry else {
        return None;
    };
    let Some(FunctionRef::Function(callee, arguments)) = last_name(body) else {
        return None;
    };
    let Ok(terms) = recipes::known_arguments(arguments) else {
        return None;
    };
    if !have_arguments(&generics, terms.as_slice()) {
        return None;
    }
    Some((callee, terms))
}

/// For a link that has no descriptions to compare them with.
#[never_panics]
pub(crate) fn check_none(origins: &[Origin]) -> Result<(), BuildError>
    ensures { IfOk result λ _. Every UsesNone origins.now }
{
    for origin in origins {
        let used = origin.used();
        if used.len() > 0 {
            return Err(BuildError::UnusableCopy(used[0].id()));
        }
    }
    Ok(())
}

#[never_panics]
pub(crate) fn check(sides: &Sides<'_>, copies: &[Named<PackedFunction>]) -> Result<(), BuildError>
    requires { IsPlaced sides.now }
    ensures { IfOk result λ _. Every (UsesOnly sides.now copies.now) sides.now.origins.now }
{
    let kept = with_thunks(sides, copies);
    let places = places_of(kept.as_slice());
    for origin in sides.origins {
        check_origin(sides, copies, kept.as_slice(), &places, origin.used())?;
    }
    Ok(())
}

#[never_panics]
fn with_thunks<'a>(
    sides: &Sides<'_>,
    copies: &'a [Named<PackedFunction>],
) -> Vec<&'a Named<PackedFunction>>
    requires { IsPlaced sides.now }
    ensures { Every (λ it. IsKept sides.now copies.now it.now) result }
{
    let mut kept = Vec::new();
    for it in copies {
        if present::has_thunk(sides, it.id()) {
            kept.push(it);
        }
    }
    kept
}

#[never_panics]
fn places_of(kept: &[&Named<PackedFunction>]) -> HashMap<u64, usize>
    ensures { ValuesMeet (◌< length kept.now) result }
{
    let mut places = HashMap::new();
    for place in 0..kept.len() {
        places.insert(kept[place].id().to_bits(), place);
    }
    places
}

#[never_panics]
fn check_origin(
    sides: &Sides<'_>,
    copies: &[Named<PackedFunction>],
    kept: &[&Named<PackedFunction>],
    places: &HashMap<u64, usize>,
    used: &[Named<PackedFunction>],
) -> Result<(), BuildError>
    requires kept { Every (λ it. IsKept sides.now copies.now it.now) kept.now }
    requires places { ValuesMeet (◌< length kept.now) places.now }
    ensures { IfOk result λ _. Every (IsUsable sides.now copies.now) used.now }
{
    for it in used {
        let Some(place) = places.get(&it.id().to_bits()) else {
            return Err(BuildError::UnusableCopy(it.id()));
        };
        if !is_usable(sides, copies, kept, *place, it) {
            return Err(BuildError::UnusableCopy(it.id()));
        }
    }
    Ok(())
}

#[never_panics]
fn is_usable(
    _sides: &Sides<'_>,
    _copies: &[Named<PackedFunction>],
    kept: &[&Named<PackedFunction>],
    place: usize,
    it: &Named<PackedFunction>,
) -> bool
    requires kept { Every (λ one. IsKept _sides.now _copies.now one.now) kept.now }
    requires inside { place < length kept.now }
    ensures { IsTrue result → IsUsable _sides.now _copies.now it.now }
{
    if !is_same_function(kept[place], it) {
        return false;
    }
    let Some(_) = described(it) else {
        return false;
    };
    true
}
