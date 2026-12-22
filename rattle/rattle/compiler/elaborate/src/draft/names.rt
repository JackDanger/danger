// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A draft's places, and which one each variable of the source is.

ghost { from Rattle.elaborate.specs.Internal.Bound use bound };
ghost {
  from Rattle.elaborate.specs.Internal.Drafting use Declares, Has, HasAny, HasStep, Keeps, KeepsOps
};
ghost { from Rattle.elaborate.specs.Internal.Ends use place_end, ty_end };
ghost { from RattleLemmas.Options use IfSome };

use crate::draft::{Captured, Declared, Draft};
use crate::place::{Local, Place, Places, Step, Use};
use typeck::{Pattern, Variable};
use types::Ty;

impl Draft {
    #[inline(always)]
    pub fn places(&self) -> &Places
        ensures { (result.now.count ≡ self.now.places) × (result.now.terms ≤ self.now.terms) }
    {
        &self.places
    }

    pub fn parameters(&self) -> &[Declared]
        ensures { Declares self.now result.now }
    {
        &self.parameters
    }

    pub fn add_parameter(&mut self, local: Local, ty: Ty) -> Place
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
        ensures typed { self.new.terms ≤ max self.old.terms (ty_end ty) }
    {
        let place = self.places.add_variable(local, ty);
        self.parameters.push(Declared { place, local });
        place
    }

    pub fn add_variable(&mut self, local: Local, ty: Ty) -> Place
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
        ensures typed { self.new.terms ≤ max self.old.terms (ty_end ty) }
    {
        self.places.add_variable(local, ty)
    }

    pub fn add_child(&mut self, parent: Place, step: Step, ty: Ty) -> Place
        requires parent { Has self.old parent }
        requires step { HasStep self.old step }
        ensures keeps { KeepsOps self.old self.new }
        ensures has { Has self.new result }
        ensures typed { self.new.terms ≤ max self.old.terms (ty_end ty) }
    {
        self.places.add_child(parent, step, ty)
    }

    /// It is added unless it is there.
    pub fn child(&mut self, parent: Place, step: Step, ty: Ty) -> Place
        requires parent { Has self.old parent }
        requires step { HasStep self.old step }
        ensures keeps { KeepsOps self.old self.new }
        ensures has { Has self.new result }
        ensures typed { self.new.terms ≤ max self.old.terms (ty_end ty) }
    {
        match self.places.find(parent, step) {
            Some(place) => place,
            None => self.add_child(parent, step, ty),
        }
    }

    pub fn attach(&mut self, place: Place, parent: Place, step: Step)
        requires place { Has self.old place }
        requires parent { Has self.old parent }
        requires step { HasStep self.old step }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        self.places.attach(place, parent, step);
    }

    pub fn set_ty(&mut self, place: Place, ty: Ty)
        requires { Has self.old place }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ max self.old.terms (ty_end ty) }
    {
        self.places.set_ty(place, ty);
    }

    #[inline(always)]
    pub fn mark(&mut self, place: Place, it: Use)
        requires { Has self.old place }
        ensures keeps { KeepsOps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        self.places.mark(place, it);
    }

    /// Where a variable is, if this function declares it.
    #[inline(always)]
    pub fn variable(&self, variable: Variable) -> Option<Place>
        ensures { HasAny self.now result }
    {
        self.variables.get(variable.index())
    }

    pub fn set_variable(&mut self, variable: Variable, place: Place)
        requires { Has self.old place }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        self.variables.set(variable.index(), place);
    }

    pub fn captured(&self) -> &[Captured]
        ensures { bound result.now (λ it. place_end it.place) ≤ self.now.places }
    {
        &self.captured
    }

    /// Whether a place is all of an enclosing function's variable.
    pub fn is_captured(&self, place: Place) -> bool {
        for it in self.captured() {
            if it.place == place {
                return true;
            }
        }
        false
    }

    /// Notes a mention of an enclosing function's variable.
    pub fn capture(&mut self, variable: Variable, local: Local, ty: Ty, offset: u32) -> Place
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
        ensures typed { self.new.terms ≤ max self.old.terms (ty_end ty) }
    {
        if let Some(earlier) = find_captured(self.captured(), variable)
            && earlier.offset <= offset
        {
            return earlier.place;
        }
        let place = match self.take_captured(variable) {
            Some(later) => later.place,
            None => self.add_variable(local, ty),
        };
        self.insert_captured(Captured {
            variable,
            local,
            place,
            offset,
        });
        place
    }

    fn take_captured(&mut self, variable: Variable) -> Option<Captured>
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (λ it. Has self.new it.place) }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let index = self.captured.iter().position(|it| it.variable == variable)?;
        Some(self.captured.remove(index))
    }

    fn insert_captured(&mut self, it: Captured)
        requires { Has self.old it.place }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        let index = self
            .captured
            .partition_point(|other| other.offset <= it.offset);
        self.captured.insert(index, it);
    }

    pub fn slice_part(&self, part: Pattern) -> Option<Place>
        ensures { HasAny self.now result }
    {
        for index in (0..self.slice_parts.len()).rev() {
            let (other, place) = self.slice_parts[index];
            if other == part {
                return Some(place);
            }
        }
        None
    }

    pub fn is_slice_part(&self, place: Place) -> bool {
        self.slice_parts.iter().any(|it| it.1 == place)
    }

    pub fn set_slice_part(&mut self, part: Pattern, place: Place)
        requires { Has self.old place }
        ensures keeps { Keeps self.old self.new }
        ensures typed { self.new.terms ≤ self.old.terms }
    {
        push_pair(&mut self.slice_parts, part, place);
    }
}

fn find_captured(all: &[Captured], variable: Variable) -> Option<Captured>
    ensures { IfSome result (λ it. place_end it.place ≤ bound all.now (λ x. place_end x.place)) }
{
    for &it in all {
        if it.variable == variable {
            return Some(it);
        }
    }
    None
}

fn push_pair<K: Copy>(all: &mut Vec<(K, Place)>, key: K, place: Place)
    ensures {
        bound all.new (λ x. place_end x.1)
        ≤ max (bound all.old (λ x. place_end x.1)) (place_end place)
    }
{
    all.push((key, place));
}
