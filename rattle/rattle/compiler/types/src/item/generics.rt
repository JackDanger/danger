// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading and setting an item's lifetimes, parameters and levels.

use crate::item::{Generics, Outlives, Parameter};
use crate::{IntTy, Level, LevelParameter, LevelParameters, List, Scalar, Ty};
use base::{ItemId, Name};

impl Generics {
    pub fn new(
        lifetimes: Vec<Name>,
        parameters: Vec<Parameter>,
        outlives: Vec<Outlives>,
        defaults: Vec<(u32, Ty)>,
        inherited: u32,
    ) -> Self
        ensures {
            (result.parameters ≡ parameters)
            × (result.outlives ≡ outlives)
            × (result.defaults ≡ defaults)
        }
    {
        Generics {
            lifetimes: List::from_vec(lifetimes),
            parameters: List::from_vec(parameters),
            outlives: List::from_vec(outlives),
            defaults: List::from_vec(defaults),
            inherited,
            imported: List::new(),
            unwritten: List::new(),
            levels: LevelParameters::none(),
            const_types: List::new(),
            maybe_sized: List::new(),
        }
    }

    /// The name that it or its block gives the logic's level.
    pub fn level(&self) -> Option<&Name> {
        self.levels.logic()
    }

    /// What the logic's level is at least: each further level, and each `E` of a `where l >= E`.
    pub fn least_level(&self) -> Level {
        self.levels.least()
    }

    /// The further levels. A member starts with its block's.
    pub fn levels(&self) -> &[LevelParameter] {
        self.levels.further()
    }

    /// How many of those are its block's.
    pub fn inherited_levels(&self) -> u32 {
        self.levels.inherited()
    }

    /// Where the logic's level is among the levels that a path to the item writes.
    pub fn logic_position(&self) -> Option<u32> {
        self.levels.logic_position()
    }

    /// How many levels a path to the item writes.
    pub fn written_level_count(&self) -> usize {
        let own = self.levels().len();
        own.saturating_sub(self.inherited_levels() as usize)
            .saturating_add(usize::from(self.logic_position().is_some()))
    }

    /// The same levels, for an item that is made from this one's body. A member inherits them all.
    pub fn levels_for_part(&self, is_member: bool) -> LevelParameters {
        self.levels.for_part(is_member)
    }

    pub fn set_levels(&mut self, levels: LevelParameters)
        ensures {
            (self.new.parameters ≡ self.old.parameters)
            × (self.new.outlives ≡ self.old.outlives)
            × (self.new.defaults ≡ self.old.defaults)
        }
    {
        self.levels = levels;
    }

    /// The type of the const parameter with this index. Its argument is a number, which is the value's bits.
    pub fn const_type(&self, index: usize) -> Scalar {
        for &(other, ty) in self.const_types.as_slice() {
            if other as usize == index {
                return ty;
            }
        }
        Scalar::Int(IntTy::Usize)
    }

    /// What that const parameter is below, if it is a `bool` or an unsigned number that any word can hold.
    pub fn const_limit(&self, index: usize) -> Option<u64> {
        match self.const_type(index) {
            Scalar::Bool => Some(2),
            Scalar::Int(IntTy::U8) => Some(0x100),
            Scalar::Int(IntTy::U16) => Some(0x1_0000),
            Scalar::Int(IntTy::U32) => Some(0x1_0000_0000),
            _ => None,
        }
    }

    /// Whether their own const parameters have the same types, position by position.
    pub fn has_const_types_of(&self, other: &Generics) -> bool {
        let count = self.parameters().len().max(other.parameters().len());
        for position in 0..count {
            if self.own_const_type(position) != other.own_const_type(position) {
                return false;
            }
        }
        true
    }

    fn own_const_type(&self, position: usize) -> Scalar {
        self.const_type(position.saturating_add(self.inherited as usize))
    }

    pub fn const_types(&self) -> &[(u32, Scalar)] {
        self.const_types.as_slice()
    }

    /// By the index of the parameter. Any that is left out is a `usize`.
    pub fn set_const_types(&mut self, types: Vec<(u32, Scalar)>)
        ensures {
            (self.new.parameters ≡ self.old.parameters)
            × (self.new.outlives ≡ self.old.outlives)
            × (self.new.defaults ≡ self.old.defaults)
        }
    {
        self.const_types = List::from_vec(types);
    }

    /// The parameters that are written `?Sized`. Their arguments have a size all the same.
    pub fn maybe_sized(&self) -> &[u32] {
        self.maybe_sized.as_slice()
    }

    pub fn set_maybe_sized(&mut self, indices: Vec<u32>)
        ensures {
            (self.new.parameters ≡ self.old.parameters)
            × (self.new.outlives ≡ self.old.outlives)
            × (self.new.defaults ≡ self.old.defaults)
        }
    {
        self.maybe_sized = List::from_vec(indices);
    }

    /// An elided one is named `_`.
    pub fn lifetimes(&self) -> &[Name]
        ensures { result.now ≡ self.now.lifetimes }
        ensures few { length result.now < 4294967296 }
    {
        self.lifetimes.as_counted_slice()
    }

    #[total]
    pub fn parameters(&self) -> &[Parameter]
        ensures { result.now ≡ self.now.parameters }
        ensures few { length result.now < 4294967296 }
    {
        self.parameters.as_counted_slice()
    }

    #[inline]
    pub fn lifetime_count(&self) -> u32
        ensures { result ≡ length self.now.lifetimes }
    {
        self.lifetimes.len()
    }

    #[inline]
    pub fn parameter_count(&self) -> u32
        ensures { result ≡ length self.now.parameters }
    {
        self.parameters.len()
    }

    #[total]
    pub fn outlives(&self) -> &[Outlives]
        ensures { result.now ≡ self.now.outlives }
    {
        self.outlives.as_slice()
    }

    /// By the index of the parameter.
    #[total]
    pub fn defaults(&self) -> &[(u32, Ty)]
        ensures { result.now ≡ self.now.defaults }
    {
        self.defaults.as_slice()
    }

    /// How many of the parameters are those of its impl or trait.
    pub fn inherited(&self) -> u32
        ensures { result ≡ self.now.inherited }
    {
        self.inherited
    }

    /// How many of the parameters are types and constants.
    pub fn written_count(&self) -> usize {
        self.parameters()
            .iter()
            .filter(|it| !matches!(it, Parameter::Witness(_)))
            .count()
    }

    /// The named impls that the item's module imports. Only its own crate may look them up.
    pub fn imported(&self) -> &[ItemId] {
        self.imported.as_slice()
    }

    /// Whether an item with these can define a linked one. It names no lifetime or level, may assume less of what
    /// outlives what, and is in another module, which may rename a trait. All else is the same.
    pub fn can_define(&self, declared: &Generics) -> bool {
        for bound in self.outlives() {
            if !declared.outlives().contains(bound) {
                return false;
            }
        }
        for (index, own) in self.parameters().iter().enumerate() {
            match declared.parameters().get(index) {
                Some(it) if own == it || own.is_impl_trait() && it.is_impl_trait() => {}
                _ => return false,
            }
        }

        let mut rest = self.clone();
        rest.parameters = declared.parameters.clone();
        rest.lifetimes = declared.lifetimes.clone();
        rest.levels = declared.levels.clone();
        rest.outlives = declared.outlives.clone();
        rest.imported = declared.imported.clone();
        rest == *declared
            && self.parameters().len() == declared.parameters().len()
            && self.lifetime_count() == declared.lifetime_count()
            && self.levels == LevelParameters::none()
    }

    pub(crate) fn copy(&self) -> Self
        ensures { result ≡ self.now }
    {
        self.clone()
    }

    pub fn set_imported(&mut self, imported: Vec<ItemId>)
        ensures {
            (self.new.parameters ≡ self.old.parameters)
            × (self.new.outlives ≡ self.old.outlives)
            × (self.new.defaults ≡ self.old.defaults)
        }
    {
        self.imported = List::from_vec(imported);
    }

    /// Whether an impl's method takes this witness only because its trait's method does. Its body
    /// can't use it.
    pub fn is_unwritten(&self, parameter: usize) -> bool {
        for &index in self.unwritten.as_slice() {
            if index as usize == parameter {
                return true;
            }
        }
        false
    }

    pub fn set_unwritten(&mut self, parameters: Vec<u32>)
        ensures {
            (self.new.parameters ≡ self.old.parameters)
            × (self.new.outlives ≡ self.old.outlives)
            × (self.new.defaults ≡ self.old.defaults)
        }
    {
        self.unwritten = List::from_vec(parameters);
    }
}
