// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types in a function's table.

ghost { from Rattle.body.specs.Ranges use HasType };
ghost { from Rattle.lower.specs.Internal.Ready use KnowsEntry };
ghost { from Rattle.proof_terms.specs.Internal.Keys use equal_keys, same_keys };
ghost { from Rattle.proof_terms.specs.Internal.Subject use body_of };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use ◌==◌ };

use super::Function;
use levels::Tree;
use types::{Head, HeadRef, Level, Lifetime};

#[derive(Clone, Copy)]
pub(crate) struct Ty<'a> {
    of: Function<'a>,
    ty: types::Ty,
    /// The levels of this occurrence.
    tree: Tree,
    ghost is_in_table: { HasType (body_of of) ty },
}

impl<'a> Ty<'a> {
    pub(super) fn new(of: Function<'a>, ty: types::Ty) -> Self
        requires { HasType (body_of of) ty }
    {
        Ty {
            of,
            ty,
            tree: Tree::BARE,
        }
    }

    pub(super) fn at(self, tree: Tree) -> Self {
        Ty {
            of: self.of,
            ty: self.ty,
            tree,
        }
    }

    pub(super) fn has_inferred_levels(self) -> bool {
        self.tree != Tree::BARE
    }

    pub(super) fn each(of: Function<'a>, types: &[types::Ty]) -> Vec<Self>
        requires { All (HasType (body_of of)) types.now }
    {
        let mut all = Vec::new();
        for ty in types {
            all.push(Ty::new(of, *ty));
        }
        all
    }

    // What the MIR has for it

    fn erasure(self) -> &'a lower::Erasure
        ensures { KnowsEntry result.now self.ty }
    {
        self.of.erasure()
    }

    pub(crate) fn can_be_named(self) -> bool {
        self.erasure().can_name(self.ty)
    }

    pub(crate) fn named_type(self) -> Option<mir::Ty> {
        self.erasure().named_type(self.ty)
    }

    pub(crate) fn term(self) -> Option<u32> {
        self.erasure().find_term(self.ty)
    }

    pub(crate) fn family_of(self, term: u32) -> Option<u32> {
        self.erasure().family_of(term)
    }

    pub(crate) fn is_marker(self) -> bool {
        self.erasure().is_marker(self.ty)
    }
}

impl PartialEq for Ty<'_> {
    ghost eq = { λ a b. a.ty.index == b.ty.index };

    ghost laws = { same_keys λ (it : Self). it.ty.index };

    #[total]
    fn eq(&self, other: &Self) -> bool {
        self.ty == other.ty
    }
}

impl Eq for Ty<'_> {
    ghost laws = { equal_keys λ (it : Self). it.ty.index };
}

#[derive(Clone, Copy)]
pub(crate) struct Table<'a> {
    of: Function<'a>,
}

impl<'a> Table<'a> {
    pub(super) fn of(of: Function<'a>) -> Self {
        Table { of }
    }

    pub(crate) fn all(self) -> Vec<Ty<'a>> {
        let mut all = Vec::new();
        for index in 0..self.of.ranged().table().len() {
            all.push(Ty::new(self.of, types::Ty::from_index(index)));
        }
        all
    }

    pub(crate) fn head(self, ty: Ty<'a>) -> Head {
        ty.of.ranged().table().head_at(ty.ty)
    }

    /// The same, with the item that it names.
    pub(crate) fn named(self, ty: Ty<'a>) -> HeadRef<'a> {
        ty.of.items().head(ty.of.ranged().table().head_at(ty.ty))
    }

    pub(crate) fn children(self, ty: Ty<'a>) -> Vec<Ty<'a>> {
        let mut children = Ty::each(ty.of, ty.of.ranged().table().children_at(ty.ty));
        for (index, child) in children.iter_mut().enumerate() {
            *child = child.at(ty.of.levels().child(ty.tree, index));
        }
        children
    }

    /// Those that were inferred, or else those that are written.
    pub(crate) fn levels(self, ty: Ty<'a>) -> Vec<Option<Level>> {
        match ty.of.levels().levels(ty.tree) {
            [] => ty.of.ranged().table().levels(ty.ty).to_vec(),
            inferred => inferred.iter().map(|it| Some(*it)).collect(),
        }
    }

    pub(crate) fn lifetimes(self, ty: Ty<'a>) -> &'a [Lifetime] {
        ty.of.ranged().table().lifetimes_at(ty.ty)
    }
}
