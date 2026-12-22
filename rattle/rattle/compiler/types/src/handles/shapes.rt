// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Handles on types that are known to have a child.

ghost { from Rattle.types.specs.Arity use HasChild, IsBound };
ghost { from Rattle.types.specs.Internal.Handles use IsBoundOf, IsChild, node_in, world_in };
ghost { from Rattle.types.specs.Checks.Kinds use IsBoundWithout };
ghost { from RattleLemmas.Options use IfSome };

use super::{Children, HeadRef, TraitRef, TypeRef};
use crate::{Access, Head};

/// A bound that a witness has. One of a `dyn`'s has no subject, so it is never this.
#[derive(Clone, Copy)]
pub struct BoundRef<'a> {
    pub ty: TypeRef<'a>,
    pub of: TraitRef<'a>,
    pub binds: u32,
    /// Its first child.
    pub subject: TypeRef<'a>,
    pub ghost is_read: { IsBoundOf ty of.item binds subject },
}

/// The type of a function, or of a pointer to one.
#[derive(Clone, Copy)]
pub struct SignatureRef<'a> {
    pub ty: TypeRef<'a>,
    /// Its first child.
    pub output: TypeRef<'a>,
    pub ghost is_first: { IsChild ty 0 output },
}

impl<'a> SignatureRef<'a> {
    pub fn parameters(self) -> Children<'a>
        ensures item { result.item ≡ self.ty.item }
        ensures rest { result.rest.now ≡ drop 1 (node_in self.ty).children }
    {
        let mut children = self.ty.children();
        children.next();
        children
    }
}

/// Each of the first four has its first child.
#[derive(Clone, Copy)]
pub enum ShapeRef<'a> {
    /// With how many lifetimes it binds.
    Function(u32, SignatureRef<'a>),
    Part(u32, TypeRef<'a>),
    Apply(u32, TypeRef<'a>),
    BuiltIn(TraitRef<'a>, TypeRef<'a>),
    Other(HeadRef<'a>),
}

/// What a type holds, or what a binding gives.
#[derive(Clone, Copy)]
pub enum ContentRef<'a> {
    Reference(Access, TypeRef<'a>),
    /// Its element and its length.
    Array(TypeRef<'a>, TypeRef<'a>),
    /// Its first field.
    Tuple(TypeRef<'a>),
    Binding(u32, TypeRef<'a>),
}

impl<'a> TypeRef<'a> {
    ghost { from Rattle.types.specs.Internal.Readings use HasNoContent, IsContentOf, IsShapeOf };

    pub fn shape(self) -> ShapeRef<'a>
        ensures { IsShapeOf self result }
    {
        match self.head() {
            Head::Function { binds, .. } => ShapeRef::Function(binds, self.as_signature()),
            Head::Part(index) => ShapeRef::Part(index, self.first_child()),
            Head::Apply(index) => ShapeRef::Apply(index, self.first_child()),
            Head::BuiltIn(id) => ShapeRef::BuiltIn(
                self.item.items.trait_of(id),
                self.first_child(),
            ),
            _ => ShapeRef::Other(self.head_ref()),
        }
    }

    pub fn content(self) -> Option<ContentRef<'a>>
        ensures some { IfSome result (IsContentOf self) }
        ensures none { result ≡ None → HasNoContent (node_in self).head }
    {
        Some(match self.head() {
            Head::Reference(access) => ContentRef::Reference(access, self.first_child()),
            Head::Array => {
                let length = self.item.item.table().children_at(self.ty)[1];
                ContentRef::Array(self.first_child(), self.item.ty(length))
            }
            Head::Tuple => ContentRef::Tuple(self.first_child()),
            Head::Binding(index) => ContentRef::Binding(index, self.first_child()),
            _ => return None,
        })
    }

    pub(super) fn as_bound(self) -> BoundRef<'a>
        requires subject { IsBound self.item.item.now.table self.ty }
        requires kinded {
            IsBoundWithout
              (world_in self.item)
              self.item.item.now.table self.item.item.now.generics 0 self.ty
        }
        ensures { result.ty ≡ self }
    {
        let Head::Bound {
            trait_id,
            binds,
            ..
        } = self.head()
        else {
            unreachable!()
        };
        BoundRef {
            ty: self,
            of: self.item.items.trait_of(trait_id),
            binds,
            subject: self.first_child(),
        }
    }

    pub(super) fn as_signature(self) -> SignatureRef<'a>
        requires { HasChild self.item.item.now.table self.ty }
        ensures { result.ty ≡ self }
    {
        SignatureRef {
            ty: self,
            output: self.first_child(),
        }
    }

    fn first_child(self) -> TypeRef<'a>
        requires { HasChild self.item.item.now.table self.ty }
        ensures { IsChild self 0 result }
    {
        self.item.ty(self.item.item.table().children_at(self.ty)[0])
    }
}
