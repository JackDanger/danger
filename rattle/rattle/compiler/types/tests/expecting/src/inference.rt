// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::tables::{expect_all, expect_type};
use limits::EffortConfig;
use types::{Access, Goal, Head, Inference, Item, Lifetime, Table, Ty, UnknownKind};

pub trait ExpectInInference {
    fn make(&mut self, head: Head, lifetimes: &[Lifetime], children: &[Ty]) -> Ty;

    fn reference(&mut self, access: Access, pointee: Ty) -> Ty;

    fn instantiate(&mut self, from: &Table, ty: Ty, arguments: &[Ty], goals: &mut Vec<Goal>) -> Ty;

    fn require_bounds(&mut self, item: &Item, arguments: &[Ty], goals: &mut Vec<Goal>);

    fn head(&self, ty: Ty) -> Head;

    fn child(&self, ty: Ty, index: usize) -> Ty;

    fn lifetimes(&self, ty: Ty) -> &[Lifetime];

    fn unknown_kind(&self, ty: Ty) -> Option<UnknownKind>;

    fn is_too_large(&self, ty: Ty, limits: &EffortConfig) -> bool;

    fn has_unknown(&self, ty: Ty) -> bool;

    fn unify(&mut self, left: Ty, right: Ty) -> bool;

    fn may_unify(&self, left: Ty, right: Ty) -> bool;
}

impl ExpectInInference for Inference {
    fn make(&mut self, head: Head, lifetimes: &[Lifetime], children: &[Ty]) -> Ty
        panics_only_if { ⊤ }
    {
        expect_all(self.inner.table(), children);
        self.inner.make(head, lifetimes, children)
    }

    fn reference(&mut self, access: Access, pointee: Ty) -> Ty
        panics_only_if { ⊤ }
    {
        expect_type(self.inner.table(), pointee);
        self.inner.reference(access, pointee)
    }

    fn instantiate(&mut self, from: &Table, ty: Ty, arguments: &[Ty], goals: &mut Vec<Goal>) -> Ty
        panics_only_if { ⊤ }
    {
        expect_type(from, ty);
        expect_all(self.inner.table(), arguments);
        self.inner.instantiate_within(from, ty, arguments, goals)
    }

    fn require_bounds(&mut self, item: &Item, arguments: &[Ty], goals: &mut Vec<Goal>)
        panics_only_if { ⊤ }
    {
        item.own_table();
        expect_all(self.inner.table(), arguments);
        assert!(item.generics().parameters().len() <= arguments.len());
        assert!(item.has_its_parameters());
        self.inner.require_bounds(item, arguments, goals)
    }

    fn head(&self, ty: Ty) -> Head
        panics_only_if { ⊤ }
    {
        expect_type(self.inner.table(), ty);
        self.inner.head(ty)
    }

    fn child(&self, ty: Ty, index: usize) -> Ty
        panics_only_if { ⊤ }
    {
        expect_type(self.inner.table(), ty);
        self.inner.child(ty, index)
    }

    fn lifetimes(&self, ty: Ty) -> &[Lifetime]
        panics_only_if { ⊤ }
    {
        expect_type(self.inner.table(), ty);
        self.inner.lifetimes(ty)
    }

    fn unknown_kind(&self, ty: Ty) -> Option<UnknownKind>
        panics_only_if { ⊤ }
    {
        expect_type(self.inner.table(), ty);
        self.inner.unknown_kind(ty)
    }

    fn is_too_large(&self, ty: Ty, limits: &EffortConfig) -> bool
        panics_only_if { ⊤ }
    {
        expect_type(self.inner.table(), ty);
        self.inner.is_too_large(ty, limits)
    }

    fn has_unknown(&self, ty: Ty) -> bool
        panics_only_if { ⊤ }
    {
        expect_type(self.inner.table(), ty);
        self.inner.has_unknown(ty)
    }

    fn unify(&mut self, left: Ty, right: Ty) -> bool
        panics_only_if { ⊤ }
    {
        expect_type(self.inner.table(), left);
        expect_type(self.inner.table(), right);
        self.inner.unify(left, right)
    }

    fn may_unify(&self, left: Ty, right: Ty) -> bool
        panics_only_if { ⊤ }
    {
        expect_type(self.inner.table(), left);
        expect_type(self.inner.table(), right);
        self.inner.may_unify(left, right)
    }
}
