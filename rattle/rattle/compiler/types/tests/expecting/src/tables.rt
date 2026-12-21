// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Quantifiers use All };

use types::{Head, Interner, Lifetime, Table, Ty};

pub(crate) fn expect_type(table: &Table, ty: Ty)
    ensures { Has table.now ty }
{
    assert!(table.has(ty), "a type isn't in its table");
}

pub(crate) fn expect_all(table: &Table, types: &[Ty])
    ensures { All (Has table.now) types.now }
{
    for ty in types {
        expect_type(table, *ty);
    }
}

pub trait ExpectInTable {
    fn head(&self, ty: Ty) -> Head;

    fn children(&self, ty: Ty) -> &[Ty];

    fn lifetimes(&self, ty: Ty) -> &[Lifetime];
}

impl ExpectInTable for Table {
    fn head(&self, ty: Ty) -> Head
        panics_only_if { ⊤ }
    {
        expect_type(self, ty);
        self.head_at(ty)
    }

    fn children(&self, ty: Ty) -> &[Ty]
        panics_only_if { ⊤ }
    {
        expect_type(self, ty);
        self.children_at(ty)
    }

    fn lifetimes(&self, ty: Ty) -> &[Lifetime]
        panics_only_if { ⊤ }
    {
        expect_type(self, ty);
        self.lifetimes_at(ty)
    }
}

pub trait ExpectInInterner {
    fn intern(&mut self, head: Head, lifetimes: &[Lifetime], children: &[Ty]) -> Ty;
}

impl ExpectInInterner for Interner {
    fn intern(&mut self, head: Head, lifetimes: &[Lifetime], children: &[Ty]) -> Ty
        panics_only_if { ⊤ }
    {
        self.try_add(head, lifetimes, children)
            .expect("a type isn't in its table")
    }
}
