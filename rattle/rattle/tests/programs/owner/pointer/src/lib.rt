// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pointer that can own a `dyn`, written outside the library.

#![total]

use std::alloc::deallocate_bytes;
use std::marker::{Owns, PhantomData};
use std::object::{self, DynDrop, FromSized, RefDyn, Table};
use std::ops::DerefUnsized;
use std::ptr::NonNull;

#[derive(Drop)]
#[dyn_form(OwnerDyn)]
pub struct Owner<T>(Box<T>);

impl<T> Owner<T> {
    pub fn new(value: T) -> Owner<T> {
        Owner(Box::new(value))
    }
}

/// `Owner<dyn Trait>`
pub struct OwnerDyn<D> {
    data: NonNull<u8>,
    table: NonNull<()>,
    bounds: PhantomData<D>,
}

unsafe impl<D> Owns for OwnerDyn<D> {
    ghost Value = { D };
    ghost decode = { D-decode };
    ghost definition = { specs.definition Self-mir D-name };
}

impl<T, D> FromSized<Owner<T>> for OwnerDyn<D> {
    type Value = T;
    type Bounds = D;

    ghost coerces = { λ _ _ _. ⊤ };

    fn from_sized(source: Owner<T>, table: Table<T, D>) -> OwnerDyn<D> {
        hide(source.0, table)
    }
}

impl<'a, D> DerefUnsized<'a> for OwnerDyn<D> {
    type Ref = RefDyn<'a, D>;

    fn deref(&'a self) -> RefDyn<'a, D> {
        lend(self)
    }
}

// ---- These are proved by hand.

fn hide<T, D>(boxed: Box<T>, table: Table<T, D>) -> OwnerDyn<D> {
    let data = unsafe { NonNull::new_unchecked(Box::into_raw_linear(boxed) as *mut u8) };
    OwnerDyn { data, table: table.into_raw(), bounds: PhantomData }
}

fn lend<D>(owner: &OwnerDyn<D>) -> RefDyn<'_, D> {
    unsafe { RefDyn::from_parts(owner.data, owner.table) }
}

impl<D: DynDrop> Drop for OwnerDyn<D> {
    fn drop(&mut self)
        total_if { (D-is_total ≡ true) × D-Drop.drop-total_if this-call self }
        panics_only_if { D-Drop.drop-allows this-call self panic }
    {
        let OwnerDyn { data, table, .. } = *self;
        unsafe {
            object::drop_hidden::<D>(data, table);
            deallocate_bytes(data.as_ptr(), object::size_of_hidden(table), object::align_of_hidden(table));
        }
    }
}
