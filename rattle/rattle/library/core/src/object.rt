// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Trait objects. Each is a pointer and a table, and `D` is a `dyn Trait`, which only names the bounds.
//!
//! A pointer implements `Iterator` if its `dyn` implements `DynIterator`, which is that trait's *twin*.
//! A twin is declared beside its trait, and has its methods that aren't generic, but they take a pointer. The
//! compiler derives it for the trait's `dyn` with `Drop`, and with `Send`, `Sync` or `Unpin` too. Its proof needs
//! `Self: 'a` on a method that returns a borrow.

mod calls;
mod guard;
mod hidden;
pub mod tail;

pub use crate::iter::iterator::DynIterator;
pub use crate::iter::traits::{DynDoubleEndedIterator, DynExactSizeIterator};
pub use hidden::{align_of_hidden, drop_hidden, size_of_hidden};

mod shim;

use crate::intrinsics;
use crate::marker::Owns;
use crate::ptr::NonNull;

/// The table by which `T` meets `D`'s bounds. Only a coercion makes one.
#[lang = "table"]
pub struct Table<T, D>;

unsafe impl<T, D> Owns for Table<T, D> {
    ghost Value = { specs.object.TableValue T D };
    ghost decode = { specs.object.decode_table T-decode D-decode };
    ghost definition = { specs.object.table_definition T-name D-name };
}

impl<T, D> Copy for Table<T, D> {}

/// A `dyn` that lists `Drop<m>`.
#[lang = "dyn_drop"]
pub unsafe trait DynDrop<level m> {}

/// How `Source` coerces to its form for a `dyn`.
#[lang = "from_sized"]
pub trait FromSized<Source> {
    type Value;
    type Bounds;

    ghost coerces: { Source → specs.object.TableValue Self-Value Self-Bounds → Self → Type 0 };

    fn from_sized(source: Source, table: Table<Self::Value, Self::Bounds>) -> Self
        ensures { coerces source table result };
}

/// `&'a dyn Trait`
#[lang = "ref_dyn"]
pub struct RefDyn<'a, D> {
    data: NonNull<u8>,
    table: NonNull<()>,
}

unsafe impl<'a, D> Owns for RefDyn<'a, D> {
    ghost Value = { specs.RefValue D };
    ghost decode = { specs.object.decode_ref D-decode };
    ghost definition = { specs.object.ref_definition Self-mir D-name lifetime-a };
}

impl<'a, #[may_dangle] D> RefDyn<'a, D> {
    /// For a type that owns an object, and lends it.
    #[inline]
    pub unsafe fn from_parts(data: NonNull<u8>, table: NonNull<()>) -> RefDyn<'a, D>
        spec rows { specs.object.Pairs result-source.name }
    {
        RefDyn { data, table }
    }
}

impl<D> Copy for RefDyn<'_, D> {}

unsafe impl<D: Sync> Send for RefDyn<'_, D> {}

unsafe impl<D: Sync> Sync for RefDyn<'_, D> {}

impl<'a, T, D> FromSized<&'a T> for RefDyn<'a, D> {
    type Value = T;
    type Bounds = D;

    ghost coerces = { specs.object.RefHides };

    #[inline]
    const fn from_sized(source: &'a T, table: Table<T, D>) -> RefDyn<'a, D> {
        unsafe {
            RefDyn {
                data: intrinsics::retype(source),
                table: intrinsics::retype(table),
            }
        }
    }
}

/// `&'a mut dyn Trait`
#[lang = "mut_dyn"]
pub struct MutDyn<'a, D> {
    data: NonNull<u8>,
    table: NonNull<()>,
}

unsafe impl<'a, D> Owns for MutDyn<'a, D> {
    ghost Value = { specs.MutValue D };
    ghost decode = { specs.object.decode_mut D-decode };
    ghost definition = { specs.object.mut_definition Self-mir D-name lifetime-a };
}

impl<'a, #[may_dangle] D> MutDyn<'a, D> {
    /// For a type that owns an object, and lends it.
    #[inline]
    pub unsafe fn from_parts(data: NonNull<u8>, table: NonNull<()>) -> MutDyn<'a, D>
        spec rows { specs.object.Pairs result-source.name }
    {
        MutDyn { data, table }
    }
}

unsafe impl<D: Send> Send for MutDyn<'_, D> {}

unsafe impl<D: Sync> Sync for MutDyn<'_, D> {}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] D> Drop<m> for MutDyn<'a, D> {
    ghost dropped = { λ it. Lift {0, m} (it.new ≡ it.old) };

    #[inline]
    fn drop(&mut self);
}

impl<'a, T, D> FromSized<&'a mut T> for MutDyn<'a, D> {
    type Value = T;
    type Bounds = D;

    ghost coerces = { specs.object.MutHides };

    #[inline]
    const fn from_sized(source: &'a mut T, table: Table<T, D>) -> MutDyn<'a, D> {
        unsafe {
            MutDyn {
                data: intrinsics::retype(source),
                table: intrinsics::retype(table),
            }
        }
    }
}

/// `&'a pin mut dyn Trait`
#[lang = "pin_dyn"]
pub struct PinDyn<'a, D> {
    data: NonNull<u8>,
    table: NonNull<()>,
}

unsafe impl<'a, D> Owns for PinDyn<'a, D> {
    ghost Value = { specs.MutValue D };
    ghost decode = { specs.object.decode_mut D-decode };
    ghost definition = { specs.object.pin_definition Self-mir D-name lifetime-a };
}

impl<'a, #[may_dangle] D> PinDyn<'a, D> {
    /// For a type that owns an object, and lends it.
    #[inline]
    pub unsafe fn from_parts(data: NonNull<u8>, table: NonNull<()>) -> PinDyn<'a, D>
        spec rows { specs.object.Pairs result-source.name }
    {
        PinDyn { data, table }
    }
}

unsafe impl<D: Send> Send for PinDyn<'_, D> {}

unsafe impl<D: Sync> Sync for PinDyn<'_, D> {}

unsafe impl<#[may_dangle] 'a, level m, #[may_dangle] D> Drop<m> for PinDyn<'a, D> {
    ghost dropped = { λ it. Lift {0, m} (it.new ≡ it.old) };

    #[inline]
    fn drop(&mut self);
}

impl<'a, T, D> FromSized<&'a pin mut T> for PinDyn<'a, D> {
    type Value = T;
    type Bounds = D;

    ghost coerces = { specs.object.MutHides };

    #[inline]
    fn from_sized(source: &'a pin mut T, table: Table<T, D>) -> PinDyn<'a, D> {
        unsafe {
            PinDyn {
                data: intrinsics::retype(source),
                table: intrinsics::retype(table),
            }
        }
    }
}

// Only the compiler calls these, before a `dyn`'s method that names `Self`. Lowering replaces each call
// by a scope in which `T` is the hidden type, so their bodies never run.

#[lang = "open_ref"]
unsafe fn open_ref<'a, T, D>(_object: RefDyn<'a, D>) -> &'a T
    panics_only_if { ⊤ }
{
    crate::process::abort()
}

#[lang = "open_mut"]
unsafe fn open_mut<'a, T, D>(_object: MutDyn<'a, D>) -> &'a mut T
    panics_only_if { ⊤ }
{
    crate::process::abort()
}

/// A program that reaches this gets no verdict.
pub mod unproved {
    #[inline]
    pub fn address_of_hidden<D>(object: super::RefDyn<'_, D>) -> *mut u8 {
        object.data.as_ptr()
    }
}
