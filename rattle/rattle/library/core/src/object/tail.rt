// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cells whose value is a `dyn`, such as `Mutex<dyn Trait>`.
//!
//! A pointer to one has the cell's address and its *value's* table. The value is the cell's tail, so its size and
//! alignment decide the cell's. `C` is the cell at the `dyn`. It is only a name, whose size is that of the other fields.

mod cells;

use crate::cell::UnsafeCell;
use crate::intrinsics;
use crate::marker::{Owns, PhantomData};
use crate::ptr::NonNull;
use super::{DynDrop, Table};

/// How a pointer to a `U` coerces to one to this cell.
pub trait FromSizedCell<U> {
    type Value;
    type Bounds;
    /// If it wraps another cell, this is as large as the fields before that one. Otherwise it is `()`.
    type Outer;

    fn tail() -> Tail<U, Self::Value, Self::Bounds, Self, Self::Outer>;
}

/// What a pointer to this cell dereferences to.
pub trait LendCell<'a, D> {
    type Ref: Copy;

    fn lend(cell: RefTail<'a, D, Self>) -> Self::Ref;
}

/// A proof that `U` is the cell `C` with a `T` in place of its `D`, and has nothing else to drop.
/// If `T` has `D`'s markers, then `U` has those that `C` and `O` share.
pub struct Tail<U, T, D, C, O>(PhantomData<UnsafeCell<(U, T, D, C, O)>>);

unsafe impl<U, T, D, C, O> Owns for Tail<U, T, D, C, O> {
    ghost Value = { specs.object.TailValue U T };
    ghost decode = { specs.object.decode_tail U-decode T-decode };
    ghost definition = { specs.tail.definition U-name T-name D-name C-name O-name };
}

impl<#[may_dangle] U, #[may_dangle] T, #[may_dangle] D, #[may_dangle] C, #[may_dangle] O> Tail<
    U,
    T,
    D,
    C,
    O,
> {
    /// Its caller supplies the proof.
    #[inline]
    pub unsafe fn new() -> Tail<U, T, D, C, O>
        spec rows { specs.tail.Only (specs.tail.makes result-source.name) }
    {
        Tail(PhantomData)
    }
}

// ---- References

/// `&'a C`. Each cell wraps this in a type that has its methods.
pub struct RefTail<'a, D, C> {
    pub(crate) data: NonNull<(&'a (), D, UnsafeCell<C>)>,
    pub(crate) table: NonNull<()>,
}

unsafe impl<'a, D, C> Owns for RefTail<'a, D, C> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.tail.ref_definition Self-mir D-name C-name lifetime-a };
}

impl<D, C> Copy for RefTail<'_, D, C> {}

impl<'a, #[may_dangle] D, #[may_dangle] C> RefTail<'a, D, C> {
    /// For a type that owns a cell, and lends it.
    #[inline]
    pub unsafe fn from_parts(data: NonNull<u8>, table: NonNull<()>) -> RefTail<'a, D, C>
        spec rows { specs.object.Pairs result-source.name }
    {
        RefTail {
            data: unsafe { intrinsics::retype(data) },
            table,
        }
    }

    #[inline]
    pub unsafe fn data(self) -> NonNull<u8>
        spec rows { specs.tail.Only (specs.tail.reads_word 0 self-source.name) }
    {
        unsafe { intrinsics::retype(self.data) }
    }

    #[inline]
    pub unsafe fn table(self) -> NonNull<()>
        spec rows { specs.tail.Only (specs.tail.reads_word 1 self-source.name) }
    {
        self.table
    }
}

/// A table has its type's alignment only if the `dyn` lists `Drop`.
impl<'a, D: DynDrop, #[may_dangle] C> RefTail<'a, D, C> {
    #[inline]
    pub fn new<U, T, #[may_dangle] O>(
        cell: &'a U,
        table: Table<T, D>,
        tail: Tail<U, T, D, C, O>,
    ) -> RefTail<'a, D, C> {
        intrinsics::forget(tail);
        unsafe {
            RefTail {
                data: intrinsics::retype(cell),
                table: intrinsics::retype(table),
            }
        }
    }
}

// ---- Layouts

#[inline]
unsafe fn round_up(number: usize, align: usize) -> usize
    spec rows { specs.tail.Only specs.tail.rounds }
{
    let mask = align - 1;
    (number + mask) & !mask
}

/// The first address that is aligned for the table's type, at least this many bytes after `start`, which is too.
#[inline]
pub unsafe fn field_from(table: NonNull<()>, start: NonNull<u8>, before: usize) -> NonNull<u8>
    spec rows { specs.tail.Only specs.tail.finds_field }
{
    let offset = unsafe { round_up(before, intrinsics::align_from(table)) };
    let start: *const u8 = unsafe { intrinsics::retype(start) };
    unsafe { intrinsics::retype(intrinsics::with_addr(start, intrinsics::addr(start) + offset)) }
}

#[inline]
pub unsafe fn value_from<#[may_dangle] C, #[may_dangle] O>(
    table: NonNull<()>,
    cell: NonNull<u8>,
) -> NonNull<u8>
    spec rows { specs.tail.Only (specs.tail.finds_value C-name O-name) }
{
    let outer = intrinsics::size_of::<O>();
    let inner = intrinsics::size_of::<C>() - outer;
    unsafe { field_from(table, field_from(table, cell, outer), inner) }
}

/// The cell's.
#[inline]
pub unsafe fn align_from<#[may_dangle] C>(table: NonNull<()>) -> usize
    spec rows { specs.tail.Only (specs.tail.finds_alignment C-name) }
{
    unsafe { round_up(intrinsics::align_of::<C>(), intrinsics::align_from(table)) }
}

/// The cell's.
#[inline]
pub unsafe fn size_from<#[may_dangle] C, #[may_dangle] O>(table: NonNull<()>) -> usize
    spec rows { specs.tail.Only (specs.tail.finds_size C-name O-name) }
{
    let outer = intrinsics::size_of::<O>();
    let inner = intrinsics::size_of::<C>() - outer;
    let align = unsafe { intrinsics::align_from(table) };
    let offset = unsafe { round_up(outer, align) + round_up(inner, align) };
    unsafe {
        round_up(
            offset + intrinsics::size_from(table),
            align_from::<C>(table),
        )
    }
}
