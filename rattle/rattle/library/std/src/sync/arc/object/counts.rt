// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The unsafe steps that an `Arc` of a `dyn` is made of.
//!
//! Its block is the `ArcInner` of a type that only the table knows, so the fields are found by their offsets.
//! `C` is the cell around the `dyn` and `O` its `Outer`. With no cell, they are `()` and `D`.

mod unproved;

use core::cell::UnsafeCell;
use core::marker::{Owns, PhantomData};
use core::ptr::NonNull;
use crate::alloc::deallocate_bytes;
use crate::intrinsics;
use crate::object::tail::{self, RefTail, Tail};
use crate::object::{DynDrop, MutDyn, RefDyn, Table};
use crate::sync::arc::adding::{add_one, try_add_one};
use crate::sync::arc::{self, Arc, ArcInner};

macro_rules! round_up {
    ($number:expr, $unit:ident) => { ($number + ($unit - 1)) / $unit * $unit };
}

/// The address that is this many bytes into a block.
macro_rules! field {
    ($inner:ident, $offset:expr) => {{
        let offset = $offset;
        let start = intrinsics::retype($inner);
        intrinsics::with_addr(start, intrinsics::addr(start) + offset)
    }};
}

/// The value follows the two counts, unless it needs more alignment than that.
macro_rules! value_offset {
    ($align:expr) => {{
        let counts = 2 * intrinsics::size_of::<usize>();
        round_up!($align, counts)
    }};
}

pub(crate) use {field, round_up, value_offset};

/// It only gives the parameters their variance.
pub(crate) type Block<D, C, O> = (D, UnsafeCell<C>, O);

// ---- Owners

pub(super) struct Owner<D, C, O> {
    inner: NonNull<Block<D, C, O>>,
    table: NonNull<()>,
}

unsafe impl<D, C, O> Owns for Owner<D, C, O> {
    ghost Value = { D };
    ghost decode = { D-decode };
    ghost definition = { specs.shared_object.hidden_owner Self-mir (D-name, C-name, O-name) };
}

unsafe impl<D: Send, C: Send + Sync, O: Send + Sync> Send for Owner<D, C, O> {}
unsafe impl<D: Send, C: Send + Sync, O: Send + Sync> Sync for Owner<D, C, O> {}

impl<D, C, O> Owner<D, C, O> {
    #[inline]
    pub(super) fn cell(&self) -> RefTail<'_, D, C> {
        let inner = self.inner;
        let table = self.table;
        let cell: *mut u8 = unsafe { field!(inner, value_offset!(tail::align_from::<C>(table))) };
        unsafe { RefTail::from_parts(intrinsics::retype(cell), table) }
    }
}

impl<D: DynDrop, C, #[may_dangle] O> Owner<D, C, O> {
    #[inline]
    pub(super) fn new<U, T>(source: Arc<U>, table: Table<T, D>, tail: Tail<U, T, D, C, O>) -> Owner<D, C, O>
        ensures { specs.shared_object.HidesCell source table tail result }
    {
        let inner: *mut ArcInner<U> = unsafe { intrinsics::retype(source.0) };
        intrinsics::forget(source);
        intrinsics::forget(tail);
        unsafe { Owner { inner: intrinsics::retype(&raw mut (*inner).owners), table: intrinsics::retype(table) } }
    }
}

impl<D> Owner<D, (), D> {
    #[inline]
    pub(super) fn as_ref(&self) -> RefDyn<'_, D>
        ensures { result.now ≡ self.now }
    {
        let inner = self.inner;
        let table = self.table;
        let value: *mut u8 = unsafe { field!(inner, value_offset!(intrinsics::align_from(table))) };
        unsafe { RefDyn::from_parts(intrinsics::retype(value), table) }
    }

    pub(super) fn get_mut(&mut self) -> Option<MutDyn<'_, D>>
        ensures {
            elim result [
                | Some value ↦ (value.old ≡ self.old) × (self.new ≡ value.new)
                | None ↦ self.new ≡ self.old
            ]
        }
    {
        let inner = self.inner;
        let table = self.table;
        let owners: *mut usize = unsafe { intrinsics::retype(inner) };
        let observers: *mut usize = unsafe { field!(inner, intrinsics::size_of::<usize>()) };

        // As for a plain `Arc`, the lock keeps a weak pointer from becoming an owner meanwhile.
        if unsafe { intrinsics::compare_exchange_seq_cst(owners, 1, !0) } != 1 {
            return None;
        }
        if unsafe { intrinsics::atomic_load_seq_cst::<usize>(observers) } != 1 {
            unsafe { intrinsics::swap_seq_cst(owners, 1) };
            return None;
        }

        unsafe { *owners = 1 };
        unsafe { *observers = 1 };
        let value: *mut u8 = unsafe { field!(inner, value_offset!(intrinsics::align_from(table))) };
        Some(unsafe { MutDyn::from_parts(intrinsics::retype(value), table) })
    }
}

impl<D, C, O> Clone for Owner<D, C, O> {
    ghost is_clone = { specs.clone.Equal };

    #[inline]
    fn clone(&self) -> Owner<D, C, O> {
        let inner = self.inner;
        let table = self.table;
        unsafe { add_one(intrinsics::retype(inner)) };
        Owner { inner, table }
    }
}

unsafe impl<D: DynDrop, C, #[may_dangle] O> Drop for Owner<D, C, O> {
    #[inline]
    fn drop(&mut self)
        total_if { (D-is_total ≡ true) × ((value : _) → D-Drop.drop-total_if this-call value) }
        panics_only_if { (value : _) × D-Drop.drop-allows this-call value panic }
    {
        let Owner { inner, table } = *self;

        // This subtracts 1.
        if unsafe { intrinsics::fetch_add_seq_cst::<usize>(intrinsics::retype(inner), !0) } == 1 {
            let cell: *mut u8 = unsafe { field!(inner, value_offset!(tail::align_from::<C>(table))) };
            let cell = unsafe { intrinsics::retype(cell) };
            let value = unsafe { tail::value_from::<C, O>(table, cell) };
            unsafe { intrinsics::drop_from(table, value) };
            release(Observer { inner, table });
        }
    }
}

// ---- Observers

/// It keeps an `Owner`'s block, but not its value.
pub(super) struct Observer<D, C, O> {
    inner: NonNull<Block<D, C, O>>,
    table: NonNull<()>,
}

unsafe impl<D, C, O> Owns for Observer<D, C, O> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.shared_object.hidden_observer Self-mir (D-name, C-name, O-name) };
}

unsafe impl<D: Send, C: Send + Sync, O: Send + Sync> Send for Observer<D, C, O> {}
unsafe impl<D: Send, C: Send + Sync, O: Send + Sync> Sync for Observer<D, C, O> {}

pub(super) fn hide<D: DynDrop, C, #[may_dangle] O, U, T>(
    source: arc::Observer<U>,
    table: Table<T, D>,
    tail: Tail<U, T, D, C, O>,
) -> Observer<D, C, O> {
    let inner: *mut ArcInner<U> = unsafe { intrinsics::retype(source.0) };
    intrinsics::forget(source);
    intrinsics::forget(tail);
    unsafe { Observer { inner: intrinsics::retype(&raw mut (*inner).owners), table: intrinsics::retype(table) } }
}

fn release<#[may_dangle] D, #[may_dangle] C, #[may_dangle] O>(_observer: Observer<D, C, O>) {}

unsafe impl<#[may_dangle] D, #[may_dangle] C, #[may_dangle] O> Drop for Observer<D, C, O> {
    fn drop(&mut self) {
        let Observer { inner, table } = *self;

        // This subtracts 1.
        if unsafe { intrinsics::fetch_add_seq_cst::<usize>(field!(inner, intrinsics::size_of::<usize>()), !0) } == 1 {
            let value_align = unsafe { tail::align_from::<C>(table) };
            let word = intrinsics::size_of::<usize>();
            let size = unsafe { round_up!(value_offset!(value_align) + tail::size_from::<C, O>(table), word) };
            let align = round_up!(value_align, word);
            unsafe { deallocate_bytes(intrinsics::retype(inner), size, align) };
        }
    }
}

// ---- Counts

/// The right to take one step on a block's counts, which an owner or an observer lends.
pub(super) struct Counts<'a, D, C, O>(NonNull<Block<D, C, O>>, NonNull<()>, PhantomData<&'a ()>);

unsafe impl<'a, D, C, O> Owns for Counts<'a, D, C, O> {
    ghost Value = { Unit };
    ghost decode = { λ _ _. tt };
    ghost definition = { specs.shared_object.hidden_counts Self-mir (D-name, C-name, O-name) lifetime-a };
}

impl<'a, D, C, O> Counts<'a, D, C, O> {
    pub(super) fn of_owner(owner: &'a Owner<D, C, O>) -> Counts<'a, D, C, O> {
        Counts(owner.inner, owner.table, PhantomData)
    }

    pub(super) fn of_observer(observer: &'a Observer<D, C, O>) -> Counts<'a, D, C, O> {
        Counts(observer.inner, observer.table, PhantomData)
    }

    pub(super) fn address(self) -> usize {
        let Counts(inner, _, _) = self;
        intrinsics::addr::<u8>(unsafe { intrinsics::retype(inner) })
    }

    pub(super) fn owners(self) -> usize {
        let Counts(inner, _, _) = self;
        unsafe { intrinsics::atomic_load_seq_cst(intrinsics::retype(inner)) }
    }

    pub(super) fn observers(self) -> usize {
        let Counts(inner, _, _) = self;
        unsafe { intrinsics::atomic_load_seq_cst::<usize>(field!(inner, intrinsics::size_of::<usize>())) }
    }

    /// It fails if the count is 0, full or locked, or changes meanwhile.
    pub(super) fn try_own(self) -> Option<Owner<D, C, O>> {
        let Counts(inner, table, _) = self;
        if unsafe { try_add_one(intrinsics::retype(inner)) } {
            return Some(Owner { inner, table });
        }
        None
    }

    pub(super) fn observe(self) -> Observer<D, C, O> {
        let Counts(inner, table, _) = self;
        unsafe { add_one(field!(inner, intrinsics::size_of::<usize>())) };
        Observer { inner, table }
    }
}
