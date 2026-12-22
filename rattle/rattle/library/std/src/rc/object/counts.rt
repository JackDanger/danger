// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The unsafe steps that an `Rc` of a `dyn` is made of. It finds its fields as an `Arc` of one does.

mod unproved;

use core::marker::{Owns, PhantomData};
use core::ptr::NonNull;
use crate::alloc::deallocate_bytes;
use crate::intrinsics;
use crate::object::tail::{self, RefTail, Tail};
use crate::object::{DynDrop, MutDyn, RefDyn, Table};
use crate::rc::{self, Rc};
use crate::sync::{ArcInner, Block, field, round_up, value_offset};

// ---- Owners

pub(super) struct Owner<D, C, O> {
    inner: NonNull<Block<D, C, O>>,
    table: NonNull<()>,
}

unsafe impl<D, C, O> Owns for Owner<D, C, O> {
    ghost Value = { D };
    ghost decode = { D-decode };
    ghost definition = { specs.rc.hidden_owner Self-mir (D-name, C-name, O-name) };
}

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
    pub(super) fn new<U, T>(source: Rc<U>, table: Table<T, D>, tail: Tail<U, T, D, C, O>) -> Owner<D, C, O>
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
        if unsafe { (*owners != 1) | (*observers != 1) } {
            return None;
        }

        let value: *mut u8 = unsafe { field!(inner, value_offset!(intrinsics::align_from(table))) };
        Some(unsafe { MutDyn::from_parts(intrinsics::retype(value), table) })
    }
}

unsafe impl<D: DynDrop, C, #[may_dangle] O> Drop for Owner<D, C, O> {
    #[inline]
    fn drop(&mut self)
        total_if { (D-is_total ≡ true) × ((value : _) → D-Drop.drop-total_if this-call value) }
        panics_only_if { (value : _) × D-Drop.drop-allows this-call value panic }
    {
        let Owner { inner, table } = *self;

        let count: *mut usize = unsafe { intrinsics::retype(inner) };
        let owners = unsafe { *count };
        if owners > 1 {
            unsafe { *count = owners - 1 };
            return;
        }
        unsafe { *count = 0 };

        let cell: *mut u8 = unsafe { field!(inner, value_offset!(tail::align_from::<C>(table))) };
        let cell = unsafe { intrinsics::retype(cell) };
        let value = unsafe { tail::value_from::<C, O>(table, cell) };
        unsafe { intrinsics::drop_from(table, value) };
        release(Observer { inner, table });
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
    ghost definition = { specs.rc.hidden_observer Self-mir (D-name, C-name, O-name) };
}

pub(super) fn hide<D: DynDrop, C, #[may_dangle] O, U, T>(
    source: rc::Observer<U>,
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

        let count: *mut usize = unsafe { field!(inner, intrinsics::size_of::<usize>()) };
        let observers = unsafe { *count };
        if observers > 1 {
            unsafe { *count = observers - 1 };
            return;
        }

        let value_align = unsafe { tail::align_from::<C>(table) };
        let word = intrinsics::size_of::<usize>();
        let size = unsafe { round_up!(value_offset!(value_align) + tail::size_from::<C, O>(table), word) };
        let align = round_up!(value_align, word);
        unsafe { deallocate_bytes(intrinsics::retype(inner), size, align) };
    }
}

// ---- Counts

/// The right to take one step on a block's counts, which an owner or an observer lends.
pub(super) struct Counts<'a, D, C, O>(NonNull<Block<D, C, O>>, NonNull<()>, PhantomData<&'a ()>);

unsafe impl<'a, D, C, O> Owns for Counts<'a, D, C, O> {
    ghost Value = { D };
    ghost decode = { D-decode };
    ghost definition = { specs.rc.hidden_counts Self-mir (D-name, C-name, O-name) lifetime-a };
}

impl<'a, D, C, O> Counts<'a, D, C, O> {
    #[inline]
    pub(super) fn of_owner(owner: &'a Owner<D, C, O>) -> Counts<'a, D, C, O>
        ensures { result ≡ owner.now }
    {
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
        let count: *mut usize = unsafe { intrinsics::retype(inner) };
        unsafe { *count }
    }

    pub(super) fn observers(self) -> usize {
        let Counts(inner, _, _) = self;
        let count: *mut usize = unsafe { field!(inner, intrinsics::size_of::<usize>()) };
        unsafe { *count }
    }

    /// It fails if the count is 0 or full.
    #[inline]
    pub(super) fn try_own(self) -> Option<Owner<D, C, O>>
        ensures { (owner : D) → result ≡ Some owner → owner ≡ self }
    {
        let Counts(inner, table, _) = self;
        let count: *mut usize = unsafe { intrinsics::retype(inner) };

        let owners = unsafe { *count };
        if (owners == 0) | (owners == !0) {
            return None;
        }
        unsafe { *count = owners + 1 };
        Some(Owner { inner, table })
    }

    /// It fails if the count is full.
    pub(super) fn try_observe(self) -> Option<Observer<D, C, O>> {
        let Counts(inner, table, _) = self;
        let count: *mut usize = unsafe { field!(inner, intrinsics::size_of::<usize>()) };

        let observers = unsafe { *count };
        if observers == !0 {
            return None;
        }
        unsafe { *count = observers + 1 };
        Some(Observer { inner, table })
    }
}
