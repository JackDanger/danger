// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One allocation, with slots for some keys and then for as many values.
//!
//! A `size_of` whose result isn't used shows the logic that the type has a layout.

ghost { from Rattle.std.specs.Collections.Nodes.Rows use IsSized, Restarts };
ghost { from Rattle.std.specs.Collections.Nodes.Rows.Block use has_shortcut, padding, usable };

use crate::alloc::{deallocate_bytes, out_of_memory, try_allocate_bytes};
use crate::intrinsics::{addr, align_of, retype, size_of, with_addr};
use core::marker::Owns;
use core::ptr::NonNull;
use core::slice::{from_raw_parts, from_raw_parts_mut};
use core::slot::Slot;

/// An empty block's address. It is the same for all types, so that a static can start with one.
const NOWHERE: usize = 1 << 30;

/// Its start is the index of the first slot that it lends, in each column. It points at that key, so a search needs
/// no arithmetic to begin.
///
/// Its owner keeps the start, the capacity and perhaps what `shortcut` gives, drops the values, and frees it.
pub(super) struct Block<K, V> {
    first_key: NonNull<(Slot<K>, Slot<V>)>,
}

unsafe impl<K, V> Owns for Block<K, V> {
    ghost Value = { specs.rows.Columns K V };
    ghost decode = { specs.row_block.decode K-decode V-decode };
    ghost agrees = { true };
    ghost definition = { specs.row_block.definition Self-mir K-name V-name };
}

unsafe impl<K: Send, V: Send> Send for Block<K, V> {}

unsafe impl<K: Sync, V: Sync> Sync for Block<K, V> {}

unsafe impl<#[may_dangle] K, #[may_dangle] V> Drop for Block<K, V> {
    #[inline]
    fn drop(&mut self);
}

impl<#[may_dangle] K, #[may_dangle] V> Block<K, V> {
    #[inline]
    pub(super) const fn empty() -> Block<K, V>
        ensures { IsSized result 0 0 × (result.shortcut ≡ 0) }
    {
        Block {
            first_key: unsafe { retype(with_addr(0 as *const u8, NOWHERE)) },
        }
    }

    #[inline]
    pub(super) fn new(capacity: usize) -> Block<K, V>
        ensures { IsSized result 0 capacity }
    {
        let (block, has_room) = Block::try_new(capacity);
        if !has_room {
            out_of_memory();
        }
        block
    }

    /// It also returns whether there was memory. If not, the block is empty.
    #[inline]
    pub(super) fn try_new(capacity: usize) -> (Block<K, V>, bool)
        ensures { IsSized result.0 0 (cond result.1 capacity 0) × (cond result.1 0 result.0.shortcut ≡ 0) }
    {
        size_of::<Slot<K>>();
        size_of::<Slot<V>>();
        if !is_possible(capacity, size_of::<K>(), size_of::<V>(), align_of::<V>()) {
            return (Block::empty(), false);
        }
        let size = block_size(capacity, size_of::<K>(), size_of::<V>(), align_of::<V>());
        let start = try_allocate_bytes(size, alignment(align_of::<K>(), align_of::<V>()));
        if addr(start) == 0 {
            return (Block::empty(), false);
        }
        let first_key = unsafe { retype(start) };
        (Block { first_key }, true)
    }

    #[inline]
    pub(super) fn free(self, start: usize, capacity: usize)
        requires { IsSized self start capacity }
    {
        let Block { first_key } = self;
        if capacity == 0 {
            return;
        }
        size_of::<Slot<K>>();
        size_of::<Slot<V>>();
        let key: *const u8 = unsafe { retype(first_key) };
        let base = with_addr(key, addr(key) - start * size_of::<K>());
        let size = block_size(capacity, size_of::<K>(), size_of::<V>(), align_of::<V>());
        unsafe { deallocate_bytes(base, size, alignment(align_of::<K>(), align_of::<V>())) }
    }

    #[inline(always)]
    pub(super) fn move_start(&mut self, from: usize, to: usize)
        requires { (self.old.start ≡ from) × to ≤ from + length self.old.keys }
        ensures size { IsSized self.new to (from + length self.old.keys) }
        ensures keys { Restarts self.old.keys self.new.keys from to }
        ensures values { Restarts self.old.values self.new.values from to }
    {
        let key: *const u8 = unsafe { retype(self.first_key) };
        let size = size_of::<K>();
        self.first_key = unsafe { retype(with_addr(key, addr(key) - from * size + to * size)) };
    }

    /// The distance from its first key to its first value, if that is worth keeping, or else 0.
    #[inline(always)]
    pub(super) fn shortcut(&self, start: usize, capacity: usize) -> usize
        requires { IsSized self.now start capacity }
        ensures { (result ≡ self.now.shortcut) × result < 2 ^ 16 }
    {
        shortcut(
            start,
            capacity,
            size_of::<K>(),
            size_of::<V>(),
            align_of::<V>(),
        )
    }

    #[inline(always)]
    pub(super) fn slots_mut(
        &mut self,
        start: usize,
        capacity: usize,
    ) -> (&mut [Slot<K>], &mut [Slot<V>])
        requires { IsSized self.old start capacity }
        ensures before { (result.0.old ≡ self.old.keys) × (result.1.old ≡ self.old.values) }
        ensures after { (self.new.start ≡ start) × (self.new.keys ≡ result.0.new) × (self.new.values ≡ result.1.new) }
        ensures keeps { self.new.shortcut ≡ self.old.shortcut }
    {
        let shortcut = self.shortcut(start, capacity);
        self.slots_mut_by(start, capacity, shortcut)
    }

    #[inline(always)]
    pub(super) fn slots_mut_by(
        &mut self,
        start: usize,
        capacity: usize,
        shortcut: usize,
    ) -> (&mut [Slot<K>], &mut [Slot<V>])
        requires { IsSized self.old start capacity × (shortcut ≡ self.old.shortcut) }
        ensures before { (result.0.old ≡ self.old.keys) × (result.1.old ≡ self.old.values) }
        ensures after { (self.new.start ≡ start) × (self.new.keys ≡ result.0.new) × (self.new.values ≡ result.1.new) }
        ensures keeps { self.new.shortcut ≡ self.old.shortcut }
    {
        size_of::<[Slot<K>; 0]>();
        size_of::<[Slot<V>; 0]>();

        let key: *const u8 = unsafe { retype(self.first_key) };
        let align = alignment(align_of::<K>(), align_of::<V>());
        let key = with_addr(key, usable(addr(key), capacity, align));
        let offset = distance_by(
            shortcut,
            start,
            capacity,
            size_of::<K>(),
            size_of::<V>(),
            align_of::<V>(),
        );
        let value = with_addr(key, addr(key) + offset);
        let count = capacity - start;
        unsafe {
            (
                from_raw_parts_mut(retype(key), count),
                from_raw_parts_mut(retype(value), count),
            )
        }
    }
}

impl<K, V> Block<K, V> {
    #[inline(always)]
    pub(super) fn slots(
        &self,
        start: usize,
        capacity: usize,
        shortcut: usize,
    ) -> (&[Slot<K>], &[Slot<V>])
        requires { IsSized self.now start capacity × (shortcut ≡ self.now.shortcut) }
        ensures { (result.0.now ≡ self.now.keys) × (result.1.now ≡ self.now.values) }
    {
        size_of::<Slot<K>>();
        size_of::<Slot<V>>();

        let key: *const u8 = unsafe { retype(self.first_key) };
        let align = alignment(align_of::<K>(), align_of::<V>());
        let key = with_addr(key, usable(addr(key), capacity, align));
        let offset = distance_by(
            shortcut,
            start,
            capacity,
            size_of::<K>(),
            size_of::<V>(),
            align_of::<V>(),
        );
        let value = with_addr(key, addr(key) + offset);
        let count = capacity - start;
        unsafe {
            (
                from_raw_parts(retype(key), count),
                from_raw_parts(retype(value), count),
            )
        }
    }
}

// ---- The layout's arithmetic. Most of it folds, since each size and alignment is a constant.

#[inline(always)]
fn alignment(key_align: usize, value_align: usize) -> usize
    ensures { result ≡ max key_align value_align }
{
    if key_align < value_align {
        value_align
    } else {
        key_align
    }
}

/// Where its slices begin. `NOWHERE` doesn't suit the largest alignments, so an empty block's then begin elsewhere.
#[inline(always)]
fn usable(address: usize, capacity: usize, align: usize) -> usize
    requires { 0 < align }
    ensures { result ≡ usable address capacity align }
{
    if NOWHERE % align != 0 && capacity == 0 {
        return align;
    }
    address
}

/// The bytes between the keys and the values.
#[inline(always)]
fn padding(capacity: usize, key_size: usize, value_align: usize) -> usize
    requires { 0 < value_align × capacity * key_size < 2 ^ usize_bits }
    ensures { result ≡ padding (capacity * key_size) value_align }
{
    if key_size % value_align == 0 {
        return 0;
    }
    (value_align - capacity * key_size % value_align) % value_align
}

#[inline(always)]
fn block_size(capacity: usize, key_size: usize, value_size: usize, value_align: usize) -> usize
    requires positive { 0 < value_align }
    requires fits {
        capacity * key_size + padding (capacity * key_size) value_align + capacity * value_size
        < 2 ^ usize_bits
    }
    ensures {
        result
        ≡ capacity * key_size + padding (capacity * key_size) value_align + capacity * value_size
    }
{
    capacity * key_size + padding(capacity, key_size, value_align) + capacity * value_size
}

/// Whether a block can be this large.
#[inline(always)]
fn is_possible(capacity: usize, key_size: usize, value_size: usize, value_align: usize) -> bool
    requires { 0 < value_align }
    ensures {
        let size = capacity * key_size + padding (capacity * key_size) value_align + capacity * value_size in
        result ≡ true → 2 * size < 2 ^ usize_bits × (has_shortcut key_size value_size ≡ true → size < 2 ^ 16)
    }
{
    let (Some(keys), Some(values)) = (
        capacity.checked_mul(key_size),
        capacity.checked_mul(value_size),
    ) else {
        return false;
    };
    let most = if has_shortcut(key_size, value_size) {
        u16::MAX as usize
    } else {
        !0 / 2
    };
    let between = padding(capacity, key_size, value_align);
    keys <= most && between <= most - keys && values <= most - keys - between
}

/// From the key at the start to its value.
#[inline(always)]
fn distance(
    start: usize,
    capacity: usize,
    key_size: usize,
    value_size: usize,
    value_align: usize,
) -> usize
    requires inside { start ≤ capacity × 0 < value_align }
    requires fits {
        capacity * key_size + padding (capacity * key_size) value_align + capacity * value_size
        < 2 ^ usize_bits
    }
    ensures {
        start * key_size + result
        ≡ capacity * key_size + padding (capacity * key_size) value_align + start * value_size
    }
{
    // With equal sizes the start cancels out, which O3 doesn't see.
    let skipped = if key_size == value_size { 0 } else { start };
    (capacity - skipped) * key_size
        + padding(capacity, key_size, value_align)
        + skipped * value_size
}

/// Whether the distance takes several steps to compute, and fits a `u16` for up to 127 slots. Then `is_possible`
/// refuses a block of more bytes than a `u16` holds.
#[inline(always)]
fn has_shortcut(key_size: usize, value_size: usize) -> bool
    ensures { result ≡ has_shortcut key_size value_size }
{
    key_size != value_size && value_size != 0 && key_size <= 256 && value_size <= 256
}

#[inline(always)]
fn shortcut(
    start: usize,
    capacity: usize,
    key_size: usize,
    value_size: usize,
    value_align: usize,
) -> usize
    requires inside { start ≤ capacity × 0 < value_align }
    requires fits {
        capacity * key_size + padding (capacity * key_size) value_align + capacity * value_size
        < 2 ^ usize_bits
    }
    ensures {
        result
        ≡ cond (has_shortcut key_size value_size)
            (capacity * key_size + padding (capacity * key_size) value_align + start * value_size - start * key_size) 0
    }
{
    if !has_shortcut(key_size, value_size) {
        return 0;
    }
    distance(start, capacity, key_size, value_size, value_align)
}

#[inline(always)]
fn distance_by(
    shortcut: usize,
    start: usize,
    capacity: usize,
    key_size: usize,
    value_size: usize,
    value_align: usize,
) -> usize
    requires inside { start ≤ capacity × 0 < value_align }
    requires fits {
        capacity * key_size + padding (capacity * key_size) value_align + capacity * value_size
        < 2 ^ usize_bits
    }
    requires is_right {
        shortcut
        ≡ cond (has_shortcut key_size value_size)
            (capacity * key_size + padding (capacity * key_size) value_align + start * value_size - start * key_size) 0
    }
    ensures {
        result ≡ capacity * key_size + padding (capacity * key_size) value_align + start * value_size - start * key_size
    }
{
    if has_shortcut(key_size, value_size) {
        return shortcut;
    }
    distance(start, capacity, key_size, value_size, value_align)
}
