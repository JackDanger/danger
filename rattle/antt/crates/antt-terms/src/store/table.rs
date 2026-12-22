// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How the crate's lists grow and number their entries: what the allocator refuses ends the task.

/// A table this large (bytes of rows) grows [`BIG_TABLE_GROWTH`]-fold rather than twofold.
pub(crate) const BIG_TABLE_BYTES: usize = 16 << 20;
/// How many times its size a big table grows to at once (see [`BIG_TABLE_BYTES`]).
pub(crate) const BIG_TABLE_GROWTH: usize = 8;

/// Grow `v` so that it holds at least `needed` elements:
/// twofold while small, [`BIG_TABLE_GROWTH`]-fold once its capacity
/// occupies [`BIG_TABLE_BYTES`], never past `u32::MAX` elements (every user indexes by `u32`),
/// and by plain doubling where the larger reservation cannot be had (a `ulimit -v`, a kernel
/// that refuses to overcommit) — the reservation is an optimization, not a need. When the allocator refuses even the doubling, the
/// task ends with [`super::Resource::Memory`] — a located refusal — instead of the allocator
/// aborting the process.
#[cold]
#[inline(never)]
pub(crate) fn grow_vec<T>(v: &mut Vec<T>, needed: usize) {
    let cap = v.capacity();
    let row = std::mem::size_of::<T>().max(1);
    let big = cap.saturating_mul(row) >= BIG_TABLE_BYTES;
    let target = if big {
        cap.saturating_mul(BIG_TABLE_GROWTH)
    } else {
        cap.saturating_mul(2)
    };
    let target = target.max(needed).max(4).min(u32::MAX as usize);
    assert!(needed <= target, "a table reached its u32 row capacity");
    if big && v.try_reserve_exact(target - v.len()).is_ok() {
        return;
    }
    let fallback = cap
        .saturating_mul(2)
        .max(needed)
        .max(4)
        .min(u32::MAX as usize);
    if v.try_reserve_exact(fallback - v.len()).is_ok() {
        return;
    }
    // the allocator refused even doubling: the process is at an address-space or memory limit.
    // Refuse, rather than creep on by exact-need reallocations, which would copy the whole table
    // per push (quadratic) only to fail a little later
    refuse_growth(cap.saturating_mul(row));
}

/// End the task with the located [`super::Resource::Memory`] refusal instead of letting the
/// allocator abort the process. `held` is the bytes the refused structure had room for (for a
/// vector refused at creation, what it asked for; for a hash table an estimate: the entries it
/// could hold times an entry's size, its control bytes not counted).
#[cold]
#[inline(never)]
pub(crate) fn refuse_growth(held: usize) -> ! {
    super::raise_loudly(super::Resource::Memory, held as u64, 0)
}

/// `Vec::push` under [`grow_vec`]'s policy (eightfold once large): for a task's scratch term
/// tables. A growth the allocator refuses ends the task.
#[inline]
pub(crate) fn push_growing<T>(v: &mut Vec<T>, x: T) {
    if v.len() == v.capacity() {
        grow_vec(v, v.len() + 1);
    }
    v.push(x);
}

/// `Vec::reserve(additional)`, or the task's refusal where the allocator has no room.
#[cold]
pub(crate) fn reserve_more<T>(v: &mut Vec<T>, additional: usize) {
    if v.try_reserve(additional).is_err() {
        refuse_growth(v.capacity().saturating_mul(std::mem::size_of::<T>()));
    }
}

/// A vector with room for `cap` elements, or the task's refusal where the allocator has none.
pub(crate) fn vec_with_room<T>(cap: usize) -> Vec<T> {
    let mut v = Vec::new();
    if v.try_reserve_exact(cap).is_err() {
        refuse_growth(cap.saturating_mul(std::mem::size_of::<T>()));
    }
    v
}

/// Room for one more entry in `m`, asked for before the insert: a hash map grows by rehashing
/// into a larger table, and where the allocator refuses that the task ends
/// ([`refuse_growth`]) with the map as it was.
#[inline]
pub(crate) fn room_in_map<K: Eq + std::hash::Hash, V, S: std::hash::BuildHasher>(
    m: &mut std::collections::HashMap<K, V, S>,
) {
    if m.len() == m.capacity()
        && m.try_reserve(more_room(m.len())).is_err()
        && m.try_reserve(1).is_err()
    {
        refuse_growth(m.capacity().saturating_mul(std::mem::size_of::<(K, V)>()));
    }
}

/// How many entries a full map of `len` makes room for: growing writes every entry again, so a small one grows fourfold.
/// The last such step makes 131,072 places for 28,673 entries. Where an entry is charged twice its size, 74,000 of them are not charged.
fn more_room(len: usize) -> usize {
    if len < 1 << 16 { (3 * len).max(28) } else { 1 }
}

/// [`room_in_map`] for a set.
#[inline]
pub(crate) fn room_in_set<K: Eq + std::hash::Hash, S: std::hash::BuildHasher>(
    s: &mut std::collections::HashSet<K, S>,
) {
    if s.len() == s.capacity()
        && s.try_reserve(more_room(s.len())).is_err()
        && s.try_reserve(1).is_err()
    {
        refuse_growth(s.capacity().saturating_mul(std::mem::size_of::<K>()));
    }
}

/// Where a list's ids end ([`next_id`]).
pub(crate) const MAX_IDS: u32 = u32::MAX - 1;

/// The `u32` id of the next entry of a list that holds `len`. The ids end at
/// [`MAX_IDS`]. There the task is refused with [`super::Resource::Ids`], before anything is
/// written. So no two entries that a list holds at one time have one id: they would be taken for
/// one another, and a false statement could be accepted. (It is for lists that name an entry by
/// its position.)
#[inline]
pub(crate) fn next_id(len: usize) -> u32 {
    id_of(len).unwrap_or_else(|| out_of_ids(id_end()))
}

/// [`next_id`], or `None` where the ids have ended.
#[inline]
pub(crate) fn id_of(len: usize) -> Option<u32> {
    u32::try_from(len).ok().filter(|&id| id < id_end())
}

#[inline]
fn id_end() -> u32 {
    #[cfg(not(test))]
    return MAX_IDS;
    #[cfg(test)]
    ID_END.get()
}

#[cold]
#[inline(never)]
pub(crate) fn out_of_ids(end: u32) -> ! {
    super::raise_loudly(super::Resource::Ids, 0, u64::from(end))
}

#[cfg(test)]
thread_local! {
    /// Where [`next_id`]'s ids end on this thread: lowered by the tests that fill each list.
    pub(crate) static ID_END: std::cell::Cell<u32> = const { std::cell::Cell::new(MAX_IDS) };
}
