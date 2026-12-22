// Modified by Anthropic, 2026-12-14

//! Finding a key's place in a node, given how it compares with each key there. It is safe for any comparison.

ghost { from Rattle.std.specs.Collections.Nodes.Spots use Seeks, Tells, spot_of };

use super::row::Row;
use crate::collections::ord_key::Sought;
use core::cmp::Ordering::{self, Equal, Greater, Less};
use core::mem::{align_of, size_of};

/// A map with more entries than this is mostly outside the cache.
const CACHED: usize = 1 << 17;

/// Two bits for each of the latest changes: whether it was at the front of its node, and whether at the back.
#[derive(Clone, Copy)]
pub(super) struct Trend(u16);

pub(super) const NO_TREND: Trend = Trend(0);
const ALL_AT_FRONT: u16 = 0x5555;
const ALL_AT_BACK: u16 = 0xaaaa;

impl Trend {
    #[inline(always)]
    pub(super) fn after(self, index: usize, last: usize) -> Trend {
        Trend(self.0 << 2 | (index == 0) as u16 | ((index == last) as u16) << 1)
    }

    #[inline(always)]
    pub(super) fn was_at_back(self) -> bool {
        self.0 & 2 != 0
    }
}

/// The index of the equal key, or else the index at which it belongs. The whole map has `total` entries.
#[inline(always)]
pub(super) fn search_by<K, V, S: Sought<K>>(
    entries: &Row<K, V>,
    total: usize,
    sought: S,
) -> Result<usize, usize>
    ensures found { (index : ℕ) → result ≡ Ok index → index < length entries.now }
    ensures absent { (index : ℕ) → result ≡ Err index → index ≤ length entries.now }
    ensures place {
        (cmp : _) (query : _) → specs.raw_tree.Searches (S-Sought.gives sought) cmp query
        → specs.btree.Ascends cmp entries.now → specs.nodes.IsPlace query entries.now result
    }
{
    search(entries.keys(), total, sought)
}

/// The same, but it first tries the end where all of the latest changes were, if there is one.
#[inline(always)]
pub(super) fn search_along<K, V, S: Sought<K>>(
    entries: &Row<K, V>,
    trend: Trend,
    total: usize,
    sought: S,
) -> Result<usize, usize>
    ensures found { (index : ℕ) → result ≡ Ok index → index < length entries.now }
    ensures absent { (index : ℕ) → result ≡ Err index → index ≤ length entries.now }
    ensures place {
        (cmp : _) (query : _) → specs.raw_tree.Searches (S-Sought.gives sought) cmp query
        → specs.btree.Ascends cmp entries.now → specs.nodes.IsPlace query entries.now result
    }
{
    follow(entries.keys(), trend, total, sought)
}

#[inline(always)]
fn follow<K, S: Sought<K>>(
    keys: &[K],
    trend: Trend,
    total: usize,
    sought: S,
) -> Result<usize, usize>
    ensures inside { spot_of result ≤ 2 * length keys.now }
    ensures finds { (spot : ℕ) → Seeks (S-Sought.gives sought) keys.now spot → spot_of result ≡ spot }
{
    let len = keys.len();
    if (trend.0 == ALL_AT_FRONT || trend.0 == ALL_AT_BACK) && len > 0 {
        let index = if trend.0 == ALL_AT_FRONT { 0 } else { len - 1 };
        match probe(keys, index, sought) {
            Less if index == 0 => return Err(0),
            Equal => return Ok(index),
            Greater if index + 1 == len => return Err(len),
            _ => {}
        }
    }
    search(keys, total, sought)
}

/// It guesses what a comparison costs from the key's layout. Only speed rests on the guess.
#[inline(always)]
fn search<K, S: Sought<K>>(keys: &[K], total: usize, sought: S) -> Result<usize, usize>
    ensures inside { spot_of result ≤ 2 * length keys.now }
    ensures finds { (spot : ℕ) → Seeks (S-Sought.gives sought) keys.now spot → spot_of result ≡ spot }
{
    if is_like_number::<K>() {
        return narrow(keys, sought);
    }
    if is_like_text::<K>() || (keys.len() >= 16 && is_spread::<K>(total)) {
        return scan(keys, sought);
    }

    // Queues use the first few keys most, which is worth one more comparison if that is cheap.
    if is_plain::<K>() && keys.len() >= 16 && probe(keys, 3, sought).is_lt() {
        match stride(keys, 0, 3, 0, sought) {
            Ok(index) => return Ok(index),
            Err((index, _)) => return Err(index),
        }
    }
    halve(keys, sought)
}

/// Whether comparisons will probably miss the cache, in a map of so many entries.
#[inline(always)]
fn is_spread<K>(total: usize) -> bool {
    total > CACHED && (size_of::<K>() > 8 || has_pointer::<K>())
}

#[inline(always)]
fn is_like_number<K>() -> bool {
    size_of::<K>() <= 8 && size_of::<K>() == align_of::<K>() && !has_pointer::<K>()
}

#[inline(always)]
fn is_like_text<K>() -> bool {
    8 < size_of::<K>() && size_of::<K>() <= 24 && has_pointer::<K>()
}

#[inline(always)]
fn is_plain<K>() -> bool {
    size_of::<K>() <= 24 && !has_pointer::<K>()
}

/// A pointer has just one spare value, which is null.
#[inline(always)]
fn has_pointer<K>() -> bool {
    size_of::<Option<K>>() == size_of::<K>() && size_of::<Option<Option<K>>>() > size_of::<K>()
}

/// It doesn't branch on a comparison until the last, so the processor has nothing to guess.
#[inline(always)]
fn narrow<K, S: Sought<K>>(keys: &[K], sought: S) -> Result<usize, usize>
    ensures inside { spot_of result ≤ 2 * length keys.now }
    ensures finds { (spot : ℕ) → Seeks (S-Sought.gives sought) keys.now spot → spot_of result ≡ spot }
{
    let (mut low, mut size) = (0, keys.len());
    if 16 <= size && size <= 64 {
        low = quarter(keys, 0, (size + 3) / 4, sought).min(size - 16);
        low = quarter(keys, low, 4, sought);
        low = quarter(keys, low, 1, sought);
    } else if size == 0 {
        return Err(0);
    } else {
        while size > 1 {
            low = pick(keys, low, low + size / 2, sought);
            size -= size / 2;
        }
    }
    match probe(keys, low, sought) {
        Less => return Err(low),
        Equal => return Ok(low),
        Greater => return Err(low + 1),
    }
}

/// The start of the key's part, among four of `step` keys. No comparison waits for another, so cache misses overlap.
#[inline(always)]
fn quarter<K, S: Sought<K>>(keys: &[K], low: usize, step: usize, sought: S) -> usize
    requires { low + 3 * step < length keys.now }
    ensures inside { result ≤ low + 3 * step }
    ensures finds {
        (spot : ℕ) → Seeks (S-Sought.gives sought) keys.now spot → 2 * low ≤ spot → spot ≤ 2 * (low + 4 * step)
        → 2 * result ≤ spot × spot ≤ 2 * (result + step)
    }
{
    // A dev build would make branches of a loop's picks.
    let of_two = pick(keys, low, low + step, sought);
    let of_three = pick(keys, of_two, low + 2 * step, sought);
    pick(keys, of_three, low + 3 * step, sought)
}

#[inline(always)]
fn pick<K, S: Sought<K>>(keys: &[K], low: usize, high: usize, sought: S) -> usize
    requires { low ≤ high × high < length keys.now }
    ensures inside { result ≤ high }
    ensures finds {
        (spot : ℕ) → Seeks (S-Sought.gives sought) keys.now spot
        → (spot ≤ 2 * high → result ≡ low) × (2 * high < spot → result ≡ high)
    }
{
    if probe(keys, high, sought).is_lt() {
        low
    } else {
        high
    }
}

/// It makes the fewest comparisons. With equality out of the way, an optimizer needs no branch to pick a half.
#[inline(always)]
fn halve<K, S: Sought<K>>(keys: &[K], sought: S) -> Result<usize, usize>
    ensures inside { spot_of result ≤ 2 * length keys.now }
    ensures finds { (spot : ℕ) → Seeks (S-Sought.gives sought) keys.now spot → spot_of result ≡ spot }
{
    let (mut low, mut size) = (0, keys.len());
    while size > 0 {
        let high = low + (size - size / 2);
        let order = probe(keys, high - 1, sought);
        if order.is_eq() {
            return Ok(high - 1);
        }
        if order.is_gt() {
            low = high;
        }
        size /= 2;
    }
    Err(low)
}

/// For comparisons that are slow or miss the cache. The processor guesses that it goes on, and starts the next early.
#[inline(always)]
fn scan<K, S: Sought<K>>(keys: &[K], sought: S) -> Result<usize, usize>
    ensures inside { spot_of result ≤ 2 * length keys.now }
    ensures finds { (spot : ℕ) → Seeks (S-Sought.gives sought) keys.now spot → spot_of result ≡ spot }
{
    let (low, high) = match stride(keys, 0, keys.len(), 15, sought) {
        Ok(index) => return Ok(index),
        Err(rest) => rest,
    };
    let (low, high) = match stride(keys, low, high, 3, sought) {
        Ok(index) => return Ok(index),
        Err(rest) => rest,
    };
    match stride(keys, low, high, 0, sought) {
        Ok(index) => return Ok(index),
        Err((index, _)) => return Err(index),
    }
}

/// It skips so many keys before each comparison. Unless it meets the equal key, it returns those still in question.
#[inline(always)]
fn stride<K, S: Sought<K>>(
    keys: &[K],
    mut low: usize,
    high: usize,
    skipped: usize,
    sought: S,
) -> Result<usize, (usize, usize)>
    requires { low ≤ high × high ≤ length keys.now }
    ensures inside {
        elim result [ Ok index ↦ index < high | Err rest ↦ rest.0 ≤ rest.1 × rest.1 ≤ high × rest.1 ≤ rest.0 + skipped ]
    }
    ensures finds {
        (spot : ℕ) → Seeks (S-Sought.gives sought) keys.now spot → 2 * low ≤ spot → spot ≤ 2 * high
        → elim result [ Ok index ↦ spot ≡ 2 * index + 1 | Err rest ↦ 2 * rest.0 ≤ spot × spot ≤ 2 * rest.1 ]
    }
{
    while skipped < high - low {
        let index = low + skipped;
        let order = probe(keys, index, sought);
        if !order.is_gt() {
            if order.is_eq() {
                return Ok(index);
            }
            return Err((low, index));
        }
        low = index + 1;
    }
    Err((low, high))
}

#[inline(always)]
fn probe<K, S: Sought<K>>(keys: &[K], index: usize, sought: S) -> Ordering
    requires { index < length keys.now }
    ensures { (spot : ℕ) → Seeks (S-Sought.gives sought) keys.now spot → Tells spot index result }
{
    sought.against(&keys[index])
}
