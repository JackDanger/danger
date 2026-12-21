// Modified by Anthropic, 2026-12-14

//! Adding to a count, whatever the type of its block.

use crate::alloc::out_of_memory;
use crate::intrinsics;

/// Adding to a larger count is like asking a full heap for more.
macro_rules! max_count {
    () => { !0usize >> 1 };
}

#[inline]
pub(super) unsafe fn add_one<'a>(count: *mut usize)
    ghost it: { specs.Count × specs.Sharing }
    requires* { specs.arc.fcount_at it lifetime-a count }
    requires* { specs.arc.fpositive it lifetime-a }
    ensures* { specs.arc.fone_more it }
{
    // The proof needs this on the stack, to bound how many threads can be about to abort.
    let spare = 0u32;
    let _ = &raw const spare;

    if unsafe { intrinsics::fetch_add_seq_cst(count, 1) } > max_count!() {
        out_of_memory();
    }
}

/// It fails if the count of owners is 0, full or locked, or changes meanwhile.
pub(super) unsafe fn try_add_one<'a>(count: *mut usize) -> bool
    ghost sharing: { specs.Sharing }
    requires* { specs.arc.fcount_at (specs.of_owners, sharing) lifetime-a count }
    ensures* { specs.arc.fone_more_if result-mir (specs.of_owners, sharing) }
{
    let seen = unsafe { intrinsics::atomic_load_seq_cst(count) };
    if (seen == 0) | (seen > max_count!()) {
        return false;
    }
    unsafe { intrinsics::compare_exchange_seq_cst(count, seen, seen + 1) == seen }
}

/// How many owners a count stands for. It is all ones while the only owner looks for weak pointers.
pub(super) fn owners_in(count: usize) -> usize {
    if count == !0 { 1 } else { count }
}

/// Whether `try_add_one` may yet succeed, given the count of owners.
pub(super) fn may_retry(count: usize) -> bool {
    if owners_in(count) > max_count!() {
        out_of_memory();
    }
    count != 0
}
