// Modified by Anthropic, 2026-12-14

//! What every allocator promises.

use crate::intrinsics;
use super::write_zeros;

#[derive(Copy, PartialEq, Eq)]
pub struct AllocError;

pub unsafe trait Allocator<level l> logic l {
    /// The heap that a handle stands for: an id, and the lifetime for which its blocks are lent.
    ghost heap: { specs.Model → specs.allocator.HeapModel };

    /// The impl's own part of `may_free`, such as a block's header.
    ghost Extra: { specs.Name {l} };

    fn allocate(&self, size: usize, align: usize) -> Result<*mut u8, AllocError>
        requires { specs.IsAlignment align }
        ensures* {
            specs.allocator.if_ok result-mir λ p. [
                specs.fact (specs.IsSpan p size align),
                specs.allocator.outlives (heap self-model) Self-name,
                specs.allocator.lent_bytes (heap self-model) p size,
                specs.allocator.may_free Extra (heap self-model) p size align,
            ]
        };

    unsafe fn deallocate(&self, p: *mut u8, size: usize, align: usize)
        requires* { specs.allocator.lent_bytes (heap self-model) p size }
        requires* { specs.allocator.may_free Extra (heap self-model) p size align };

    /// The same as `allocate`, and each byte is 0.
    fn allocate_zeroed(&self, size: usize, align: usize) -> Result<*mut u8, AllocError>
        requires { specs.IsAlignment align }
        ensures* {
            specs.allocator.if_ok result-mir λ p. [
                specs.fact (specs.IsSpan p size align),
                specs.allocator.outlives (heap self-model) Self-name,
                specs.allocator.lent_zeros (heap self-model) p size,
                specs.allocator.may_free Extra (heap self-model) p size align,
            ]
        }
    {
        let answer = self.allocate(size, align);
        if let Ok(block) = answer {
            unsafe { write_zeros(block, size) };
        }
        answer
    }

    /// Makes a block larger or smaller, and keeps the bytes that fit. It may move, so `p` is dead after an `Ok`.
    unsafe fn reallocate(&self, p: *mut u8, size: usize, new_size: usize, align: usize) -> Result<*mut u8, AllocError>
        ghost prefix: { specs.allocator.Prefix }
        requires { specs.IsAlignment align × prefix.size ≤ new_size }
        requires* { specs.allocator.lent_with (heap self-model) p size prefix }
        requires* { specs.allocator.may_free Extra (heap self-model) p size align }
        ensures* {
            specs.allocator.if_ok result-mir λ new. [
                specs.fact (specs.IsSpan new new_size align),
                specs.allocator.lent_with (heap self-model) new new_size prefix,
                specs.allocator.may_free Extra (heap self-model) new new_size align,
            ]
        }
        ensures* {
            specs.allocator.if_err result-mir [
                specs.allocator.lent_with (heap self-model) p size prefix,
                specs.allocator.may_free Extra (heap self-model) p size align,
            ]
        }
    {
        match self.allocate(new_size, align) {
            Ok(new) => {
                let kept = if size < new_size { size } else { new_size };
                unsafe { intrinsics::copy_nonoverlapping(new, p, kept) };
                unsafe { self.deallocate(p, size, align) };
                Ok(new)
            }
            Err(_) => Err(AllocError),
        }
    }
}
