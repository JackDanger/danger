// Modified by Anthropic, 2026-12-14

//! A slice's bytes as elements of another type, with no contract yet. A program that reaches this gets no
//! verdict.

use crate::slice::{MutSlice, RefSlice, empty, empty_mut, from_raw_parts, from_raw_parts_mut};

impl<'a, T> RefSlice<'a, T> {
    /// The longest run of whole, aligned `U`s, between the elements before it and those after it.
    #[inline]
    pub unsafe fn align_to<U>(self) -> (&'a [T], &'a [U], &'a [T]) {
        let Some(Run { start, end, count }) = aligned_run::<T, U>(self) else {
            return (self, empty(), empty())
        };
        let middle = unsafe { from_raw_parts(self.as_ptr().add(start).cast(), count) };
        (self.split_at(start).0, middle, self.split_at(end).1)
    }
}

impl<'a, T> MutSlice<'a, T> {
    #[inline]
    pub unsafe fn align_to_mut<U>(self) -> (&'a mut [T], &'a mut [U], &'a mut [T]) {
        let Some(Run { start, end, count }) = aligned_run::<T, U>(self) else {
            return (self, empty_mut(), empty_mut())
        };
        let (front, after) = self.split_at_mut(end);
        let (before, middle) = front.split_at_mut(start);
        (
            before,
            unsafe { from_raw_parts_mut(middle.as_mut_ptr().cast(), count) },
            after,
        )
    }
}

/// The elements from `start` to `end` take as many bytes as `count` of the other type.
#[derive(Drop)]
struct Run {
    start: usize,
    end: usize,
    count: usize,
}

#[inline]
fn aligned_run<T, U>(elements: &[T]) -> Option<Run> {
    let start = elements.as_ptr().align_offset(align_of::<U>());
    if size_of::<T>() == 0 || size_of::<U>() == 0 || start > elements.len() {
        return None;
    }

    let common = greatest_divisor(size_of::<U>(), size_of::<T>());
    let (old_per_block, new_per_block) = (size_of::<U>() / common, size_of::<T>() / common);
    let blocks = (elements.len() - start) / old_per_block;
    Some(Run {
        start,
        end: start + blocks * old_per_block,
        count: blocks * new_per_block,
    })
}

#[inline]
fn greatest_divisor(mut one: usize, mut other: usize) -> usize {
    while one % other != 0 {
        (one, other) = (other, one % other);
    }
    other
}
