// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The one loop that moves elements out of an array and into another. The rest is safe code over it.

use crate::intrinsics::{self, MaybeUninit};

/// Like a closure, but its state is passed by value, so the loop's proof needs no borrow.
pub(crate) trait Step<level l, T, U> logic l {
    ghost is_ready: { Self → T → Type l } = { λ _ _. Unit {l} };
    ghost gives: { Self → T → U → (after : Self) → Type l } = { λ _ _ _ _. Unit {l} };

    fn step(self, item: T) -> (U, Self)
        requires { is_ready self item }
        ensures { gives self item result.0 result.1 };
}

/// It forgets the last state.
#[inline]
pub(crate) fn step_through<T, U, const N: usize, S: Step<T, U>>(
    items: [T; N],
    mut state: S,
) -> [U; N]
    requires { specs.array.MayStep S-Step.is_ready S-Step.gives state items }
    ensures { specs.array.Steps S-Step.gives state items result }
{
    unsafe {
        let mut before: MaybeUninit<[T; N]> = intrinsics::uninit();
        let mut after: MaybeUninit<[U; N]> = intrinsics::uninit();

        let all_items: *mut [T; N] = intrinsics::retype(&raw mut before);
        let all_results: *const [U; N] = intrinsics::retype(&raw mut after);
        intrinsics::store(all_items, items);

        let item_size = intrinsics::size_of::<T>();
        let result_size = intrinsics::size_of::<U>();

        let mut source: *const T = intrinsics::retype(all_items);
        let mut target: *mut U = intrinsics::retype(all_results);
        let mut count = N;
        while count != 0 {
            let (result, next) = state.step(intrinsics::load(source));
            intrinsics::store(target, result);

            state = next;
            source = intrinsics::with_addr(source, intrinsics::addr(source) + item_size);
            target = intrinsics::with_addr(target, intrinsics::addr(target) + result_size);
            count -= 1;
        }

        intrinsics::forget(state);
        intrinsics::load(all_results)
    }
}
