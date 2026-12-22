// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Patterns for arrays whose lengths are near or past the largest `u32`.

#![dialect(Rust)]

macro_rules! check {
    ($room:expr, $($length:expr),*) => {$({
        let array = unsafe { &mut *($room as *mut [u8; $length]) };
        let [first, second, .., last] = array;
        (*first, *second, *last) = (1, 2, 4);
        let [.., before_last, _] = array;
        *before_last = 3;
        assert!(array[0] == 1 && array[1] == 2 && array[$length - 2] == 3 && array[$length - 1] == 4);

        assert!(match *array {
            [.., 4, _] | [.., 3] => false,
            [a, .., b, 4] if a + 2 == b => true,
            [..] => false,
        });
        let ignores = || {
            let [_, ..] = *array;
        };
        ignores();
    })*};
}

fn main() -> u8 {
    let mut room = Vec::<u8>::zeroed(5 << 30);
    check!(room.as_mut_ptr(), 1 << 25, 1 << 31, (1 << 31) + 1, (1 << 32) - 1, 1 << 32, (1 << 32) + 1, 5 << 30);
    std::mem::forget(room);

    let [(), .., ()] = *Box::new([(); 1 << 62]);
    42
}
