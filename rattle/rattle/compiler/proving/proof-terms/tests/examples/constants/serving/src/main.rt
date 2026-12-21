// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What goals know of a constant or a static that holds a struct of one integer.

use core::num::NonZero;
use ports::{BACK, Blocks, ECHO, FIVE, HUGE, NONE, Port, STEPS};
use std::sync::Mutex;

const SAME: [NonZero<u32>; 4] = [FIVE; 4];
const WEB: Port = Port::new(NonZero::new(80).unwrap());
static BACKS: &[Option<NonZero<i8>>] = &[BACK, None];

struct Pool {
    size: NonZero<u8>,
    latest: Mutex<(Option<NonZero<usize>>, NonZero<isize>, NonZero<i128>)>,
}

static POOL: Pool = Pool {
    size: NonZero::new(9).unwrap(),
    latest: Mutex::new((
        Some(NonZero::<usize>::MAX),
        NonZero::<isize>::MIN,
        NonZero::<i128>::MIN,
    )),
};

fn constants() {
    let (five, huge, none, _web) = (SAME[3].get(), HUGE.get(), NONE.is_none(), WEB);
    prove! { (five ≡ 5) × (huge ≡ 0x10000000000000000000000000) × (none ≡ true) };

    let is_back = matches!(BACK, Some(it) if it.get() == -3);
    prove! { is_back ≡ true };
}

fn statics() {
    let (step, count, is_before) = (STEPS[1].get(), BACKS.len(), ECHO.offset.get() == -4);
    prove! { (step ≡ 8) × (count ≡ 2) × (is_before ≡ true) };
}

fn bounds() {
    let (least, most) = (NonZero::<u64>::MIN.get(), NonZero::<u8>::MAX.get());
    prove! { (least ≡ 1) × (most ≡ 255) };

    let is_least = NonZero::<i16>::MIN.get() == i16::MIN;
    prove! { is_least ≡ true };
}

fn size<T: Blocks>() -> u32
    ensures { result ≡ T-Blocks.SIZE }
{
    T::SIZE.get()
}

fn main() -> u8
    ensures { result ≡ 10 }
{
    constants();
    statics();
    bounds();

    let block = size::<Port>();
    prove! { block ≡ 16 };

    POOL.size.get() + NonZero::<u8>::MIN.get()
}
