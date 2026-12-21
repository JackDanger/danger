// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&mut` that ends inside an array.

fn unused() -> u8
    ensures { result ≡ 1 }
{
    let (mut a, mut b) = (1u8, 2u8);
    let _all = [&mut a, &mut b];
    a
}

fn written() -> u8
    ensures { result ≡ 9 }
{
    let (mut a, mut b) = (1u8, 2u8);
    let all = [&mut a, &mut b];
    *all[0] = 7;
    a + b
}

fn nested() -> u8
    ensures { result ≡ 1 }
{
    let mut a = 1u8;
    let _all = (true, [[(&mut a, false)]]);
    a
}

fn given<const N: usize>(all: [&mut u8; N])
    ensures { specs.AreUnchanged all }
{
}
