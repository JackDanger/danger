// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types that nest 100 deep. The law of each level names the levels inside it once.

#[derive(Drop)]
pub struct W<T>(pub T);

type Ten<T> = W<W<W<W<W<W<W<W<W<W<T>>>>>>>>>>;

type Hundred<T> = Ten<Ten<Ten<Ten<Ten<Ten<Ten<Ten<Ten<Ten<T>>>>>>>>>>;

pub fn of_a_byte(_x: &Hundred<u8>) -> u8
    ensures { result ≡ 1 }
{
    1
}

pub fn of_a_reference<'a>(_x: &Hundred<&'a u8>) -> u8
    ensures { result ≡ 1 }
{
    1
}
