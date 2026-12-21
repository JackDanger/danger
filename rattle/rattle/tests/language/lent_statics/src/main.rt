// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statics that lend a `&mut [u8]` as a `&[u8]`. Computing the third loads them at their own types.

static LENT: &[u8] = {
    let whole: &mut [u8] = unsafe { &mut *(4096 as *mut [u8; 2]) };
    whole
};

static IN_PAIR: (u8, &[u8]) = {
    let whole: &mut [u8] = unsafe { &mut *(4096 as *mut [u8; 3]) };
    (1, whole)
};

static LENGTHS: usize = LENT.len() * 10 + IN_PAIR.1.len();

fn main() -> u8 {
    LENGTHS as u8
}
