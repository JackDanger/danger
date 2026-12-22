// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Vec::zeroed` gives zeros whatever was freed before, and an ordinary vector.

use std::alloc::allocate_zeroed;
use std::vec::Zeroable;

#[derive(Clone, Copy)]
enum Link {
    End,
    Row(u32),
}

#[derive(Drop)]
struct Tables {
    links: [Link; 1000],
    len: usize,
}

impl Zeroable for Tables {
    fn zeroed() -> Tables {
        Tables {
            links: [Link::End; 1000],
            len: 0,
        }
    }

    fn zeroed_vec(len: usize) -> Vec<Tables> {
        unsafe { Vec::from_parts(allocate_zeroed(len), len, len) }
    }
}

fn are_zeros(len: usize) -> bool {
    let mut words = Vec::<u64>::zeroed(len);
    let were_zeros = words.len() == len && words.iter().all(|word| *word == 0);
    words.fill(!0);
    words.push(1);
    were_zeros && words.len() == len + 1 && words[len] == 1
}

fn main() -> u8 {
    // The heap keeps blocks of up to 16,384 words.
    for len in [0, 1, 100, 16384, 16385, 20000, 20000, 100, 1] {
        drop(vec![!0u64; len]);
        assert!(are_zeros(len));
    }

    assert_eq!(Vec::<u8>::zeroed(3), vec![0; 3]);
    assert_eq!(Vec::<u16>::zeroed(3), vec![0; 3]);
    assert_eq!(Vec::<bool>::zeroed(3), vec![false; 3]);

    let mut tables = Vec::<Tables>::zeroed(1);
    let tables = &mut tables[0];
    tables.links[998] = Link::Row(7);
    assert!(tables.len == 0 && matches!(tables.links[999], Link::End));
    0
}
