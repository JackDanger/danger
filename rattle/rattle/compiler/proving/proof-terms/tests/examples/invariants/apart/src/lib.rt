// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Branches and loops while a value with an invariant has lost a field for good.

use core::marker::Model;

#[derive(Drop)]
enum Parcel {
    Full { content: Box<u8>, stamps: u8, ghost is_paid: { 0 < stamps } },
    Pair { left: Box<u8>, right: Box<u8> },
    Empty,
}

fn unpack(parcel: Parcel) -> u8 {
    let spare = match parcel {
        Parcel::Full { content, stamps } => {
            drop(content);
            stamps - 1
        }
        Parcel::Pair { left, .. } => *left,
        Parcel::Empty => 0,
    };
    spare / 2
}

#[derive(Drop)]
struct Letter {
    page: Box<u8>,
    stamps: u8,
    ghost is_paid: { 0 < stamps },
}

impl Model for Letter {
    ghost Value = { ℕ };
    ghost Letter = { λ page _. page };
}

fn read_if(letter: Letter, is_wanted: bool) -> u8 {
    if is_wanted {
        drop(letter.page);
    }
    letter.stamps
}

fn peel(mut letter: Letter) -> Box<u8> {
    let page = letter.page;
    while letter.stamps > 0 {
        letter.stamps -= 1;
    }
    page
}
