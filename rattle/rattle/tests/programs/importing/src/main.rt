// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Claims that go through imports which give their module terms.

#![total]

ghost { use Rattle.importing.specs.Room 50 as fifty };

struct Shelf<const N: u8>;

impl<const N: u8> Shelf<N> {
    ghost { from Rattle.importing.specs.Room N use capacity, left };

    fn spare(used: u8) -> u8
        requires { used ≤ capacity }
        ensures { result ≡ left used }
    {
        N - used
    }
}

fn main() -> u8
    ensures { result ≡ fifty.left 8 }
{
    Shelf::<50>::spare(8)
}
