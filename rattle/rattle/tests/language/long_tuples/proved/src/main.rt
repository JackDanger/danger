// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proofs are generated for tuples and closures of any length.

type Boxes = (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, Box<u8>, u8, Box<u8>);

fn drops_seven(seven: (u8, u8, u8, u8, u8, u8, Box<u8>)) {}

/// The last of `fields` is the tuple of those after the sixteenth.
fn near_end(all: Boxes) -> u8
    ensures { result ≡ all.fields.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1 }
{
    let copy = all.clone();
    copy.17
}

fn ends_in_pair(all: (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, (u8, u8))) -> u8
    ensures { result ≡ all.fields.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.0 }
{
    all.16.0
}

fn is_before(last: u8) -> bool
    requires { last ≡ 18 }
    ensures { result ≡ true }
{
    (0u8, 1u8, 2u8, 3u8, 4u8, 5u8, 6u8, 7u8, 8u8, 9u8, 10u8, 11u8, 12u8, 13u8, 14u8, 15u8, 16u8, 17u8) < (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, last)
}

fn main() -> u8
    ensures { result ≡ 33 }
{
    drops_seven((0, 1, 2, 3, 4, 5, Box::new(6)));
    let all = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, Box::new(16), 17, Box::new(18));
    let add = |a0: u8, a1: u8, a2: u8, a3: u8, a4: u8, a5: u8, a6: u8, a7: u8, a8: u8, a9: u8, a10: u8, a11: u8, a12: u8, a13: u8, a14: u8, a15: u8, x: u8, y: u8, z: u8| -> u8
        requires { x + z < 256 }
        ensures { result ≡ x + z }
    {
        x + z
    };
    let captures = || -> u8
        ensures { result ≡ all-17.now }
    {
        all.17
    };
    let by_spec = |b0: u8, b1: u8, b2: u8, b3: u8, b4: u8, b5: u8, b6: u8, b7: u8, b8: u8, b9: u8, b10: u8, b11: u8, b12: u8, b13: u8, b14: u8, b15: u8, last: u8| -> u8
        spec {
            λ run.
                partial (λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _. any_effects) (λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _. ⊤) run
                  (λ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ last result. result ≡ last)
        }
    {
        last
    };
    let (seventeen, sixteen) = (captures(), ends_in_pair((0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, (16, 0))));
    let again = by_spec(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, near_end(all));
    add(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, sixteen, seventeen, again)
}
