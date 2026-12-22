// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `prove!`

fn average(a: u8, b: u8) -> u8 {
    let (left, right) = (a / 2, b / 2);
    prove! { left + right < 256 };
    left + right
}

fn through_borrows() {
    let mut pair = (0u8, 0u8);
    let first = &mut pair.0;
    *first = 1;
    prove! { pair ≡ (1, 0) };
}

fn same<T>(value: T) -> T {
    let moved = value;
    prove! { (other : T) → other ≡ args.value → other ≡ moved };
    moved
}

fn below(n: u8)
    ghost limit: { ℕ }
    requires { n < limit }
{
    if n == 7 {
        prove! { 7 < limit };
    }
}

fn in_a_closure() -> u8 {
    let same = |n: u8| {
        prove! { n ≡ n };
        n
    };
    same(1)
}

pub struct Chain {
    pub next: Option<&'static Chain>,
}

// The claim sees a `Chain` only as a whole.
pub fn beside_a_chain(chain: &Chain, n: u8) -> bool {
    let next = &chain.next;
    prove! { n ≡ args.n };
    next.is_some()
}
