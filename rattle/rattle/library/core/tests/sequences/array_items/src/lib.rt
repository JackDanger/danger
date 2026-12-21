// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Callers that rely on what an array's `into_iter`, `each_ref` and `each_mut` promise.
#![total]

pub fn ends(items: [u8; 3]) -> (Option<u8>, Option<u8>, usize)
    ensures { (a b c : ℕ) → items ≡ [ a, b, c ] → result ≡ (Some a, Some c, 1) }
{
    let mut rest = items.into_iter();
    (rest.next(), rest.next_back(), rest.len())
}

pub fn first<T: Drop>(items: [T; 1]) -> T
    ensures { items ≡ [ result ] }
{
    items.into_iter().next().unwrap()
}

pub fn second(items: &[u8; 2]) -> u8
    requires { items.now ≡ [ 1, 2 ] }
    ensures { result ≡ 2 }
{
    *items.each_ref()[1]
}

pub fn cleared(items: &mut [u8; 2])
    requires { items.old ≡ [ 1, 2 ] }
    ensures { items.new ≡ [ 2, 0 ] }
{
    let [first, second] = items.each_mut();
    *first = *second;
    *second = 0;
}
