// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn rotated() -> [u8; 3]
    ensures { result ≡ [ 3, 1, 2 ] }
{
    let mut items = [1, 2, 3];
    items.rotate_left(1);
    items.rotate_right(2);
    items
}

fn overwritten(items: &mut [u8; 2], others: &mut [u8; 2])
    ensures { (items.new ≡ specs.replicate 2 7) × (others.new ≡ [ 1, 2 ]) }
{
    items.copy_from_slice(&[1, 2]);
    others.fill(7);
    items.swap_with_slice(others);
}

fn spread_first(items: &mut [u8; 3])
    requires { items.old ≡ [ 1, 2, 3 ] }
    ensures { items.new ≡ [ 0, 1, 3 ] }
{
    let (first, rest) = items.split_first_mut().unwrap();
    rest[0] = *first;
    *first = 0;
}

fn inside() -> usize
    ensures { result ≡ 1 }
{
    [1u8, 2, 3].strip_prefix(&[1]).unwrap().strip_suffix(&[3]).unwrap().len()
}

fn second_chunk(items: &[u8]) -> &[u8]
    requires { 2 < length items.now }
    ensures { result.now ≡ take 2 (drop 2 items.now) }
{
    let mut chunks = items.chunks(2);
    chunks.next();
    chunks.next().unwrap()
}

fn last_window(items: &[u8]) -> &[u8]
    requires { 2 ≤ length items.now }
    ensures { result.now ≡ drop (length items.now - 2) items.now }
{
    items.windows(2).next_back().unwrap()
}

fn reverse_first_chunk(items: &mut [u8; 3])
    requires { items.old ≡ [ 1, 2, 3 ] }
    ensures { items.new ≡ [ 2, 1, 3 ] }
{
    items.chunks_mut(2).next().unwrap().reverse();
}

fn is_rising(low: u8, high: u8) -> bool
    requires { high < low }
    ensures { result ≡ false }
{
    [low, high].is_sorted()
}
