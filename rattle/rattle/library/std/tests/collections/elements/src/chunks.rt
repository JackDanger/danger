// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn count_chunks(items: &[u8]) -> usize
    requires { length items.now < 2 ^ 32 }
    ensures { result ≤ length items.now }
{
    let mut count = 0;
    for _chunk in items.chunks(4) {
        count += 1;
    }
    count
}

fn reverse_each(items: &mut [u8]) {
    for chunk in items.rchunks_mut(4) {
        chunk.reverse();
    }
}

fn short_chunk() -> (usize, usize)
    ensures { result ≡ (1, 1) }
{
    let items = [1u8, 2, 3, 4, 5];
    (items.chunks(2).next_back().unwrap().len(), items.rchunks(2).next_back().unwrap().len())
}

fn last_pair(items: &[u8]) -> &[u8]
    requires { 2 ≤ length items.now }
    ensures { result.now ≡ drop (length items.now - 2) items.now }
{
    items.rchunks(2).next().unwrap()
}

fn clear_remainder(items: &mut [u8; 3])
    requires { items.old ≡ [ 1, 2, 3 ] }
    ensures { items.new ≡ [ 1, 2, 0 ] }
{
    items.chunks_exact_mut(2).into_remainder()[0] = 0;
}

fn clear_front(items: &mut [u8; 3])
    requires { items.old ≡ [ 1, 2, 3 ] }
    ensures { items.new ≡ [ 0, 2, 3 ] }
{
    items.rchunks_exact_mut(2).into_remainder()[0] = 0;
}

fn joined(parts: &[Vec<u8>], pairs: &[[u8; 2]]) -> (Vec<u8>, Vec<u8>, Vec<u8>) {
    (parts.join(&[0, 0][..]), parts.join(&0), pairs.concat())
}

fn trimmed(bytes: &[u8]) -> usize
    ensures { result ≤ length bytes.now }
{
    bytes.trim_ascii().to_ascii_lowercase().len()
}
