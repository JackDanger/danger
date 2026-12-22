// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A fold, a count or a search over a slice is a function of its list.

fn mix(hash: u64, byte: u8) -> u64
    ensures { result ≡ specs.mix hash byte }
{
    (hash ^ byte as u64).wrapping_mul(0x100_0000_01b3)
}

pub fn hash(start: u64, name: &[u8]) -> u64
    ensures { result ≡ specs.foldl specs.mix start name.now }
{
    name.iter().fold(start, |hash, byte| mix(hash, *byte))
}

pub fn hash_all(names: &[&[u8]]) -> u64
    ensures { result ≡ specs.foldl (λ id name. specs.foldl specs.mix id name.now) 7 names.now }
{
    names.iter().fold(7, |id, name| hash(id, *name))
}

pub fn lines(text: &[u8]) -> usize
    ensures { result ≡ 1 + specs.count_by specs.is_newline text.now }
{
    1 + text.iter().filter(|byte| **byte == b'\n').count()
}

pub fn characters(text: &[u8]) -> usize
    ensures count { result ≡ specs.count_by specs.is_char_start text.now }
    ensures fits { result ≤ length text.now }
{
    text.iter().filter(|byte| **byte < 0x80 || **byte >= 0xc0).count()
}

pub fn last_line_len(text: &[u8]) -> usize
    ensures len { result ≡ specs.suffix_length (λ byte. not (specs.is_newline byte)) text.now }
    ensures fits { result ≤ length text.now }
{
    text.iter().rev().take_while(|byte| **byte != b'\n').count()
}

pub fn all_have_values(values: &[Result<u32, u8>]) -> bool
    ensures { result ≡ specs.all specs.is_ok values.now }
{
    values.iter().all(|value| value.is_ok())
}

#[derive(Clone, Copy)]
pub struct Pointer {
    pub offset: u64,
    pub addend: u64,
}

impl Pointer {
    fn offset(&self) -> u64
        ensures { result ≡ self.now.offset }
    {
        self.offset
    }
}

pub fn is_well_formed(is_data: bool, size: u64, pointers: &[Pointer]) -> bool
    ensures {
        (result ≡ true)
        ↔ ((is_data ≡ true) × specs.All (λ it. (it.offset + 8 ≤ size) × (it.addend ≤ 4096)) pointers.now)
    }
{
    if !is_data {
        return false;
    }

    let size = size as u128;
    pointers.iter().all(|it| it.offset() as u128 + 8 <= size && it.addend <= 4096)
}

pub fn has(wanted: u8, bytes: &[u8]) -> bool
    ensures { result ≡ specs.any (eqb wanted) bytes.now }
{
    bytes.iter().any(|it| wanted == *it)
}

pub fn has_at_some(wanted: u8, bytes: &[u8]) -> bool
    ensures { (result ≡ true) ↔ specs.Any (λ it. it ≡ wanted) bytes.now }
{
    bytes.iter().any(move |it| -> bool ensures { result ≡ eqb wanted it.now } { wanted == *it })
}

pub fn first_large(bytes: &[u8]) -> Option<&u8>
    ensures { specs.option_map (λ it. it.now) result ≡ specs.find (λ it. ltb 9 it) bytes.now }
{
    bytes.iter().find(|it| **it > 9)
}

pub fn last_large(bytes: &[u8]) -> Option<u8>
    ensures { elim result [ Some it ↦ 9 < it | None ↦ specs.All (λ it. it ≤ 9) (specs.reverse bytes.now) ] }
{
    bytes.iter().rev().copied().find(|it| *it > 9)
}

pub fn place(wanted: u8, bytes: &[u8]) -> Option<usize>
    ensures {
        elim result [
          | Some i ↦ (i < length bytes.now) × (specs.get_or bytes.now i 0 ≡ wanted)
          | None ↦ specs.All (λ it. it ≢ wanted) bytes.now
        ]
    }
{
    bytes.iter().position(|it| *it == wanted)
}

pub fn are_below(low: &[u8], high: &[u8]) -> bool
    ensures { result ≡ specs.all (λ it. ltb it.0 it.1) (specs.zip low.now high.now) }
{
    low.iter().zip(high).all(|(a, b)| *a < *b)
}

pub fn zeros_in_window(bytes: &[u8]) -> usize
    ensures { result ≡ specs.count_by (eqb 0) (take 4 (drop 2 bytes.now)) }
{
    bytes.iter().skip(2).take(4).filter(|it| 0 == **it).count()
}

pub fn xor_of_halves(bytes: &[u8]) -> u8
    ensures { result ≡ specs.foldl specs.bit_xor 0 (specs.map (λ it. it / 2) bytes.now) }
{
    bytes.iter().map(|it| *it / 2).fold(0, |all, it| all ^ it)
}

pub fn sum(numbers: &[u32]) -> u32
    requires { specs.foldl (λ a b. a + b) 0 numbers.now < 2 ^ 32 }
    ensures { result ≡ specs.foldl (λ a b. a + b) 0 numbers.now }
{
    numbers.iter().fold(0, |sum, it| sum + *it)
}

pub fn point_to_zeros(indices: &[usize], bytes: &[u8]) -> bool
    requires { specs.All (λ it. it < length bytes.now) indices.now }
{
    indices.iter().all(|it| bytes[*it] == 0)
}

pub fn either_has_zero(front: &[u8], back: &[u8]) -> bool
    ensures { result ≡ specs.any (eqb 0) (front.now ++ back.now) }
{
    front.iter().chain(back).any(|it| 0 == *it)
}

pub fn are_their_indices(numbers: &[usize]) -> bool
    ensures {
        result ≡ specs.all (λ it. eqb it.0 it.1) (specs.zip (specs.count_from 0 (length numbers.now)) numbers.now)
    }
{
    numbers.iter().enumerate().all(|(i, it)| i == *it)
}

pub fn has_half(start: u8, end: u8, half: u8) -> bool
    ensures { result ≡ specs.any (λ it. eqb (it / 2) half) (specs.count_from start (end - start)) }
{
    (start..end).any(|it| it / 2 == half)
}

pub fn zero_in(bytes: &mut [u8]) -> Option<&mut u8>
    ensures { specs.option_map (λ it. it.old) result ≡ specs.find (eqb 0) bytes.old }
{
    bytes.iter_mut().find(|it| 0 == **it)
}

pub fn last_even_is_small(bytes: &[u8]) -> bool
    ensures { result ≡ specs.all (λ it. ltb it 10) (specs.kept (λ it. eqb (it % 2) 0) (specs.reverse bytes.now)) }
{
    bytes.iter().filter(|it| **it % 2 == 0).rev().all(|it| *it < 10)
}
