// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The chains by which a term is found again.

ghost { from Rattle.lower.specs.Internal.Erasures.Interning use chain_for, ends_of };
ghost { from RattleLemmas.Quantifiers use All };

use mir::TermIndex;
use types::Head;

const FEWEST_CHAINS: usize = 8;

/// Makes about one for each entry of a table, which has about one term.
pub(super) fn start_chains(chains: &mut Vec<Option<u32>>, entries: u32)
    ensures some { 0 < length chains.new }
    ensures empty { All (λ row. row ≡ None) chains.new }
{
    let mut count = FEWEST_CHAINS;
    while count < entries as usize {
        count *= 2;
    }
    chains.clear();
    for _ in 0..count {
        chains.push(None);
    }
}

#[inline(always)]
pub(super) fn chain_for(form: Head, arguments: &[TermIndex], count: usize) -> usize
    requires { 0 < count }
    ensures value { result ≡ chain_for count form arguments.now }
    ensures inside { result < count }
{
    let key = ends_of(arguments) + form.fingerprint() as u64 * 0x1_0000;
    (key.wrapping_mul(0xf386_cf2d_b513_89a1) / 0x1_0000_0000) as usize & (count - 1)
}

/// The first and the last argument as one number.
#[inline(always)]
fn ends_of(arguments: &[TermIndex]) -> u64
    ensures value { result ≡ ends_of arguments.now }
    ensures small { result < 0x8000_0000_0000_0000 }
{
    match arguments.last() {
        Some(last) => arguments[0] as u64 * 0x4000_0000 + *last as u64,
        None => 0,
    }
}
