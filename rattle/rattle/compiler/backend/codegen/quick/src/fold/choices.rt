// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A chain of `Select`s that turns a word into a number, as an enum's tag into its variant.
//!
//! The chain is checked once, and the builder keeps the test for each number.

ghost {
  from Rattle.flat.specs.Choices use
    AreAscending, IsBelow, IsChain, IsTestFor, IsTestOf, IsTestOfOwn, Owns, Picks, op_in
};
ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed, ValueExists };
ghost { from Rattle.flat_ir.types use Kind };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };

use crate::builder::{Builder, Link};
use crate::fold;
use flat_ir::*;

/// More than any number that a chain picks.
const ABOVE_ALL: u64 = 1 << 32;

/// The test that holds just when the chain gives `wanted`.
pub fn test_for(b: &Builder, chain: Value, wanted: u64) -> Option<Value>
    requires { IsIndexed b.now }
    ensures meaning { IfSome result (IsTestFor b.now.ops chain wanted) }
    ensures exists { IfSome result (ValueExists b.now) }
{
    let link = b.links.find(place_of(b, chain, wanted))?;
    if link.chain == chain && link.number as u64 == wanted {
        Some(link.test)
    } else {
        None
    }
}

fn place_of(b: &Builder, chain: Value, wanted: u64) -> u32 {
    let (mut low, mut high) = (0, b.links.len());
    while low < high {
        let middle = low + (high - low) / 2;
        let link = b.links.item(middle);
        if link.chain < chain || link.chain == chain && link.number as u64 > wanted {
            low = middle + 1;
        } else {
            high = middle;
        }
    }
    low
}

/// Keeps the tests of a chain whose numbers descend, and whose keys all differ.
pub fn note(b: &mut Builder, chain: Value)
    requires { IsIndexed b.old × ValueExists b.old chain }
    ensures keeps { b.new ≡ record b.old { links = b.new.links } }
    ensures exists { IsIndexed b.new }
{
    if b.at(chain).kind != Kind::Select {
        return;
    }
    let (keys, end) = keys_of(b, chain);
    let Some(last) = number(b, end) else {
        return;
    };
    if ascend(&keys) && is_chain(b, &keys, chain, last) {
        add_links(b, &keys, chain, last);
    }
}

/// Each key with its number, in order, and where the chain ends.
fn keys_of(b: &Builder, mut link: Value) -> (Vec<(u64, u64)>, Value)
    requires { IsIndexed b.now × ValueExists b.now link }
    ensures { ValueExists b.now result.1 }
{
    let mut keys = Vec::new();
    while let Some(bits) = picked(b, link) {
        let op = b.at(link);
        if let Some(key) = key_of(b, op.c) {
            keys.push((key, bits));
        }
        link = op.b;
    }
    keys.sort_unstable();
    (keys, link)
}

fn ascend(keys: &[(u64, u64)]) -> bool
    ensures { IsTrue result → AreAscending keys.now (length keys.now) }
{
    for index in 1..keys.len() {
        let (early, late) = (pair_at(keys, index - 1), pair_at(keys, index));
        if early.0 >= late.0 {
            return false;
        }
    }
    true
}

fn is_chain(b: &Builder, keys: &[(u64, u64)], chain: Value, last: u64) -> bool
    requires {
        IsIndexed b.now × ValueExists b.now chain × ((op_in b.now.ops chain).kind ≡ Kind.Select)
    }
    ensures {
        IsTrue result → IsChain b.now.ops keys.now (op_in b.now.ops chain).c last chain (2 ^ 32)
    }
{
    let first = b.at(chain).c;
    let (mut link, mut above) = (chain, ABOVE_ALL);
    while let Some(bits) = picked(b, link) {
        let op = b.at(link);
        if bits >= above || bits == last || !is_own_test(b, keys, first, op.c, bits) {
            return false;
        }
        (link, above) = (op.b, bits);
    }
    match number(b, link) {
        Some(bits) => bits == last,
        None => false,
    }
}

fn is_own_test(b: &Builder, keys: &[(u64, u64)], first: Value, test: Value, bits: u64) -> bool
    requires { IsIndexed b.now × ValueExists b.now first × ValueExists b.now test }
    ensures { IsTrue result → IsTestOfOwn b.now.ops keys.now first test bits }
{
    let Some(key) = key_of(b, test) else {
        return false;
    };
    let (own, model) = (b.at(test), b.at(first));
    own.a == model.a && own.width == model.width && owns(keys, key, bits)
}

fn owns(keys: &[(u64, u64)], key: u64, bits: u64) -> bool
    ensures { IsTrue result → Owns keys.now key bits }
{
    let index = keys.partition_point(|it| it.0 < key);
    if index >= keys.len() {
        return false;
    }
    let found = pair_at(keys, index);
    found.0 == key && found.1 == bits
}

fn pair_at(keys: &[(u64, u64)], index: usize) -> (u64, u64)
    requires { index < length keys.now }
    ensures { slice_get keys.now index ≡ Some result }
{
    keys[index]
}

fn add_links(b: &mut Builder, keys: &[(u64, u64)], chain: Value, last: u64)
    requires exist { IsIndexed b.old × ValueExists b.old chain }
    requires keys { AreAscending keys.now (length keys.now) }
    requires chain { IsChain b.old.ops keys.now (op_in b.old.ops chain).c last chain (2 ^ 32) }
    ensures keeps { b.new ≡ record b.old { links = b.new.links } }
    ensures exists { IsIndexed b.new }
{
    let mut link = chain;
    while let Some(bits) = picked(b, link) {
        let op = b.at(link);
        b.links.push(Link {
            chain,
            number: low(bits),
            test: op.c,
        });
        link = op.b;
    }
}

/// The constant that a link picks if its test holds. The next link comes before it.
#[inline(always)]
fn picked(b: &Builder, link: Value) -> Option<u64>
    requires { IsIndexed b.now × ValueExists b.now link }
    ensures { IfSome result (Picks b.now.ops link) }
{
    let op = b.at(link);
    if op.kind != Kind::Select || op.x != 0 || op.b >= link {
        return None;
    }
    number(b, op.a)
}

#[inline(always)]
fn number(b: &Builder, value: Value) -> Option<u64>
    requires { IsIndexed b.now × ValueExists b.now value }
    ensures { IfSome result (IsBelow b.now.ops (2 ^ 32) value) }
{
    match fold::bits(b, value) {
        Some(bits) if bits <= mask(4) => Some(bits),
        _ => None,
    }
}

#[inline(always)]
fn key_of(b: &Builder, test: Value) -> Option<u64>
    requires { IsIndexed b.now × ValueExists b.now test }
    ensures { IfSome result (IsTestOf b.now.ops test) }
{
    let op = b.at(test);
    if op.kind != Kind::Compare || op.x != EQUAL || op.b == ANY {
        return None;
    }
    match fold::bits(b, op.b) {
        Some(key) if key <= mask(op.width) => Some(key),
        _ => None,
    }
}
