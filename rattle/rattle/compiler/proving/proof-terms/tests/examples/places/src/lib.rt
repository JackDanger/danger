// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shared references, type invariants, and `&mut`s inside other values.

fn get(source: &u8) -> u8
    ensures { result ≡ source.now }
{
    *source
}

fn shared_then_read(start: u8) -> u8
    ensures { result ≡ start }
{
    let place = start;
    let reference = &place;
    let direct = place;
    let through = *reference;
    direct
}

struct Pair {
    left: u8,
    right: u8,
}

fn right_of(pair: &Pair) -> &u8
    ensures { result.now ≡ pair.now.right }
{
    &pair.right
}

fn twice_removed(outer: &&Pair) -> u8
    ensures { result ≡ outer.now.now.left }
{
    outer.left
}

fn behind_both(outer: &&mut Pair) -> u8
    ensures { result ≡ outer.now.old.left }
{
    outer.left
}

struct Twins {
    left: u8,
    right: u8,
    ghost same: { left ≡ right },
}

fn set_both(twins: &mut Twins, value: u8)
    ensures { twins.new.left ≡ value }
{
    twins.left = value;
    twins.right = value;
}

fn maybe_set(twins: &mut Twins, is_wanted: bool, value: u8) {
    if is_wanted {
        twins.left = value;
    }
    twins.right = twins.left;
}

fn either_twin(twins: &Twins) -> u8
    ensures { result ≡ twins.now.right }
{
    twins.left
}

fn ignore(both: (&mut u8, u8))
    ensures { both.0.new ≡ both.0.old }
{
}

fn store(both: (&mut u8, u8), value: u8)
    ensures { both.0.new ≡ value }
{
    *both.0 = value;
}
