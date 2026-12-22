// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! References, joins and loops, over scalars only.

fn set(target: &mut u8, value: u8)
    ensures { target.new ≡ value }
{
    *target = value;
}

fn swap(left: &mut u8, right: &mut u8)
    ensures first { left.new ≡ right.old }
    ensures second { right.new ≡ left.old }
{
    let kept = *left;
    *left = *right;
    *right = kept;
}

fn through_a_local(start: u8, value: u8) -> u8
    ensures { result ≡ value }
{
    let mut place = start;
    let reference = &mut place;
    *reference = value;
    place
}

fn pick<'a>(is_left: bool, left: &'a mut u8, right: &'a mut u8) -> &'a mut u8
    ensures { result.old ≡ cond is_left left.old right.old }
{
    if is_left { left } else { right }
}

fn clear_one(is_left: bool, start: u8) -> u8
    ensures { result ≡ cond is_left 0 start }
{
    let mut left = start;
    let mut right = start;
    let chosen = if is_left { &mut left } else { &mut right };
    *chosen = 0;
    left
}

fn redirect<'a, 'b>(outer: &'a mut &'b mut u8, other: &'b mut u8) -> &'a mut u8
    ensures written { outer.old.new ≡ 1 }
    ensures found { result.old ≡ other.old }
{
    let earlier = &mut **outer;
    *outer = other;
    *earlier = 1;
    &mut **outer
}

fn out_of_order(start: u8) -> u8
    ensures { result ≡ 2 }
{
    let mut first = start;
    let mut second = start;
    let one = &mut first;
    let two = &mut second;
    set(one, 2);
    let seen = first;
    set(two, seen);
    second
}

#[total]
fn drain(count: &mut u8)
    ensures { count.new ≡ 0 }
{
    while *count > 0 {
        *count -= 1;
    }
}

fn alternate(turns: u8) -> u8 {
    let mut left = 0;
    let mut right = 0;
    let mut current = &mut left;
    let mut turn = 0;
    while turn < turns {
        *current = turn;
        if turn == 3 {
            current = &mut right;
        }
        turn += 1;
    }
    left
}

/// A variable has the same entry whether or not it is ever borrowed.
fn borrowed_later(start: u8) -> u8
    requires { start < 9 }
    ensures { result ≡ start + 1 }
{
    let next = start + 1;
    let seen = &next;
    *seen
}
