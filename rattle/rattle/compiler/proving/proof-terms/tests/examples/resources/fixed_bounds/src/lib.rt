// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Passing a bound that holds at only one lifetime, to a callee with IO or starred clauses.

// IO

fn next_line<'a, I: Iterator<Item = &'a str>>(lines: &mut I) -> Option<&'a str>
    ensures io { io.new ≡ io.old }
{
    lines.next()
}

pub fn second_line<'a, I: Iterator<Item = &'a str>>(lines: &mut I) -> Option<&'a str>
    ensures io { io.new ≡ io.old }
{
    next_line(lines)?;
    next_line(lines)
}

fn keep<'a, T: 'a>(it: &'a mut T) -> &'a mut T
    always io { ⊤ }
{
    it
}

pub fn outliving<'a, T: 'a>(it: &'a mut T) -> &'a mut T
    always io { ⊤ }
{
    keep(it)
}

// An opened `dyn`'s bounds hold only for its lifetime, which here is a local borrow.

pub trait Count {
    fn count(&self);

    final fn quietly(&self)
        ensures io { io.new ≡ io.old }
    {
        self.count()
    }
}

impl Count for &u8 {
    fn count(&self) {}
}

pub fn of_a_local()
    ensures io { io.new ≡ io.old }
{
    let number = 1u8;
    let it: &dyn Count = &&number;
    it.quietly();
}

// Starred clauses

fn spend<'a, I: Iterator<Item = &'a str>>(_lines: &I)
    requires* { specs.ftrue }
{}

pub fn starred<'a, I: Iterator<Item = &'a str>>(lines: &I) {
    spend(lines)
}
