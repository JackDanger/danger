// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// Each has more nested references than the checker relates one by one.
type Deep<'a, 'b> = &'a &'a &'a &'a &'a &'a &'a &'a &'a &'a &'a &'a &'b u8;

trait Gives<'b> { fn give(self) -> &'b u8; }
impl<'a, 'b> Gives<'b> for Deep<'a, 'b> { fn give(self) -> &'b u8 { ************self } }
trait Keeps { fn keep<'c>(self) -> &'c u8 where Self: 'c; }
impl<'a, 'b> Keeps for Deep<'a, 'b> { fn keep<'c>(self) -> &'c u8 where Self: 'c { ************self } }

fn chained(x: &u8) -> u8 {
    let g = || *x;
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    g()
}
fn given<'a, 'b>(x: Deep<'a, 'b>) -> &'b u8 { x.give() }
fn shortened<'a, 'b>(x: Deep<'a, 'b>) -> &'a u8 { x.keep() }

fn bad_write(mut x: u8) -> u8 {
    let g = || x;
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    let g = || g();
    x = 1;
    g()
}
fn bad_given<'a, 'b>(x: Deep<'a, 'b>) -> &'static u8 { x.give() }
fn bad_kept<'a, 'b>(x: Deep<'a, 'b>) -> &'b u8 { x.keep() }

// The parts of a stored witness repeat at each level.
fn reversed<'a>(x: &'a [u8]) -> impl DoubleEndedIterator<Item = &'a u8> + 'a { x.iter().rev().rev().rev().rev().rev().rev().rev().rev().rev().rev().rev().rev() }
fn bad_reversed<'a, 'b>(x: &'a [u8], y: &'b [u8]) -> impl DoubleEndedIterator<Item = &'a u8> {
    x.iter().rev().rev().chain(y.iter().rev().rev()).rev().rev()
}
