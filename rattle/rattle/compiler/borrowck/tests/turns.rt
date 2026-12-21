// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What one `continue` teaches a loop's head reaches every statement of the next turn.

fn eat(_it: Box<u8>) {}

fn refilled_on_each_path(c: bool, mut a: Box<u8>, mut b: Box<u8>) { loop { if c { eat(a); a = Box::new(1); continue; } eat(b); b = Box::new(2); } }
fn bad_moved_before_a_later_use(c: bool, a: Box<u8>) -> u8 { loop { if c { eat(a); continue; } return *a; } }
fn bad_moved_by_the_second(c: bool, d: bool, mut a: Box<u8>, b: Box<u8>) { loop { if c { eat(a); a = Box::new(*b); continue; } if d { eat(b); continue; } } }
fn bad_moved_for_the_outer(c: bool, a: Box<u8>) { 'outer: loop { let _seen = *a; loop { if c { eat(a); continue 'outer; } } } }
fn bad_moved_in_the_inner(c: bool, d: bool, a: Box<u8>) { while c { while d { if *a == 0 { continue; } } if d { eat(a); } } }
fn bad_moved_after_the_loop(c: bool, d: bool, a: Box<u8>) { loop { if c { break; } if d { eat(a); continue; } } eat(a); }
fn bad_assigned_by_two(c: bool) { let x: u8; loop { if c { x = 1; continue; } x = 2; break; } }
