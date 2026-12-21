// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

#[derive(Drop)]
struct Two { a: Box<u8>, b: Box<u8> }

struct Linear(u8);

fn eat(_it: Box<u8>) {}

fn assigned_on_each_path(c: bool) -> u8 { let x; if c { x = 1; } else { x = 2; } x }
fn bad_assigned_on_one(c: bool) -> u8 { let x: u8; if c { x = 1; } x }
fn bad_assigned_each_turn(c: bool) { let x: u8; while c { x = 1; } }

fn other_field(t: Two) { eat(t.a); eat(t.b); }
fn refilled(mut t: Two) -> Two { eat(t.a); t.a = Box::new(1); t }
fn bad_whole_after_part(t: Two) -> Two { eat(t.a); t }
fn bad_part_after_whole(mut t: Two) { let _u = t; t.a = Box::new(1); }
fn bad_moved_each_turn(c: bool, b: Box<u8>) { while c { eat(b); } }
fn bad_matched_again(o: Option<Box<u8>>) { if let Some(b) = o { eat(b); } if let None = o {} }
fn bad_moved_while_lent(b: Box<u8>) -> u8 { let r = &*b; eat(b); *r }

fn linear_moved(it: Linear) -> Linear { it }
fn bad_linear_lost<T>(_it: T) {}
fn bad_linear_lost_on_one_path(c: bool, it: Linear) -> Option<Linear> { if c { Some(it) } else { None } }
fn bad_linear_overwritten<T>(mut it: T, other: T) -> T { it = other; it }

fn bound_in_each_arm(e: &mut u8, c: bool) { match &mut *e { a if c => *a = 1, b => *b = 2 } }
fn bad_bound_twice(e: &mut u8) { let a @ b = &mut *e; *a = 1; *b = 2; }
fn bad_slice_bound_twice(e: &mut [u8]) { let a @ b = &mut *e; a[0] = 1; b[0] = 2; }

struct Kept(Box<u8>);
impl Drop for Kept { fn drop(&mut self); }
fn bad_unpacked_on_another_path(k: Kept, c: bool) -> Box<u8> { if c { let Kept(b) = k; b } else { k.0 } }
