// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Prints a digit at each drop. Don't regenerate `expected.txt` with the compiler that it tests.

use std::io;

struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) { say(self.0) }
}

fn print(byte: u8) { let _ = io::write(1, &[byte]); }

fn say(digit: u8) { print(48 | digit); }

#[derive(Drop)]
struct Pair(Loud, Loud);

#[derive(Drop)]
enum One { Both(Loud, Loud) }

#[derive(Drop)]
enum Either { Only(Loud), Both(Loud, Loud) }

impl Loud {
    fn get(&self) -> u8 { self.0 }

    fn set(&mut self, digit: u8) { self.0 = digit; }

    fn none(&self) -> Option<u8> { None }
}

fn eat<T: Drop>(_value: T) {}

fn three(Pair(_x, _): Pair, _: Loud, _y: Loud) {}

fn one_variant(flag: bool) { let a = One::Both(Loud(1), Loud(2)); if flag { let One::Both(x, _) = a; eat(x); } let One::Both(_, y) = a; eat(y); say(5); }

fn guard(flag: bool) { let a = Either::Both(Loud(1), Loud(2)); match a { Either::Both(x, _) if flag && x.0 == 1 => say(3), Either::Both(_, _y) => say(4), _ => {} } say(5); }

fn captured_field(_flag: bool) { let pair = Pair(Loud(1), Loud(2)); { let _closure = move || say(pair.1.get()); } say(5); }

fn uncalled_closure(flag: bool) { let a = Loud(1); let closure = || eat(a); if flag { closure(); } say(5); }

fn if_let_temporary(_flag: bool) { if let Some(_) = Loud(1).none() {} else { say(5); } }

fn let_else_temporary(flag: bool) { let Either::Both(ref _x, _) = (if flag { Either::Both(Loud(1), Loud(2)) } else { Either::Only(Loud(3)) }) else { return say(4); }; say(5); }

fn tail_temporary(_flag: bool) { say({ let _a = Loud(1); Loud(2).get() }); }

fn exit_between_operands(flag: bool) { eat(Pair(Loud(1), if flag { return say(5) } else { Loud(2) })); }

fn parameters(_flag: bool) { three(Pair(Loud(1), Loud(2)), Loud(3), Loud(4)); }

fn moved_in_loop(flag: bool) { let mut a = Loud(1); let mut again = flag; while again { eat(a); a = Loud(2); again = false; } say(5); }

fn two_phases(flag: bool) { let (mut a, mut b) = (Loud(1), Loud(2)); a.set(a.get() | 4); let mut lent = &mut a; lent.set({ if flag { lent = &mut b; } 7 }); say(lent.get()); match &mut b { Loud(digit) if *digit == 2 => *digit = 3, _ => {} } }

fn operands_go_first(flag: bool) { Pair(Loud(1), Pair(Pair(Loud(2), Loud(3)).0, if flag { return } else { Loud(4) }).0); }

fn exit_before_call(flag: bool) { let a = Loud(1); let once = |_b: Loud| eat(a); let _c = Loud(3); once(if flag { return say(5) } else { Loud(2) }); }

fn mention_is_no_capture(_flag: bool) { let (a, b) = (Pair(Loud(1), Loud(2)), Loud(3)); let _closure = move || { let _ = a.1; eat(b); eat(a.0); }; }

fn captured_by_later_arm(flag: bool) { let (a, b) = (Loud(1), Loud(2)); let _closure = || match a { _ if flag => eat(b), _whole => {} }; }

fn guards_variables_go_first(flag: bool) { match Loud(1) { _a if let Some(_b) = Some(Loud(2)) && flag => say(3), _ => {} } }

fn captured_after_target(_flag: bool) { let (mut digit, mut room) = (1u8, 0u8); let slot = &raw mut room as *mut _; unsafe { *{ digit = 2; slot } = move || say(digit); } say(room); }

fn two(_a: Loud, _b: u8) {}

fn exit_from_arm(flag: bool) { match flag { true => two(Loud(1), Loud(2).get() | if flag { return } else { 0 }), false => {} } }

fn exit_from_closure(flag: bool) { let closure = || two(Loud(1), Loud(2).get() | if flag { return } else { 0 }); closure(); }

// The struct is the module's second `closure`, and must not take the second closure's path.
mod namesakes { pub fn closure() {} pub struct closure { pub digit: u8 } }
fn namesakes(_flag: bool) { let (a, b) = (|| 1u8, || 2u8); let namesakes::closure { digit } = namesakes::closure { digit: 4 }; say(a() | b() | digit); }

struct Changed(u8);
impl Copy for Changed {}
impl Clone for Changed { fn clone(&self) -> Changed { Changed(9) } }

#[derive(Clone, Copy)]
struct Untyped<'a, const N: usize>(Changed, &'a [u8; N]);
#[derive(Clone, Copy)]
struct Typed<T>(Changed, T);

fn clone_copies(flag: bool) { say(Untyped(Changed(1), &[0]).clone().0.0); say(Typed(Changed(1), flag).clone().0.0); }

trait Base { fn digit(&self) -> u8; }
trait Middle: Base {}
trait Top: Middle { type Other: Base; }
impl Base for bool { fn digit(&self) -> u8 { 1 } }
impl Base for u8 { fn digit(&self) -> u8 { 2 } }
impl Middle for bool {}
impl Top for bool { type Other = u8; }

fn own_supertrait(flag: bool) { let top: &dyn Top<Other = u8> = &flag; say(top.digit()); }

// What it returns is linear, though the type that it hides is `Copy`.
trait Spent { fn spend(self) -> u8; }
impl Spent for u8 { fn spend(self) -> u8 { self } }
fn hidden(digit: u8) -> impl Spent { digit }

fn hidden_copy(_flag: bool) { say(hidden(3).spend()); }

fn reads_once(flag: bool) {
    let mut n = 0u8;
    let raw = &raw mut n;
    say(match n { 0 if { unsafe { *raw = 1 }; flag } => 1, 1 => 2, _ => 3 });
}

trait Put { fn put(&mut self, digit: u8); }
impl Put for u8 { fn put(&mut self, digit: u8) { *self = digit; } }

fn receiver_in_element(_flag: bool) {
    let (mut first, mut second) = (1u8, 2u8);
    let mut all = [&mut first];
    all[0].put({ all[0] = &mut second; 9 });
    say(first); say(second);
}

struct Writes(*mut u8, bool);
impl Drop for Writes { fn drop(&mut self) { unsafe { *self.0 = 1 } } }

fn drop_in_guard(flag: bool) {
    let mut n = 0u8;
    let named = &mut n;
    let raw = named as *mut u8;
    say(match n { 0 if Writes(raw, flag).1 => 1, 1 => 2, _ => 3 });
}

fn address(it: &u8) -> *const u8 { it }

fn constant_lasts(_flag: bool) {
    let raw = address(&7);
    address(&9);
    say(unsafe { *raw });
}

fn read_first(pin digit: u8, flag: bool) -> u8 { (digit, if flag { digit = 5; }).0 }

fn pinned_operand(flag: bool) { say(read_first(1, flag)); }

fn both_ways(case: fn(bool)) { case(true); print(32); case(false); print(10); }

fn main() -> u8 { both_ways(one_variant); both_ways(guard); both_ways(captured_field); both_ways(uncalled_closure); both_ways(if_let_temporary); both_ways(let_else_temporary); both_ways(tail_temporary); both_ways(exit_between_operands); both_ways(parameters); both_ways(moved_in_loop); both_ways(two_phases); both_ways(operands_go_first); both_ways(exit_before_call);
    both_ways(mention_is_no_capture);
    both_ways(captured_by_later_arm);
    both_ways(guards_variables_go_first);
    both_ways(captured_after_target);
    both_ways(exit_from_arm);
    both_ways(exit_from_closure);
    both_ways(namesakes);
    both_ways(clone_copies);
    both_ways(own_supertrait);
    both_ways(hidden_copy);
    both_ways(reads_once);
    both_ways(receiver_in_element);
    both_ways(drop_in_guard);
    both_ways(constant_lasts);
    both_ways(pinned_operand); 0 }
