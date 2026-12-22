// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn same<T>(x: T) -> T { x }

// Each reference has to be outlived by all that is behind it.

fn through<'a, 'b, 'c>(x: &'a &'b &'c u8) -> &'a u8 { **same(x) }
fn bad_behind_two<'a, 'c>(x: &'c u8, _: &'a u8) { let _y: Option<&'a &'_ &'c u8> = None; same(x); }
fn bad_type_behind_two<'a, T>(_: &'a u8) { let _y: Option<&'a &'_ T> = None; }
fn bad_loan_behind_two<'a>(out: &mut &'a u8) { let x = 1; let y = &x; let z = &y; *out = **same(&z); }

// These have enough lifetimes for the searches to share their work.

fn chain<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i>(x: &'a &'b &'c &'d &'e &'f &'g &'h &'i u8) -> &'a u8 { ********same(x) }
fn bad_chain<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i>(x: &'a &'b &'c &'d &'e &'f &'g &'h u8, _: &'i u8) -> &'i u8 { *******same(x) }
fn bad_reversed<'a, 'b, 'c, 'd, 'e, 'f, 'g, 'h, 'i>(x: &'a &'b &'c &'d &'e &'f &'g &'h &'i u8) -> &'c &'c &'d &'e &'f &'g &'h &'i u8 { *same(x) }

fn closures(a: u8) -> u8 { let g = || a; let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); g() }
fn write_after_closures(mut a: u8) -> u8 { let g = || a; let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); g(); a = 1; a }
fn bad_write_before_call(mut a: u8) -> u8 { let g = || a; let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); a = 1; g() }
fn bad_write_to_last(a: u8, mut b: u8) -> u8 { let g = || a; let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g() + b; b = 1; g() }

// Showing a `for<..>` bound makes the walk run again, with every flow.

fn lend<F: Fn(&u8) -> &u8>(f: F) -> u8 { *f(&1) }
fn closures_and_bound(a: u8) -> u8 { let g = || a; let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); let g = || g(); g() + lend(|x| x) }
