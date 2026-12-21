// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::sync::Mutex;

fn bounded<'a: 'b, 'b>(x: &'a u8) -> &'b u8 { x }
fn peek<'near, 'far>(window: Option<Window<'near, 'far>>, spare: &'far u16) -> &'near u16 { match window { Some(Window(all)) if all.len() > 0 => all[0], _ => spare } }
fn bad_unbounded<'a, 'b>(x: &'a u8) -> &'b u8 { x }
fn bad_window_outlasts_spare<'s>(spare: &'s u16) -> &'static u16 { peek(None, spare) }
fn bad_invariant<'a: 'b, 'b, 'q>(m: &'q Mutex<&'a u8>) -> &'q Mutex<&'b u8> { m }
fn bad_written() { let x = 1; let _r: &'static u8 = &x; }

fn forever<T: 'static>(it: T) -> T { it }
fn generic_forever<T: 'static>(it: T) -> T { forever(it) }
fn bad_generic_forever<T>(it: T) -> T { forever(it) }

trait Make { type Made; fn make(&self) -> Self::Made; }

impl<'a> Make for &'a u8 {
    type Made = &'a u8;
    fn make(&self) -> &'a u8 { *self }
}

fn made<M: Make>(maker: &M) -> M::Made { maker.make() }
fn made_forever<M: Make + 'static>(maker: &M) -> M::Made { forever(maker.make()) }
fn bad_made_forever<M: Make>(maker: &M) -> M::Made { forever(maker.make()) }
fn through_associated_type<'a>(x: &'a u8) -> &'a u8 { made(&x) }
fn bad_through_associated_type<'a>(x: &'a u8) -> &'static u8 { made(&x) }

trait Lasting { fn get(&self) -> &'static u8; }

impl Lasting for &'static u8 {
    fn get(&self) -> &'static u8 { *self }
}

fn lasting<T: Lasting>(it: &T) -> &'static u8 { it.get() }
fn bad_impl_for_static(x: &u8) -> &'static u8 { lasting(&x) }

trait Pick { fn pick<'a, 'b>(x: &'a u8, y: &'b u8) -> &'a u8; fn bad_pick<'a, 'b>(x: &'a u8, y: &'b u8) -> &'a u8; }

impl Pick for u8 {
    fn pick<'y, 'x>(x: &'x u8, _y: &'y u8) -> &'x u8 { x }
    fn bad_pick<'a>(_x: &'a u8, y: &'a u8) -> &'a u8 { y }
}

fn same(x: &u8) -> &u8 { x }
fn only_static(x: &'static u8) -> &'static u8 { x }
fn pointer() -> fn(&u8) -> &u8 { same }
fn bad_pointer() -> fn(&u8) -> &u8 { only_static }
fn bad_through_pointer(f: fn(&u8) -> &u8) -> &'static u8 { let x = 1; f(&x) }

// The pointer's type hides the bound that `peek` assumes.
#[derive(Clone, Copy)] struct Window<'near, 'far>(&'near [&'far u16]);
fn bad_pointer_widens_window<'s>(spare: &'s u16) -> &'static u16 { let wide: for<'far> fn(Option<Window<'static, 'static>>, &'far u16) -> &'static u16 = peek; wide(None, spare) }
fn pointer_ties_window<'w, 's>(window: Window<'w, 's>, spare: &'s u16) -> &'w u16 { let tied: for<'near, 'far> fn(Option<Window<'near, 'far>>, &'far u16) -> &'near u16 = peek; tied(Some(window), spare) }
fn pointer_takes_longer<'s>(spare: &'s u16) -> &'s u16 { let wide: for<'far> fn(Option<Window<'static, 'static>>, &'far u16) -> &'far u16 = peek; wide(None, spare) }

async fn output_from_a_parameter<T>(x: &T) -> Option<&T> { Some(x) }
async fn bad_assumes_its_output<'a>(x: &'a u8) -> (&'static u8, Option<&'static &'a u8>) { (x, None) }

fn inner<'a, 'b>(x: &'b &'a u8, _y: &'a u8) -> &'b u8 { *x }
fn pointer_shows_implied() -> for<'a, 'b> fn(&'b &'a u8, &'a u8) -> &'b u8 { inner }
fn pointer_with_a_free_lifetime<'a>() { let _f: for<'b> fn(&'b &'a u8, &'a u8) -> &'b u8 = inner; }
fn bad_pointer_shows_the_reverse() -> for<'a, 'b> fn(&'a &'b u8, &'a u8) -> &'b u8 { inner }
