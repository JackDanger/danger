// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[thread_local]
static COUNT: u8 = 0;

fn read(it: &u8) -> u8 { *it }
fn keep(_it: &'static u8) {}

fn lends() -> u8 { let it = unsafe { &COUNT }; read(it) }
fn points() -> *const u8 { unsafe { &raw const COUNT } }
fn bad_returned<'a>() -> &'a u8 { unsafe { &COUNT } }
fn bad_kept() { keep(unsafe { &COUNT }) }
fn bad_stored(out: &mut &u8) { *out = unsafe { &COUNT }; }
