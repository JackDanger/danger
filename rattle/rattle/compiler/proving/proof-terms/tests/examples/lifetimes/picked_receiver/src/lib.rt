// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `&'a self` gives `Self: 'a`, even if `'a` is in one of the method's bounds.

trait Sink<'a> {
    fn put(&mut self, byte: &'a u8);
}

trait Emit {
    fn emit<'a, S: Sink<'a>>(&'a self, sink: &mut S);
}

impl Emit for &u8 {
    fn emit<'a, S: Sink<'a>>(&'a self, sink: &mut S) {
        sink.put(*self)
    }
}

fn pass<'a, T: Emit, S: Sink<'a>>(it: &'a T, sink: &mut S) {
    it.emit(sink)
}

struct Wrapper<T>(T);

impl<T: Emit> Emit for Wrapper<T> {
    fn emit<'a, S: Sink<'a>>(&'a self, sink: &mut S) {
        pass(&self.0, sink)
    }
}

fn by_an_impl<'a, S: Sink<'a>>(it: &'a Wrapper<&u8>, sink: &mut S) {
    pass(it, sink)
}

// A closure can ignore only its own lifetimes, and not the one that `emit` picks.
fn in_a_closure<'a, T: Emit, S: Sink<'a>>(it: &'a T, sink: &mut S) {
    let mut emit = || it.emit(sink);
    emit()
}

// An associated type's `'x` isn't one that a method picks.
trait Read<'x> {
    fn get<'a>(&'a self) -> &'a u8
    where
        'x: 'a;

    fn send<'a, S: Sink<'a>>(&'x self, sink: &mut S) -> &'x u8;
}

trait Lend {
    type Item<'x>: Read<'x>;
}

fn by_a_family<'x, L: Lend>(item: &L::Item<'x>) -> u8 {
    *item.get()
}
