// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures that need their lifetimes to be the same, or to be `'static`.

use core::mem;

fn keep(name: &'static u8) {}

fn forever(name: &'static u8) {
    let later = move || keep(name);
    later()
}

fn swap<T>(left: &mut Option<T>, right: &mut Option<T>) -> Option<T> {
    mem::replace(left, right.take())
}

fn alike<'a>(left: &mut Option<&'a u8>, right: &mut Option<&'a u8>) {
    let mut exchange = || swap(left, right);
    exchange();
}

fn nested<'a, 'b>(slot: &mut Option<&'a &'b u8>, name: &'a &'b u8) {
    let mut store = || mem::replace(slot, Some(name));
    store();
}

fn annotated<'a, 'b: 'a>(name: &'b u8) -> &'a u8 {
    let shorten = |it: &'b u8| -> &'a u8 { it };
    shorten(name)
}

struct Scope<'a>(&'a mut &'a u8);

fn scope<'a, Body: FnOnce(&Scope<'a>) + Drop>(body: Body) {}

fn defer<'a, Task: Drop + 'a>(scope: &Scope<'a>, task: Task) {}

fn only_its_type_has<'a, Task: Drop + 'a>(task: Task) {
    scope(move |it| defer(it, task))
}

fn copied_pointer<'a>(pointer: fn(&'a u8)) {
    let copy = pointer;
}
