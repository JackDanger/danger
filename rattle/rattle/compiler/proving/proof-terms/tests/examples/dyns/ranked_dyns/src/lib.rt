// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn` that is more or less general in its lifetimes than the impl that it is made from.

pub fn as_mut<'a, T: 'a, F: Fn(&T) -> bool + Unconditional + Drop + 'a>(test: F) -> Box<dyn FnMut(&T) -> bool + 'a> {
    Box::new(test)
}

pub fn as_once<F: Fn(&u8) -> &u8 + Unconditional + Drop + 'static>(pick: F) -> Box<dyn FnOnce(&u8) -> &u8> {
    Box::new(pick)
}

pub fn one_of_two<'a, F: Fn(&u8, &u8) + Unconditional + Drop + 'static>(visit: F) -> Box<dyn Fn(&'a u8, &u8) + 'a> {
    Box::new(visit)
}

/// With no `Unconditional`, there is a goal `as_dyn-call_once`.
pub fn by_contract<F: Fn(&u8) + Drop + 'static>(visit: F) -> Box<dyn FnOnce(&u8)>
    requires { (closure : _) (arguments : _) → F-Fn.pre closure arguments }
{
    Box::new(visit)
}

fn at_any(visit: &mut (dyn FnMut(&u8) + Unconditional)) {
    visit(&1)
}

fn at_one<'a>(item: &'a u8, visit: &(dyn Fn(&'a u8) + Unconditional)) {
    visit(item)
}

pub fn a_bound<F: FnMut(&u8) + Unconditional + Send>(mut visit: &mut F) {
    at_any(&mut visit)
}

pub fn a_closure(item: u8) {
    let mut visit = |_: &u8| ();
    at_one(&item, &visit);
    at_any(&mut &mut visit)
}

fn ignore(_: &u8) {}

pub fn a_pointer() {
    let mut visit: fn(&u8) = ignore;
    at_any(&mut &mut visit)
}

pub trait Find<Key> {
    fn find(&self, key: Key) -> &u8;
}

impl<'a> Find<&'a u8> for u8 {
    fn find(&self, _: &'a u8) -> &u8 {
        self
    }
}

pub trait Pick<'a> {
    fn pick(&self, item: &'a u8) -> &'a u8;
}

impl<'a> Pick<'a> for u8 {
    fn pick(&self, item: &'a u8) -> &'a u8 {
        item
    }
}

pub fn written_impls(table: u8) -> u8 {
    let finds: &dyn for<'a> Find<&'a u8> = &table;
    let picks: &dyn for<'a> Pick<'a> = &table;
    *picks.pick(finds.find(&1))
}

pub trait Task {
    fn run(&mut self);
}

pub struct Visiting<F>(F);

impl<F: FnMut(&u8) + Unconditional> Task for Visiting<F> {
    fn run(&mut self) {
        (self.0)(&1)
    }
}

/// It is the impl's own bound that is for all lifetimes.
pub fn inside<F: Fn(&u8) + Unconditional + 'static>(visiting: &mut Visiting<F>) {
    let task: &mut dyn Task = visiting;
    task.run()
}
