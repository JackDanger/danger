// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A function may return what a bound lends, by the `T: 'a` that its signature implies.

pub mod by_a_binding;
mod counted;
mod guards;
mod holders;
mod meets;
pub mod lasting;
mod narrowed;
mod results;
pub mod stated;
mod unvarying;
pub mod within_types;
mod written;

use core::marker::Unconditional;

pub trait Named {
    fn name(&self) -> &u8;
}

impl<T: Named> Named for &T {
    fn name(&self) -> &u8 {
        (**self).name()
    }
}

trait Titled: Named {
    fn title(&self) -> &u8 {
        self.name()
    }
}

trait Graph {
    type Node: Named;

    fn root(&self) -> &Self::Node;
}

#[derive(Clone, Copy)]
struct Pet<'a> {
    name: &'a u8,
}

impl Named for Pet<'_> {
    fn name(&self) -> &u8 {
        self.name
    }
}

impl Titled for Pet<'_> {}

fn of_an_option<T: Named>(it: Option<&T>) -> Option<&u8> {
    Some(it?.name())
}

fn in_a_closure<T: Named>(all: &[T]) -> Vec<&u8> {
    all.iter().map(|it| it.name()).collect()
}

fn of_a_capture<T: Named>(it: &T, flag: Option<bool>) -> Option<&u8> {
    flag.map(|_| it.name())
}

fn into_a_vector<'a, T: Named>(all: &'a [T], names: &mut Vec<&'a u8>) {
    for it in all {
        names.push(it.name());
    }
}

fn after_a_const<const N: usize, T: Named>(it: &(T, [u8; N])) -> &u8 {
    it.0.name()
}

fn of_an_associated_type<G: Graph>(graph: &G) -> &u8 {
    graph.root().name()
}

fn of_pets<'a>(all: &'a [Pet<'_>]) -> Vec<&'a u8> {
    in_a_closure(all)
}

fn elsewhere<F: FnOnce() -> u8 + Unconditional + Send>(work: F) -> u8 {
    work()
}

fn in_a_sent_closure<T: Named + Drop + Send>(it: T) -> u8 {
    elsewhere(move || *it.name())
}

async fn later<T: Named>(it: &T) -> &u8 {
    it.name()
}

async fn awaited<T: Named>(it: &T) -> u8 {
    *later(it).await
}
