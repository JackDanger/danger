// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A pinned slice's elements can't be moved, and only pinned elements make one.

#![dialect(Rust)]

use core::mem::swap;

struct Fixed(u8);

impl !Unpin for Fixed {}

fn keep(_: &pin mut [Fixed]) {}

fn lent(all: &pin mut [Fixed]) -> &mut [Fixed] {
    &mut *all
}

fn by_a_method(all: &pin mut [Fixed]) {
    all.swap(0, all.len() - 1);
}

fn by_an_index(all: &pin mut [Fixed], other: &mut Fixed) {
    swap(&mut all[0], other);
}

fn by_a_range(all: &pin mut [Fixed], other: &mut Fixed) {
    swap(&mut all[1..][0], other);
}

fn by_a_pattern(mut rows: [&pin mut [Fixed]; 1]) {
    if let [ref mut first, ref mut second] = *rows[0] {
        swap(first, second);
    }
}

fn in_a_closure(all: &pin mut [Fixed]) {
    (move || all.reverse())();
}

fn with_its_array(mut all: [Fixed; 2]) -> [Fixed; 2] {
    keep(&pin mut all);
    all
}

fn never_pinned(all: &mut [Fixed]) {
    keep(&pin mut *all);
}

fn behind_a_pinned_list(all: &pin mut Vec<Fixed>) {
    keep(all);
}

struct Last;

impl core::ops::Index<Last> for &mut [Fixed] {
    type Output = u8;

    fn index(&self, _: Last) -> &u8 {
        &0
    }
}

impl core::ops::IndexMut<Last> for &mut [Fixed] {
    fn index_mut(&mut self, _: Last) -> &mut u8 {
        self.reverse();
        &mut self[0].0
    }
}

fn by_an_operator(mut all: &pin mut [Fixed]) {
    (*all)[Last] = 1;
}
