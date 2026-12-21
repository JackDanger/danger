// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Owes<level l> logic l {}

trait Plain {}

struct Byte(u8);

impl<level l> Owes for Byte logic l {}

impl<level l, T: Owes> Owes<l> for (T,) {}

impl<level l> Plain<l> for Byte {}

type Alias<level l> logic l = Byte;

trait Holds {
    type Item<level m>;
}

struct At<level m>;

impl Copy for At<1> {}

impl Clone for At<1> {
    fn clone(&self) -> Self {
        *self
    }
}

unsafe impl<level m> Send for At<m> where m >= 1 {}

struct Inner<level l> logic l;

impl<level l> Plain for Inner logic l {}

unsafe impl<level a, level b> Sync for At<b> {}

fn main() -> u8 {
    0
}
