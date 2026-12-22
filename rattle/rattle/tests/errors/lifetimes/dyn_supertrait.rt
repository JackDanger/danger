// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A `dyn`'s supertrait holds for every lifetime that the written trait does.

trait Gives<'a, T> {
    fn give(&self, value: T) -> &'a u8;
}

trait Sub<'a, T, Implying>: Gives<'a, T> {}

impl<'a, 'b: 'a> Gives<'a, &'b u8> for bool {
    fn give(&self, value: &'b u8) -> &'a u8 {
        value
    }
}

impl<'a, 'b: 'a> Sub<'a, &'b u8, &'a &'b u8> for bool {}

fn accepted<'x, 'y>(it: &dyn for<'a> Sub<'a, u8, u8>) -> (&'x u8, &'y u8) {
    (it.give(1), it.give(2))
}

fn takes<T: Copy>(_value: T, _it: &dyn for<'a> Sub<'a, T, &'a T>) {}

fn refused(byte: &u8) {
    takes(byte, &true)
}

trait Other<'c> {}

trait Both<'a>: Gives<'a, u8> + for<'c> Other<'c> {}

fn accepted_beside_a_binder<'x>(it: &dyn for<'a> Both<'a>) -> &'x u8 {
    it.give(1)
}
