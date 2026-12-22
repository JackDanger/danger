// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= 60 01 99 61 03 02 99 04 05 99 07 99 06 99 09 99 10 11 12 13 99 returns 0

mod support;
use core::mem::ManuallyDrop;
use support::*;

enum Two { Neither, Both(L, L) }

impl Drop for Two {
    fn drop(&mut self) {
        let Two::Both(first, second) = self else { return };
        say(61);
        core::mem::swap(first, second);
    }
}

struct Fields<X>(X, L);

impl<X: Drop> Drop for Fields<X> {
    fn drop(&mut self);
}

fn end<X: Drop>(it: X) {
    drop(it);
    say(99);
}

fn main() -> u8 {
    end(G(L(1), 0));
    end([Two::Neither, Two::Both(L(2), L(3))]);
    end(Fields(L(4), L(5)));
    let Fields(first, second) = Fields(L(6), L(7));
    end(second);
    end(first);
    end((ManuallyDrop::new(L(8)), ManuallyDrop::into_inner(ManuallyDrop::new(L(9)))));
    end(([L(10), L(11)], Box::new((L(12), L(13))), &mut 0u8, 0u8));
    0
}
