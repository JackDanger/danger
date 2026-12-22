// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A method's bound gives a type that its impl's bound left open. So each `name` could be either method.

trait Name {
    fn name(&self) -> u8;
}

struct Own;

impl Own {
    fn name(&self) -> u8 {
        1
    }
}

impl Name for Own {
    fn name(&self) -> u8 {
        2
    }
}

trait Inner {
    type Named: Name;
}

impl Inner for Own {
    type Named = Own;
}

trait Lend {
    type Item<'a>: Name + Inner;
}

struct Holder<T: Lend>(T::Item<'static>, <T::Item<'static> as Inner>::Named);

impl<T: Lend> Holder<T> {
    fn direct(&self) -> u8 where T: for<'a> Lend<Item<'a> = Own> {
        self.0.name()
    }

    fn nested(&self) -> u8 where T: for<'a> Lend<Item<'a> = Own> {
        self.1.name()
    }
}
