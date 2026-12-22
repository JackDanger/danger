// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers, `dyn` and ghost parameters, over core.

pub trait Show {
    ghost shows: { Self → ℕ → Type 0 };

    fn show(&self) -> u8
        ensures { shows self.now result };
}

pub fn show_any(x: &dyn Show) -> u8
    ensures { dyn-Show.shows x.now result }
{
    x.show()
}

/// Two pointers of one type share a contract, whose first argument tells them apart.
pub fn call_both(first: fn(&mut u8, u8) -> u8, second: fn(&mut u8, u8) -> u8, other: fn() -> bool) -> bool
    requires { (arguments : _) → the-fn.pre first arguments × the-fn.pre second arguments }
    ensures { other-fn.post other tt result }
{
    other()
}

pub fn call_boxed<T>(task: Box<dyn FnOnce(&T) -> u8 + Drop + Send>, input: &T) -> u8
    requires { dyn-FnOnce.pre task input }
    ensures { dyn-FnOnce.post task input result }
{
    task(input)
}

/// These have the default contracts.
pub struct Stored<'a> {
    pub callback: fn(&u8) -> u8,
    pub shown: &'a dyn Show,
    pub task: Box<dyn FnOnce(u8) + Drop>,
}

// A supertrait makes each impl below cite a witness that no source declares.
pub trait Callback: FnMut(u8) -> u8 {
    fn name(&self) -> u8
        ensures { Self-FnMut.pre self.now result };
}

impl Callback for fn(u8) -> u8 {
    fn name(&self) -> u8 {
        0
    }
}

pub trait Owned: Drop {
    fn size(&self) -> u8
        ensures { Self-Drop.dropped self.now → result ≡ 0 };
}

impl Owned for Box<dyn Show + Drop> {
    fn size(&self) -> u8 {
        0
    }
}

impl<'a> Owned for (&'a mut u8, [Box<u8>; 2]) {
    fn size(&self) -> u8 {
        0
    }
}

pub fn at_two_types<F: Fn(u8) -> u8 + Fn(bool) -> u8>(f: &F)
    requires { F-Fn-2.pre f.now 0 × F-Fn-3.pre f.now true }
{
}

pub trait Limited {
    ghost limit: { ℕ } = { 10 };
    ghost twice: { ℕ } = { limit + limit };

    fn get(&self) -> u8
        ensures { result < twice };

    fn with_a_ghost(&self)
        ghost count: { ℕ };

    fn lend(&self) -> &u8;
}

/// What is returned has the default contracts.
pub fn returned<'a>(x: &'a u8) -> (&'a dyn Limited, &'a (dyn Show + Limited + Sync), fn(u16) -> u8) {
    loop {}
}

pub fn nested(outer: for<'a> fn(&'a u8, for<'b> fn(&'b u8, &'a u8) -> &'b u8)) {}

/// Bounds below bounds, where their members are the defaults or come from a family.
pub mod below {
    macro_rules! chain {
        ($last:ident) => {
            pub trait $last {}
            impl $last for u8 {}
        };
        ($first:ident $next:ident $($rest:ident)*) => {
            pub trait $first: $next {}
            impl $first for u8 {}
            chain!($next $($rest)*);
        };
    }

    chain!(A0 A1 A2 A3 A4 A5 A6 A7 A8 A9 A10 A11 A12 A13 A14 A15 A16);

    pub fn listed(_it: &dyn A0) {}

    pub trait Taker {
        fn take<T: A0>(&self, it: &T);
    }

    pub fn taking<T: Taker>(_it: &T) {}

    pub trait Maker {
        type Made<T: A0>: A0;
    }

    impl Maker for u8 {
        type Made<T: A0> = T;
    }

    pub fn made<T: Maker>(_it: &T::Made<u8>) {}

    pub trait Limited {
        ghost limit: { ℕ } = { 3 };
    }

    pub trait Doubled: Limited {
        ghost twice: { ℕ } = { Self-Limited.limit + Self-Limited.limit };
    }

    pub trait Open: Doubled {
        ghost chosen: { ℕ };

        fn get(&self) -> u8
            ensures { result ≤ Self-Doubled.twice };
    }

    pub trait AboveOpen: Open {}

    pub fn open(_it: &dyn Open) {}

    pub trait Lending: Doubled {
        type Lent<'a>: A15;
    }

    pub trait AboveLending: Lending {}

    pub fn lending(_it: &dyn for<'a> Lending<Lent<'a> = u8>) {}

    pub trait Source<'a, T: A15, const N: usize>: A15 + Copy {
        type Item: A14;

        fn given(&self, it: &'a T) -> Self::Item;
    }

    pub trait Fixing: Source<'static, u8, 1, Item = u8> {}

    pub trait AtAnyLifetime: for<'a> Source<'a, u8, 1, Item = u8> {}

    pub trait Calling: Fn(&u8) -> u8 {}

    pub trait Reader {
        fn read<T: A15, S: Source<'static, T, 2>, F: Fixing>(&self, source: &S, fixing: &F, it: &T);
    }

    pub fn reading<T: Reader>(_it: &T) {}
}
