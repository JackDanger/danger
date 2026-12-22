// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types with no parameters whose fields take more steps at once than there are registers.

#![dialect(Rust)]

struct Numbered<const N: usize>(usize);

struct Cons<A, B>(A, B);

async fn send<T>(_message: T) {}

macro_rules! list_type {
    () => { () };
    ($first:literal $($rest:literal)*) => { Cons<Vec<Numbered<$first>>, list_type!($($rest)*)> };
}

macro_rules! list {
    () => { () };
    ($first:literal $($rest:literal)*) => { Cons(vec![Numbered($first)], list!($($rest)*)) };
}

macro_rules! items {
    ($($n:literal)*) => {
        struct Plain {
            tuple: ($(Numbered<$n>,)*),
            list: list_type!($($n)*),
        }

        fn plain() -> Plain {
            Plain { tuple: ($(Numbered($n),)*), list: list!($($n)*) }
        }

        /// All that it awaits shares one field.
        async fn send_all() {
            $(
                send(Numbered::<$n>(0)).await;
                send(Some(Numbered::<$n>(0))).await;
                send([Numbered::<$n>(0)]).await;
                send((Numbered::<$n>(0),)).await;
                send(Cons(Numbered::<$n>(0), ())).await;
            )*
        }
    };
}

items!(
    0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24
    25 26 27 28 29 30 31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49
    50 51 52 53 54 55 56 57 58 59 60 61 62 63 64 65 66 67 68 69 70 71 72 73 74
    75 76 77 78 79 80 81 82 83 84 85 86 87 88 89 90 91 92 93 94 95 96 97 98 99
);

/// The runtime finds these offsets, so it has to build the fields' types.
#[inline(never)]
fn read<T>(both: &Cons<T, Plain>) -> [usize; 4] {
    [
        both.1.tuple.0.0,
        both.1.tuple.57.0,
        both.1.tuple.99.0,
        both.1.list.1.1.1.0[0].0,
    ]
}

fn main() {
    let _future = send_all();
    assert_eq!(read(&Cons(1u8, plain())), [0, 57, 99, 3]);
    assert_eq!(read(&Cons([1u64; 3], plain())), [0, 57, 99, 3]);
}
