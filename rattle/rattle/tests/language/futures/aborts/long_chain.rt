// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! These 70 futures each hold the next, which nests deeper than the default limit.

macro_rules! chain {
    ($last:ident) => {
        async fn $last<T: Drop>(value: T) {}
    };
    ($first:ident $second:ident $($rest:ident)*) => {
        async fn $first<T: Drop>(value: T) {
            $second(value).await
        }
        chain!($second $($rest)*);
    };
}

chain!(
    f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
    f20 f21 f22 f23 f24 f25 f26 f27 f28 f29 f30 f31 f32 f33 f34 f35 f36 f37 f38 f39
    f40 f41 f42 f43 f44 f45 f46 f47 f48 f49 f50 f51 f52 f53 f54 f55 f56 f57 f58 f59
    f60 f61 f62 f63 f64 f65 f66 f67 f68 f69
);

fn start<T: Drop>(value: T) {
    drop(f0(value));
}

fn main() -> u8 {
    start(1u8);
    0
}
