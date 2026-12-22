// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 21

macro_rules! table {
    ($($name:ident: $ty:ty = [$($value:literal),* $(,)?] $(+ $extra:expr)?;)+) => {
        $(fn $name() -> $ty { 0 $(+ $value)* $(+ $extra)? })+
    };
}

macro_rules! count {
    () => { 0 };
    ($first:tt $($rest:tt)*) => { 1 + count!($($rest)*) };
}

table! { a: u8 = [1, 2, 3,]; b: i8 = [] + 2 * 2; c: i8 = [-1, 5]; }

fn main() -> u8 {
    a() + (b() + c()) as u8 + count!(a (b c) => [d] 'e "}") + matches!(a(), 1 | 6 if b() > 0) as u8
}
