// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Many` holds more types than are laid out at once. Its layout was once found in `last`'s body but
//! not in its header, so the two sides of the call disagreed on how to pass it.

use core::ptr;

struct L<T>(T);
struct R<T>(T);
struct S0<T>(T);
struct S1<T>(S0<L<T>>, S0<R<T>>);
struct S2<T>(S1<L<T>>, S1<R<T>>);
struct S3<T>(S2<L<T>>, S2<R<T>>);
struct S4<T>(S3<L<T>>, S3<R<T>>);
struct S5<T>(S4<L<T>>, S4<R<T>>);
struct S6<T>(S5<L<T>>, S5<R<T>>);
struct S7<T>(S6<L<T>>, S6<R<T>>);
struct S8<T>(S7<L<T>>, S7<R<T>>);
struct S9<T>(S8<L<T>>, S8<R<T>>);
struct S10<T>(S9<L<T>>, S9<R<T>>);
struct S11<T>(S10<L<T>>, S10<R<T>>);
struct S12<T>(S11<L<T>>, S11<R<T>>);
struct S13<T>(S12<L<T>>, S12<R<T>>);
struct S14<T>(S13<L<T>>, S13<R<T>>);

struct Many(S14<()>, S13<((), ())>, u8);

fn last<T>(_tag: &T, many: Many, out: *mut u8) {
    unsafe { ptr::write(out.cast::<L<Many>>(), L(many)) };
}

fn main() -> u8 {
    let (mut from, mut to) = (7u8, 0u8);
    let L(many) = unsafe { ptr::read((&raw mut from).cast::<L<Many>>()) };
    last(&0u8, many, &raw mut to);
    to
}
