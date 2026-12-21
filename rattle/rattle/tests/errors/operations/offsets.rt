// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::mem::offset_of;

struct Inner {
    byte: u8,
}

struct Outer {
    boxed: Box<Inner>,
    lent: &'static Inner,
    inner: Inner,
}

mod hidden {
    pub struct Hidden {
        private: u8,
    }
}

enum Choice {
    One { field: u8 },
}

fn main() {
    offset_of!(Outer, boxed.byte);
    offset_of!(Outer, lent.byte);
    offset_of!(Box<Inner>, byte);
    offset_of!(Outer, inner.missing);
    offset_of!(hidden::Hidden, private);
    offset_of!(Choice, field);
}

struct Waiting {
    future: std::future::Ready<(u8,)>,
}

async fn waits() {
    offset_of!(Waiting, future.await.0);
}
