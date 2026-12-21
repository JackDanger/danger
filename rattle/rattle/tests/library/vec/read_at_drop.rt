// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Reads<'a>(&'a u8);

impl Drop for Reads<'_> {
    fn drop(&mut self) {
        assert!(*self.0 == 1);
    }
}

fn write_under_an_iterator(byte: &mut u8) {
    let _rest = vec![Reads(&*byte)].into_iter();
    *byte = 0;
}
