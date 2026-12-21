// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// To outlive every lifetime is to outlive `'static`.

fn forever<T: Copy>(_value: T)
where
    for<'a> &'a T: Copy + 'a,
{
}

fn borrowed(number: u8) {
    forever(number);
    forever(&number);
}
