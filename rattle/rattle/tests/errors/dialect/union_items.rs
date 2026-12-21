// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

union Empty {}

union Tupled(u8);

#[derive(Debug)]
union Shown {
    a: u8,
}

#[derive(Clone)]
union Cloned {
    a: u8,
}
