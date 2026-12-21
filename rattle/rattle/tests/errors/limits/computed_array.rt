// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

const fn zeros() -> [u8; 1 << 29] {
    [0; 1 << 29]
}

const fn marked() -> [u8; 1 << 29] {
    let mut all = zeros();
    all[0] = 1;
    all
}

static ZEROS: [u8; 1 << 29] = zeros();
static MARKED: [u8; 1 << 29] = marked();
