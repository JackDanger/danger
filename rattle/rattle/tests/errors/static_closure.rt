// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A closure's body is a function, so it needn't be constant.
static UNCALLED: u8 = {
    let _same = |x: u8| x;
    3
};

static CALLED: u8 = (|| 3u8)();
