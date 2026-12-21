// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn main() {
    let _ = (u128::MAX / 2 + 1).strict_sub_signed(i128::MIN);
}
