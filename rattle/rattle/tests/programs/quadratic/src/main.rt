// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two fixed equations. It reads nothing, so it is proved to end. `solve` takes any coefficients.

use roots::{exponent, root, root_or_nan};

#[total]
fn main() -> u8
    ensures { result ≡ 3 }
{
    let no_root = root_or_nan(1.0, 0.0, 1.0);
    if exponent(no_root) != 2047 {
        return 0;
    }

    match root(1.0, -5.0, 6.0) {
        Some(x) => x as u8,
        None => 0,
    }
}
