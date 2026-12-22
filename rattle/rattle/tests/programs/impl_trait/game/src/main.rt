// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use cards::{always, any_suit, count_in, left_score, worth};

/// The sum fits, by the contracts.
fn main() -> u8 {
    let zero = always(0);
    let _holds_a_closure = move || {
        let _kept = zero;
    };
    left_score(&worth(1), &worth(255)) + (count_in(&any_suit()) - 5)
}
