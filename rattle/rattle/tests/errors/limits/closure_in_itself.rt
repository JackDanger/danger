// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn directly() {
    let mut slot = None;
    slot = Some(move || {
        let _held = slot;
    });
}

fn through_another() {
    let mut first = None;
    let second = move || {
        let _held = first;
    };
    first = Some(move || {
        let _held = second;
    });
}
