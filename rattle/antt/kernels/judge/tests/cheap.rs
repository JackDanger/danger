// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sessions and doors as hosts open them. Worth running under `ulimit -v` too.

use antt_judge::Kernel;

/// Whether Type 0 and Type 0 are one type, within 1 MiB.
const FRAME: [u8; 15] = [99, 0x80, 0x80, 0x40, 5, 1, 4, 0, 0, 0, 0, 0, 1, 0, 0];

#[test]
fn many_sessions_are_open_at_once() {
    let mut answer = Vec::new();
    let open = Vec::from_iter((0..200).map(|_| Kernel::open()));
    for kernel in &open {
        answer.clear();
        assert!(kernel.connect().exchange(&FRAME, 0, &mut answer));
        assert_eq!(answer[0], 0);
    }
}

#[test]
fn sessions_and_doors_in_turn_use_nothing_up() {
    let mut answer = Vec::new();
    for _ in 0..1000 {
        let kernel = Kernel::open();
        for _ in 0..20 {
            answer.clear();
            assert!(kernel.connect().exchange(&FRAME, 0, &mut answer));
            assert_eq!(answer[0], 0);
        }
    }
}
