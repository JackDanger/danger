// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn uses_a_variable(number: u8) -> u8 {
    const { number }
}

fn is_generic<const N: usize>() {
    const { assert!(N > 0) }
}

fn never_runs() -> Option<String> {
    const { if 1 < 2 { panic!("no") } else { None } }
}

fn has_a_generic_closure<T>() -> u8 {
    let closure = const { || 1 };
    closure()
}
