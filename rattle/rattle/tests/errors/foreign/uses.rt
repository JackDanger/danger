// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

unsafe extern "C" {
    fn risky();
}

#[rust_path = "a"]
extern "Rust" {
    type Linear;
    type Unique;
    type Local: Drop;

    fn name(of: &Local) -> &str;
}

impl Copy for Unique {}

fn unmarked() {
    risky();
}

fn leaks(_value: Linear) {}

fn opens(local: Local) {
    let Local { value } = local;
}

fn needs_send<T: Send>(value: T) -> T {
    value
}

fn sends(local: Local) -> Local {
    needs_send(local)
}

fn dangles(local: Local) -> &'static str {
    name(&local)
}
