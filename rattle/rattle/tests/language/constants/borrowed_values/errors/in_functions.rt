// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use private::{Crossing, Signal};

const LEVEL: Crossing = Crossing::new();
const LETTERED: Signal<String> = Signal::caution(String::new());

fn level() -> &'static Crossing {
    &LEVEL
}

fn lettered() -> &'static Signal<String> {
    &LETTERED
}
