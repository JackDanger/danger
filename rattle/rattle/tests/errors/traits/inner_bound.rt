// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// An impl has to meet the bounds inside its trait's bounds.

trait Unit {
    type Raw;
}

trait Cloning: Unit<Raw: Clone> {}

trait Holder {
    type Held: Unit<Raw: Clone>;
}

struct Unique;

impl Unit for u8 {
    type Raw = Unique;
}

impl Cloning for u8 {}

impl Holder for u8 {
    type Held = u8;
}
