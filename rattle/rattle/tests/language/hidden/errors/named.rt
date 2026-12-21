// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Only the compiler opens a `dyn`.

trait Shape {}

fn shared(shape: &dyn Shape) -> &u8 {
    core::object::open_ref(shape)
}

fn unique(shape: &mut dyn Shape) -> &mut u8 {
    core::object::open_mut(shape)
}

fn owned(shape: Box<dyn Shape>) -> Box<u8> {
    std::object::open_box(shape, std::alloc::Global)
}
