// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// This would be an impl for `Wrapper<dyn Object>`, whose crate counts on its having none.

trait Object {}

#[dyn_form(lookup::Wrapper)]
struct Pointer<T>(*const T);

impl lookup::Items for Pointer<dyn Object> {}

fn main() {}
