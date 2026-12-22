// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Handle(u8);

impl Drop for Handle {
    fn drop(&mut self) {}

    fn drops_nothing() -> bool {
        true
    }
}

fn through_bound<T: Drop>() -> bool {
    T::drops_nothing()
}

fn through_trait() -> bool {
    <u8 as Drop>::drops_nothing()
}

fn through_type() -> bool {
    u8::drops_nothing()
}
