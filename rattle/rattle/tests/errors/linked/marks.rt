// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

unsafe extern "Rattle" {
    #[derived]
    safe fn misplaced();

    #[total(never)]
    safe fn argued();

    #[total]
    #[partial]
    safe fn both();

    #[total]
    #![never_panics]
    safe fn inner();

    #[partial]
    #[never_panics]
    #[unconfined]
    safe fn fine();
}

unsafe extern "C" {
    #[never_panics = "yes"]
    fn valued();
}

#[partial]
#[total]
fn written() {}
