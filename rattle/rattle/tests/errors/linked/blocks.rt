// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

extern "Rattle" {
    #[total]
    fn unmarked() -> !;
}

unsafe extern "Rattle" {
    safe fn generic<T>(it: T);

    safe fn with_body() {}

    type Bounded: Send;
}
