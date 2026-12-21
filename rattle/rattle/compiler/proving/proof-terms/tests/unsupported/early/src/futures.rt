// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A limit that stops the step before any proof is generated.

// Limit: Two `async fn`s that call each other.
// Error: another future or `impl Trait` use each other
pub mod mutual_futures {
    pub async fn even() {
        Box::pin(odd()).await
    }

    pub async fn odd() {
        Box::pin(even()).await
    }
}
