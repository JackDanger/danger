// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

async fn even<T: Drop>(value: T) {
    odd(Some(value)).await
}

async fn odd<T: Drop>(value: T) {
    even(tasks::later(value).await).await
}
