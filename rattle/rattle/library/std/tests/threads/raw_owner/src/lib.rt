// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What `into_raw` gives is what `from_raw` needs.

#![total]

use std::sync::Arc;

pub fn round_trip<T: Drop>(owner: Arc<T>) -> Arc<T>
    ensures { result ≡ owner }
{
    unsafe { Arc::from_raw(Arc::into_raw(owner)) }
}
