// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Divides work on many bytes among threads.

use crate::threads;

/// A thread takes this many bytes at a time.
pub(crate) const SHARE: usize = 1 << 20;

/// At most this many threads help the calling one.
const HELPERS: usize = 7;

/// Does the work for each share, in any order.
pub(crate) fn for_each<T>(shares: impl ExactSizeIterator<Item = T> + Send, work: impl Fn(T) + Sync) {
    let helpers = HELPERS.min(shares.len() / 4);
    threads::for_each(shares, 1 + helpers, work);
}
