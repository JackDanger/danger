// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![total]

use bottom::{Log, Marker};
use std::mem::forget;
use std::thread_local::{self, ThreadLocal};

#[thread_local(uses(bottom::MARKER))]
pub static MARKER: ThreadLocal<Marker>;

pub fn touch(log: Log) {
    forget(replace_marker(Some(Marker(2, log))));
}

fn replace_marker(value: Option<Marker>) -> Option<Marker> {
    unsafe {
        thread_local::replace(&raw const MARKER, value, thread_local::destroy::<Marker>, thread_local::stage(&raw const MARKER))
    }
}
