// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A macro that a macro wrote is expanded only if the other calls have no error.

#![total]

macro_rules! stores {
    ($function:item) => { macro_rules! recalls { ($hash:tt $mark:tt) => { $hash $mark $function }; } };
}

stores! { fn by_an_earlier_call() {} }
recalls!(#[partial]);
