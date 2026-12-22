// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

struct Linear(u8);

fn boxed(it: Linear) { let _ = Box::leak(Box::new(it)); }
fn raw(it: Linear) { let _ = Box::into_raw(Box::new(it)); }
fn listed(all: Vec<Linear>) { let _ = all.leak(); }
fn parts(all: Vec<Linear>) { let _ = all.into_parts(); }

fn main() {}
