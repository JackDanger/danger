// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[derive(Drop)]
struct Holder;

impl Holder {
    fn keep<'a: 'a>(&self) {}
}

fn main() {
    Holder.keep::<'missing>();
}
