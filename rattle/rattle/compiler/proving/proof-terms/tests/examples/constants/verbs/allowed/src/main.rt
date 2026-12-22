// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Constants that hold other crates' private types.

use std::net::Ipv4Addr;
use verbs::Verb;

const GROUP: Ipv4Addr = Ipv4Addr::new(224, 0, 0, 1);

static ALLOWED: [Verb; 2] = [verbs::GET, verbs::other([1, 2])];

fn serve(_: Ipv4Addr, _: &[Verb; 2]) {}

fn main() {
    serve(GROUP, &ALLOWED);
}
