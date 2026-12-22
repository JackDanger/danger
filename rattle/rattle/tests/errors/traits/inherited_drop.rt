// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// With an open, inherited associated type, a `dyn` lists none of its supertraits.
trait Bytes: Iterator + Drop {}

fn listed(_it: Box<dyn Bytes + Drop>) {}

fn borrowed(it: &mut dyn Bytes<Item = u8>) -> Option<u8> {
    it.next()
}

fn unlisted(_it: Box<dyn Bytes>) {}
