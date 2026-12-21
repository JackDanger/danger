// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A caller bounds what `read_to_end` counts by the bytes that it adds.

use std::fs::File;
use std::io::{self, Read};

#[partial]
#[unconfined]
pub fn read_rest(file: &mut File, bytes: &mut Vec<u8>) -> io::Result<usize>
    ensures { specs.AtMostAdded bytes.old bytes.new result }
{
    file.read_to_end(bytes)
}
