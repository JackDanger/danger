// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a proof can learn from a `Utf8Error`.

#![total]

use core::str;

fn valid_start(bytes: &[u8]) -> &str
    ensures { specs.utf8_error.IsLongestValid bytes.now (length result.now) }
{
    match str::from_utf8(bytes) {
        Ok(text) => text,
        Err(error) => unsafe { str::from_utf8_unchecked(bytes.split_at(error.valid_up_to()).0) },
    }
}

/// What follows the first fault. It is shorter, so a loop over the faults ends.
fn after_fault(bytes: &[u8]) -> Option<&[u8]>
    ensures { elim result [ Some rest ↦ length rest.now < length bytes.now | None ↦ ⊤ ] }
{
    let Err(error) = str::from_utf8(bytes) else { return None };
    let len = error.error_len()?;
    Some(bytes.split_at(error.valid_up_to()).1.split_at(len).1)
}

fn first_text(bytes: &[u8]) -> Option<&str>
    ensures {
        elim result [
          | Some text ↦ specs.utf8_error.IsLongestValid bytes.now (length text.now)
          | None ↦ length bytes.now ≡ 0
        ]
    }
{
    let mut chunks = bytes.utf8_chunks();
    let first = chunks.next()?;
    Some(first.valid())
}
