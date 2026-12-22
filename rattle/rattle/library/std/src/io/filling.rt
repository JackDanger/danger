// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading straight into a vector's spare room.

use crate::intrinsics;
use crate::vec::Vec;

/// Returns Linux's answer. The caller reserves the room, and with none this aborts.
#[partial]
#[unconfined]
pub(crate) fn read(bytes: &mut Vec<u8>, file: u32) -> isize
    ensures answer { specs.io.IsAnswer result }
    ensures appends { specs.streams.Appends bytes.old bytes.new (specs.io.decode Ok Err result) }
    panics_only_if { ⊥ }

    always io { specs.io.Own (specs.descriptors.ReadsSome file io.old) io.log }
    ensures io { specs.descriptors.AppendsRead file io.old bytes.old bytes.new (specs.io.decode Ok Err result) io.new }
{
    let place = bytes as *mut Vec<u8>;
    unsafe {
        let (buffer, len, capacity) = intrinsics::load::<Vec<u8>>(place).into_parts();
        let room = capacity - len;
        if room < 1 {
            intrinsics::heap_overflow();
        }

        let first: *const u8 = intrinsics::retype(buffer);
        let start = intrinsics::with_addr(first, intrinsics::addr(first) + len);
        let answer = intrinsics::read(file, start, room);
        if answer < 0 {
            intrinsics::store(place, Vec::from_parts(buffer, len, capacity));
            return answer;
        }
        intrinsics::store(place, Vec::from_parts(buffer, len + answer as usize, capacity));
        answer
    }
}
