// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::num::NonZero;
use crate::io::{self, Error, ErrorKind};
use crate::os::linux;

/// How many processors this thread may run on. It doesn't look at a control group's quota.
#[partial]
#[never_panics]
#[unconfined]
pub fn available_parallelism() -> io::Result<NonZero<usize>>
    always io { specs.io.Own (specs.linux.Appends (specs.linux.request "sched_getaffinity" [ 0, 1024 ] []) io.old) io.log }
    ensures io { specs.linux.Appends (specs.linux.request "sched_getaffinity" [ 0, 1024 ] []) io.old io.new }
{
    let mut mask: [u8; 1024] = [0; 1024];
    let answer = linux::sched_getaffinity(0, 1024, &mut mask);
    if answer >= -4095 && answer < 0 {
        return Err(Error::from_raw_os_error(-answer as i32));
    }
    NonZero::new(ones_in(&mask)).ok_or(Error::from(ErrorKind::NotFound))
}

#[partial]
#[never_panics]
fn ones_in(mask: &[u8]) -> usize {
    let mut count: usize = 0;
    for byte in mask {
        count = count.wrapping_add(byte.count_ones() as usize);
    }
    count
}
