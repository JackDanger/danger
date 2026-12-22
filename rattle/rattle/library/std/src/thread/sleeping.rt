// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::time::Duration;
use crate::io;
use crate::os::fd::checked;
use crate::os::linux;
use crate::time::encoded;

const INTERRUPTED: isize = -4;

/// Waits for at least that long. It panics if Linux refuses the call.
#[partial]
#[unconfined]
pub fn sleep(duration: Duration) {
    if try_sleep(duration).is_err() {
        abort();
    }
}

/// Like `sleep`, but a refusal is an error.
#[partial]
#[never_panics]
#[unconfined]
pub fn try_sleep(duration: Duration) -> io::Result<()> {
    let mut left = encoded(duration.as_secs(), duration.subsec_nanos());
    loop {
        let asked = left;
        let answer = linux::nanosleep(Some(&asked), Some(&mut left));
        if answer != INTERRUPTED {
            checked(answer)?;
            return Ok(());
        }
    }
}
