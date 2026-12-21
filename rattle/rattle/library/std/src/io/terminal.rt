// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::os::fd::{AsFd, AsRawFd};
use crate::os::linux;

const TCGETS: u32 = 0x5401;

const SETTINGS_BYTES: usize = 36;

pub trait IsTerminal {
    fn is_terminal(&self) -> bool;
}

impl<T: AsFd> IsTerminal for T {
    /// Only a terminal has these settings.
    #[partial]
    #[never_panics]
    #[unconfined]
    fn is_terminal(&self) -> bool {
        let descriptor = self.as_fd().as_raw_fd().cast_unsigned();
        descriptor <= 0x7fff_ffff && linux::ioctl_tcgets(descriptor, TCGETS, &mut [0; SETTINGS_BYTES]) == 0
    }
}
