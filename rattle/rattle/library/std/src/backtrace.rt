// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nothing can walk the stack, so a backtrace has no frames. These types let an error that carries one compile.

use crate::fmt::{self, Debug, Display, Formatter};

#[derive(Drop)]
pub struct Backtrace {
    was_forced: bool,
}

#[derive(Debug, Drop, PartialEq, Eq)]
pub enum BacktraceStatus {
    Unsupported,
    Disabled,
    Captured,
}

impl Backtrace {
    pub const fn disabled() -> Backtrace {
        Backtrace { was_forced: false }
    }

    /// It is disabled, whatever the environment says.
    pub fn capture() -> Backtrace {
        Backtrace::disabled()
    }

    pub fn force_capture() -> Backtrace {
        Backtrace { was_forced: true }
    }

    pub fn status(&self) -> BacktraceStatus {
        if self.was_forced {
            BacktraceStatus::Unsupported
        } else {
            BacktraceStatus::Disabled
        }
    }
}

impl Debug for Backtrace {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(if self.was_forced {
            "<unsupported>"
        } else {
            "<disabled>"
        })
    }
}

impl Display for Backtrace {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.write_str(if self.was_forced {
            "unsupported backtrace"
        } else {
            "disabled backtrace"
        })
    }
}
