// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Setting when a file was last read and written.

use crate::fmt::{self, Debug, Formatter};
use crate::fs::File;
use crate::fs::extended::AT_EMPTY_PATH;
use crate::fs::system::to_unit;
use crate::io;
use crate::os::linux;
use crate::time::SystemTime;

/// In place of the nanoseconds, this leaves a time as it is.
const UTIME_OMIT: u32 = 0x3fff_fffe;

/// A time that isn't set here stays as it is.
#[derive(Clone, Copy, Default)]
pub struct FileTimes {
    accessed: Option<SystemTime>,
    modified: Option<SystemTime>,
}

impl FileTimes {
    pub fn new() -> FileTimes {
        FileTimes { accessed: None, modified: None }
    }

    pub fn set_accessed(self, time: SystemTime) -> FileTimes {
        FileTimes { accessed: Some(time), ..self }
    }

    pub fn set_modified(self, time: SystemTime) -> FileTimes {
        FileTimes { modified: Some(time), ..self }
    }
}

impl Debug for FileTimes {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_tuple("FileTimes").field(&Fields(*self)).finish()
    }
}

#[derive(Clone, Copy)]
struct Fields(FileTimes);

impl Debug for Fields {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("FileTimes").field("accessed", &self.0.accessed).field("modified", &self.0.modified).finish()
    }
}

impl File {
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_times(&self, times: FileTimes) -> io::Result<()> {
        let mut bytes = [0; 32];
        let whole: &mut [u8] = &mut bytes;
        let (accessed, modified) = whole.split_at_mut(16);
        accessed.copy_from_slice(&encode(times.accessed));
        modified.copy_from_slice(&encode(times.modified));
        to_unit(linux::utimensat(self.descriptor(), &[0], Some(&bytes), AT_EMPTY_PATH))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_modified(&self, time: SystemTime) -> io::Result<()> {
        self.set_times(FileTimes::new().set_modified(time))
    }
}

/// As a `struct timespec`.
fn encode(time: Option<SystemTime>) -> [u8; 16] {
    let (seconds, nanoseconds) = match time {
        Some(time) => time.to_unix(),
        None => (0, UTIME_OMIT),
    };
    let [a, b, c, d, e, f, g, h] = seconds.to_le_bytes();
    let [i, j, k, l] = nanoseconds.to_le_bytes();
    [a, b, c, d, e, f, g, h, i, j, k, l, 0, 0, 0, 0]
}
