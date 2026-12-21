// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A write to a standard stream that fails leaves the stream unlocked. Otherwise the second thread never ends.

#![dialect(Rust)]

use std::io::{self, ErrorKind, IoSlice, Write};
use std::os::fd::AsRawFd;
use std::os::linux;
use std::thread;

/// It is a macro since generic code wouldn't reach the stream's own `write_fmt`.
macro_rules! fail_each_way {
    ($stream:expr) => {
        let errors = [
            $stream.write(b"a\n").unwrap_err(),
            $stream.write_all(b"a\n").unwrap_err(),
            $stream.write_vectored(&[IoSlice::new(b"a\n")]).unwrap_err(),
            writeln!($stream, "{:?}", "a").unwrap_err(),
        ];
        for error in errors {
            assert!(error.kind() == ErrorKind::BrokenPipe);
        }
    };
}

fn fail() {
    fail_each_way!(io::stdout());
    fail_each_way!(io::stderr().lock());
}

fn main() {
    let (reader, writer) = io::pipe().unwrap();
    drop(reader);
    for stream in [1, 2] {
        unsafe { linux::dup2(writer.as_raw_fd() as u32, stream) };
    }

    fail();
    thread::spawn(|| fail()).join().unwrap();
}
