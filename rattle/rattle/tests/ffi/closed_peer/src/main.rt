// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A socket raises no `SIGPIPE`, which a library's host may not ignore.

#![dialect(Rust)]

use std::io::{self, ErrorKind, IoSlice, Write};
use std::net::{Shutdown, TcpListener, TcpStream};
use std::os::unix::net::UnixStream;

const SIGPIPE: i32 = 13;
const SIG_DFL: usize = 0;

unsafe extern "C" {
    fn signal(number: i32, handler: usize) -> usize;
}

fn is_broken(mut stream: impl Write) -> bool {
    let errors = [
        stream.write(b"a").unwrap_err(),
        stream.write_all(b"a").unwrap_err(),
        stream.write_vectored(&[IoSlice::new(b"a")]).unwrap_err(),
    ];
    errors
        .iter()
        .all(|error| error.kind() == ErrorKind::BrokenPipe)
}

fn main() -> io::Result<()> {
    unsafe { signal(SIGPIPE, SIG_DFL) };

    let (stream, peer) = UnixStream::pair()?;
    drop(peer);
    assert!(is_broken(&stream) && is_broken(stream));

    let listener = TcpListener::bind("127.0.0.1:0")?;
    let stream = TcpStream::connect(listener.local_addr()?)?;
    stream.shutdown(Shutdown::Write)?;
    assert!(is_broken(&stream) && is_broken(stream));
    Ok(())
}
