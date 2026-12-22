// Copyright 2015 The Rust Project Developers.
//
// Licensed under the Apache License, Version 2.0 <LICENSE-APACHE or
// https://www.apache.org/licenses/LICENSE-2.0> or the MIT license
// <LICENSE-MIT or https://opensource.org/licenses/MIT>, at your
// option. This file may not be copied, modified, or distributed
// except according to those terms.
// Modified by Anthropic, 2026-12-14

//! The system calls on a socket of any family. An address here is the bytes that Linux takes or gives.

#![dialect(Rattle)]

mod address;
mod options;

pub(crate) use address::RawAddress;

use core::time::Duration;
use crate::io::{self, Error, ErrorKind, IoSlice, Write, message};
use crate::net::Shutdown;
use crate::os::fd::{OwnedFd, checked};
use crate::os::linux;
use crate::time::Instant;
use crate::vec::Vec;

pub(crate) const AF_UNIX: u8 = 1;
pub(crate) const AF_INET: u8 = 2;
pub(crate) const AF_INET6: u8 = 10;

/// `SOCK_STREAM | SOCK_CLOEXEC`
const STREAM: u32 = 0x8_0001;

/// `SOCK_DGRAM | SOCK_CLOEXEC`
const DATAGRAMS: u32 = 0x8_0002;

const SOCK_CLOEXEC: u32 = 0x8_0000;
const MSG_PEEK: u32 = 2;
const MSG_NOSIGNAL: u32 = 0x4000;
const POLLOUT: u8 = 4;

const INTERRUPTED: isize = -4;
const ALREADY_CONNECTED: isize = -106;
const IN_PROGRESS: isize = -115;

#[derive(Clone, Copy)]
pub(crate) enum Family {
    Unix,
    V4,
    V6,
}

#[derive(Clone, Copy)]
pub(crate) enum Kind {
    Stream,
    Datagrams,
}

pub(crate) struct Socket(pub(crate) OwnedFd);

/// A derived drop can't do IO in this crate, so each type that holds a socket writes its own.
impl Drop for Socket {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn drop(&mut self);
}

impl Socket {
    // ---- Making one

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn new(family: Family, kind: Kind) -> io::Result<Socket> {
        Socket::from_answer(match (family, kind) {
            (Family::Unix, Kind::Stream) => linux::socket(AF_UNIX as u32, STREAM, 0),
            (Family::Unix, Kind::Datagrams) => linux::socket(AF_UNIX as u32, DATAGRAMS, 0),
            (Family::V4, Kind::Stream) => linux::socket(AF_INET as u32, STREAM, 0),
            (Family::V4, Kind::Datagrams) => linux::socket(AF_INET as u32, DATAGRAMS, 0),
            (Family::V6, Kind::Stream) => linux::socket(AF_INET6 as u32, STREAM, 0),
            (Family::V6, Kind::Datagrams) => linux::socket(AF_INET6 as u32, DATAGRAMS, 0),
        })
    }

    fn from_answer(answer: isize) -> io::Result<Socket> {
        Ok(Socket(OwnedFd::from_answer(answer)?))
    }

    /// Two Unix sockets that are connected to each other.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn pair(kind: Kind) -> io::Result<(Socket, Socket)> {
        let mut both = [0; 8];
        checked(match kind {
            Kind::Stream => linux::socketpair(AF_UNIX as u32, STREAM, 0, &mut both),
            Kind::Datagrams => linux::socketpair(AF_UNIX as u32, DATAGRAMS, 0, &mut both),
        })?;

        let [a, b, c, d, e, f, g, h] = both;
        let first = OwnedFd { descriptor: u32::from_le_bytes([a, b, c, d]) };
        let second = OwnedFd { descriptor: u32::from_le_bytes([e, f, g, h]) };
        Ok((Socket(first), Socket(second)))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn try_clone(&self) -> io::Result<Socket> {
        Ok(Socket(self.0.try_clone()?))
    }

    // ---- Connecting

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn bind(&self, address: &[u8]) -> io::Result<()> {
        let size = address.len();
        if size == 0 || size > 128 {
            return Err(Error::from(ErrorKind::InvalidInput));
        }
        done(linux::bind(self.0.descriptor, Some(address), size as u32))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn listen(&self, backlog: u32) -> io::Result<()> {
        done(linux::listen(self.0.descriptor, backlog))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn accept(&self) -> io::Result<(Socket, RawAddress)> {
        loop {
            let mut address = [0; 128];
            let mut size = [128, 0, 0, 0];
            let answer = linux::accept4(self.0.descriptor, &mut address, &mut size, SOCK_CLOEXEC);
            if answer != INTERRUPTED {
                return Ok((Socket::from_answer(answer)?, RawAddress::filled(address, size)));
            }
        }
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn connect(&self, address: &[u8]) -> io::Result<()> {
        let mut answer = self.try_connect(address)?;
        while answer == INTERRUPTED {
            answer = self.try_connect(address)?;
        }
        if answer == ALREADY_CONNECTED { Ok(()) } else { done(answer) }
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn try_connect(&self, address: &[u8]) -> io::Result<isize> {
        let size = address.len();
        if size == 0 || size > 128 {
            return Err(Error::from(ErrorKind::InvalidInput));
        }
        Ok(linux::connect(self.0.descriptor, Some(address), size as u32))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn connect_timeout(&self, address: &[u8], timeout: Duration) -> io::Result<()> {
        self.set_nonblocking(true)?;
        let answer = self.try_connect(address)?;
        self.set_nonblocking(false)?;
        if answer != IN_PROGRESS {
            return done(answer);
        }
        if timeout.is_zero() {
            return Err(zero_timeout());
        }

        let start = Instant::try_now()?;
        while let Some(left) = timeout.checked_sub(Instant::try_now()?.duration_since(start)) {
            if self.becomes_writable(left)? {
                return match self.take_error()? {
                    Some(error) => Err(error),
                    None => Ok(()),
                };
            }
        }
        Err(Error::with_message(message!(TimedOut, "connection timed out")))
    }

    /// A failed connection counts too. It may give up early.
    #[partial]
    #[never_panics]
    #[unconfined]
    fn becomes_writable(&self, timeout: Duration) -> io::Result<bool> {
        let millis = timeout.as_millis();
        let millis = if millis < 0x7fff_ffff { millis as u32 + 1 } else { 0x7fff_ffff };

        let [a, b, c, d] = self.0.descriptor.to_le_bytes();
        let mut entry = [a, b, c, d, POLLOUT, 0, 0, 0];
        let answer = linux::poll(&mut entry, 1, millis);
        Ok(answer != INTERRUPTED && checked(answer)? > 0)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn shutdown(&self, how: Shutdown) -> io::Result<()> {
        let how = match how {
            Shutdown::Read => 0,
            Shutdown::Write => 1,
            Shutdown::Both => 2,
        };
        done(linux::shutdown(self.0.descriptor, how))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn local_address(&self) -> io::Result<RawAddress> {
        let mut address = [0; 128];
        let mut size = [128, 0, 0, 0];
        done(linux::getsockname(self.0.descriptor, &mut address, &mut size))?;
        Ok(RawAddress::filled(address, size))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn peer_address(&self) -> io::Result<RawAddress> {
        let mut address = [0; 128];
        let mut size = [128, 0, 0, 0];
        done(linux::getpeername(self.0.descriptor, &mut address, &mut size))?;
        Ok(RawAddress::filled(address, size))
    }

    // ---- Streams

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn read(&self, buffer: &mut [u8]) -> io::Result<usize>
        ensures { specs.streams.AtMost buffer.old result }
    {
        io::described(io::read(self.0.descriptor, buffer))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn read_to_end(&self, bytes: &mut Vec<u8>) -> io::Result<usize>
        ensures { specs.streams.AppendsRest tt bytes.old bytes.new result tt }
    {
        io::described(io::read_to_end(self.0.descriptor, bytes))
    }

    /// A closed peer gives an error and no `SIGPIPE`, which a library's host may not ignore.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn write(&self, bytes: &[u8]) -> io::Result<usize>
        ensures { specs.streams.AtMost bytes.now result }
    {
        let answer = linux::sendto(self.0.descriptor, bytes, MSG_NOSIGNAL, None, 0);
        io::described(io::decode(answer))
    }

    /// It acts as `writev` does, which takes no flags and so could raise that signal.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn write_vectored(&self, buffers: &[IoSlice<'_>]) -> io::Result<usize> {
        let buffers = &buffers[..io::usable(buffers.len())];
        if io::first_filled(buffers).is_empty() {
            return Ok(0);
        }
        io::described(io::send_message(self.0.descriptor, buffers, &[], MSG_NOSIGNAL))
    }

    // ---- Datagrams

    /// What it peeks at stays to be received.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn receive_data(&self, buffer: &mut [u8], peeks: bool) -> io::Result<usize> {
        checked(if peeks {
            linux::recvfrom_no_address(self.0.descriptor, buffer, MSG_PEEK, 0)
        } else {
            linux::recvfrom_no_address(self.0.descriptor, buffer, 0, 0)
        })
    }

    /// It also gives the sender.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn receive(&self, buffer: &mut [u8], peeks: bool) -> io::Result<(usize, RawAddress)> {
        let mut sender = [0; 128];
        let mut size = [128, 0, 0, 0];
        let answer = if peeks {
            linux::recvfrom(self.0.descriptor, buffer, MSG_PEEK, &mut sender, &mut size)
        } else {
            linux::recvfrom(self.0.descriptor, buffer, 0, &mut sender, &mut size)
        };
        Ok((checked(answer)?, RawAddress::filled(sender, size)))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub(crate) fn send_to(&self, bytes: &[u8], address: &[u8]) -> io::Result<usize> {
        let size = address.len();
        if size == 0 || size > 128 {
            return Err(Error::from(ErrorKind::InvalidInput));
        }
        checked(linux::sendto(self.0.descriptor, bytes, MSG_NOSIGNAL, Some(address), size as u32))
    }
}

fn done(answer: isize) -> io::Result<()> {
    checked(answer)?;
    Ok(())
}

fn zero_timeout() -> Error {
    Error::with_message(message!(InvalidInput, "cannot set a 0 duration timeout"))
}

/// For a stream's `write_all`. A bound counts all its methods, and this one has no `sendmsg` among them.
impl Write for &Socket {
    ghost write_gives = { λ _ bytes result _. specs.streams.AtMost bytes result };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        Socket::write(*self, bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_all(&mut self, bytes: &[u8]) -> io::Result<()> {
        io::write_whole(self, bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}
