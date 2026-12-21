// Modified by Anthropic, 2026-12-14

//! Sockets between processes on one machine, which are named by paths.

#![dialect(Rust)]

pub(crate) mod address;

pub use address::SocketAddr;

use core::time::Duration;
use crate::fmt::{self, Debug, Formatter};
use crate::fs::AsPath;
use crate::io::{self, Error, IoSlice, IoSliceMut, Read, Write};
use crate::net::Shutdown;
use crate::net::socket::{Family, Kind, Socket};
use crate::os::fd::{
    AsFd, AsRawFd, BorrowedFd, FromRawFd, IntoRawFd, OwnedFd, RawFd, descriptor_impls,
};
use crate::string::String;
use crate::vec::Vec;
use address::decode;

/// Linux lowers this to the most that it allows.
const BACKLOG: u32 = u32::MAX;

pub struct UnixStream(Socket);

impl UnixStream {
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn connect<P: AsPath>(path: P) -> io::Result<UnixStream> {
        UnixStream::connect_addr(&SocketAddr::from_pathname(path)?)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn connect_addr(address: &SocketAddr) -> io::Result<UnixStream> {
        let socket = Socket::new(Family::Unix, Kind::Stream)?;
        socket.connect(address.encode())?;
        Ok(UnixStream(socket))
    }

    /// Two unnamed sockets that are connected to each other.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn pair() -> io::Result<(UnixStream, UnixStream)> {
        let (first, second) = Socket::pair(Kind::Stream)?;
        Ok((UnixStream(first), UnixStream(second)))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn local_addr(&self) -> io::Result<SocketAddr> {
        decode(self.0.local_address()?)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn peer_addr(&self) -> io::Result<SocketAddr> {
        decode(self.0.peer_address()?)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn shutdown(&self, how: Shutdown) -> io::Result<()> {
        self.0.shutdown(how)
    }

    /// Another descriptor for the same socket.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_clone(&self) -> io::Result<UnixStream> {
        Ok(UnixStream(self.0.try_clone()?))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_nonblocking(&self, is_on: bool) -> io::Result<()> {
        self.0.set_nonblocking(is_on)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn take_error(&self) -> io::Result<Option<Error>> {
        self.0.take_error()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn read_timeout(&self) -> io::Result<Option<Duration>> {
        self.0.read_timeout()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_read_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
        self.0.set_read_timeout(timeout)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn write_timeout(&self) -> io::Result<Option<Duration>> {
        self.0.write_timeout()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_write_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
        self.0.set_write_timeout(timeout)
    }
}

impl Drop for UnixStream {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn drop(&mut self);
}

descriptor_impls!(UnixStream, Socket);

impl Read for UnixStream {
    ghost read_gives = { λ _ old _ result _. specs.streams.AtMost old result };
    ghost read_to_end_gives = { specs.streams.AppendsRest };
    ghost read_to_string_gives = { specs.streams.AsText specs.streams.AppendsRest };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        self.0.read(buffer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> io::Result<usize> {
        self.0.read_to_end(bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_string(&mut self, text: &mut String) -> io::Result<usize> {
        let mut bytes = Vec::new();
        let answer = self.read_to_end(&mut bytes);
        io::append_text(text, bytes.as_slice(), answer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_exact(&mut self, buffer: &mut [u8]) -> io::Result<()> {
        io::fill_by_reading(self, buffer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> io::Result<usize> {
        io::described(io::read_vectored(self.0.0.descriptor, buffers))
    }
}

impl Write for UnixStream {
    ghost write_gives = { λ _ bytes result _. specs.streams.AtMost bytes result };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0.write(bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_all(&mut self, bytes: &[u8]) -> io::Result<()> {
        io::write_whole(&mut &self.0, bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> io::Result<usize> {
        self.0.write_vectored(buffers)
    }
}

impl Read for &UnixStream {
    ghost read_gives = { λ _ old _ result _. specs.streams.AtMost old result };
    ghost read_to_end_gives = { specs.streams.AppendsRest };
    ghost read_to_string_gives = { specs.streams.AsText specs.streams.AppendsRest };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        self.0.read(buffer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_end(&mut self, bytes: &mut Vec<u8>) -> io::Result<usize> {
        self.0.read_to_end(bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_to_string(&mut self, text: &mut String) -> io::Result<usize> {
        let mut bytes = Vec::new();
        let answer = self.read_to_end(&mut bytes);
        io::append_text(text, bytes.as_slice(), answer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_exact(&mut self, buffer: &mut [u8]) -> io::Result<()> {
        io::fill_by_reading(self, buffer)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn read_vectored(&mut self, buffers: &mut [IoSliceMut<'_>]) -> io::Result<usize> {
        io::described(io::read_vectored(self.0.0.descriptor, buffers))
    }
}

impl Write for &UnixStream {
    ghost write_gives = { λ _ bytes result _. specs.streams.AtMost bytes result };

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        self.0.write(bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_all(&mut self, bytes: &[u8]) -> io::Result<()> {
        io::write_whole(&mut &self.0, bytes)
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn write_vectored(&mut self, buffers: &[IoSlice<'_>]) -> io::Result<usize> {
        self.0.write_vectored(buffers)
    }
}

impl Debug for UnixStream {
    #[partial]
    #[unconfined]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        show("UnixStream", &self.0, f)
    }
}

pub struct UnixListener(Socket);

impl UnixListener {
    /// This makes a file, which stays after the listener is dropped.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn bind<P: AsPath>(path: P) -> io::Result<UnixListener> {
        UnixListener::bind_addr(&SocketAddr::from_pathname(path)?)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn bind_addr(address: &SocketAddr) -> io::Result<UnixListener> {
        let socket = Socket::new(Family::Unix, Kind::Stream)?;
        socket.bind(address.encode())?;
        socket.listen(BACKLOG)?;
        Ok(UnixListener(socket))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn accept(&self) -> io::Result<(UnixStream, SocketAddr)> {
        let (socket, peer) = self.0.accept()?;
        Ok((UnixStream(socket), decode(peer)?))
    }

    pub fn incoming(&self) -> Incoming<'_> {
        Incoming { listener: self }
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn local_addr(&self) -> io::Result<SocketAddr> {
        decode(self.0.local_address()?)
    }

    /// Another descriptor for the same socket.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_clone(&self) -> io::Result<UnixListener> {
        Ok(UnixListener(self.0.try_clone()?))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_nonblocking(&self, is_on: bool) -> io::Result<()> {
        self.0.set_nonblocking(is_on)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn take_error(&self) -> io::Result<Option<Error>> {
        self.0.take_error()
    }
}

impl Drop for UnixListener {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn drop(&mut self);
}

descriptor_impls!(UnixListener, Socket);

impl Debug for UnixListener {
    #[partial]
    #[unconfined]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        show("UnixListener", &self.0, f)
    }
}

/// It never ends.
pub struct Incoming<'a> {
    listener: &'a UnixListener,
}

impl Iterator for Incoming<'_> {
    type Item = io::Result<UnixStream>;

    #[partial]
    #[never_panics]
    #[unconfined]
    fn next(&mut self) -> Option<io::Result<UnixStream>> {
        Some(match self.listener.accept() {
            Ok((stream, _peer)) => Ok(stream),
            Err(error) => Err(error),
        })
    }
}

pub struct UnixDatagram(Socket);

impl UnixDatagram {
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn bind<P: AsPath>(path: P) -> io::Result<UnixDatagram> {
        UnixDatagram::bind_addr(&SocketAddr::from_pathname(path)?)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn bind_addr(address: &SocketAddr) -> io::Result<UnixDatagram> {
        let socket = UnixDatagram::unbound()?;
        socket.0.bind(address.encode())?;
        Ok(socket)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn unbound() -> io::Result<UnixDatagram> {
        Ok(UnixDatagram(Socket::new(Family::Unix, Kind::Datagrams)?))
    }

    /// Two unnamed sockets that are connected to each other.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn pair() -> io::Result<(UnixDatagram, UnixDatagram)> {
        let (first, second) = Socket::pair(Kind::Datagrams)?;
        Ok((UnixDatagram(first), UnixDatagram(second)))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn connect<P: AsPath>(&self, path: P) -> io::Result<()> {
        self.connect_addr(&SocketAddr::from_pathname(path)?)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn connect_addr(&self, address: &SocketAddr) -> io::Result<()> {
        self.0.connect(address.encode())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn local_addr(&self) -> io::Result<SocketAddr> {
        decode(self.0.local_address()?)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn peer_addr(&self) -> io::Result<SocketAddr> {
        decode(self.0.peer_address()?)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn send(&self, bytes: &[u8]) -> io::Result<usize> {
        self.0.write(bytes)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn send_to<P: AsPath>(&self, bytes: &[u8], path: P) -> io::Result<usize> {
        self.send_to_addr(bytes, &SocketAddr::from_pathname(path)?)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn send_to_addr(&self, bytes: &[u8], address: &SocketAddr) -> io::Result<usize> {
        self.0.send_to(bytes, address.encode())
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn recv(&self, buffer: &mut [u8]) -> io::Result<usize> {
        self.0.receive_data(buffer, false)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn recv_from(&self, buffer: &mut [u8]) -> io::Result<(usize, SocketAddr)> {
        let (count, sender) = self.0.receive(buffer, false)?;
        Ok((count, decode(sender)?))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn shutdown(&self, how: Shutdown) -> io::Result<()> {
        self.0.shutdown(how)
    }

    /// Another descriptor for the same socket.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_clone(&self) -> io::Result<UnixDatagram> {
        Ok(UnixDatagram(self.0.try_clone()?))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_nonblocking(&self, is_on: bool) -> io::Result<()> {
        self.0.set_nonblocking(is_on)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn take_error(&self) -> io::Result<Option<Error>> {
        self.0.take_error()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn read_timeout(&self) -> io::Result<Option<Duration>> {
        self.0.read_timeout()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_read_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
        self.0.set_read_timeout(timeout)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn write_timeout(&self) -> io::Result<Option<Duration>> {
        self.0.write_timeout()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_write_timeout(&self, timeout: Option<Duration>) -> io::Result<()> {
        self.0.set_write_timeout(timeout)
    }
}

impl Drop for UnixDatagram {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn drop(&mut self);
}

descriptor_impls!(UnixDatagram, Socket);

impl Debug for UnixDatagram {
    #[partial]
    #[unconfined]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        show("UnixDatagram", &self.0, f)
    }
}

#[partial]
#[unconfined]
fn show(name: &str, socket: &Socket, f: &mut Formatter<'_>) -> fmt::Result {
    let mut fields = f.debug_struct(name);
    fields.field("fd", &FileDesc(&socket.0));
    if let Ok(bytes) = socket.local_address() && let Ok(address) = decode(bytes) {
        fields.field("local", &address);
    }
    if let Ok(bytes) = socket.peer_address() && let Ok(address) = decode(bytes) {
        fields.field("peer", &address);
    }
    fields.finish()
}

struct FileDesc<'a>(&'a OwnedFd);

impl Debug for FileDesc<'_> {
    #[partial]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_tuple("FileDesc").field(self.0).finish()
    }
}
