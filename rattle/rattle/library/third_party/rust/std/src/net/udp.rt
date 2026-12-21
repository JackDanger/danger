// Modified by Anthropic, 2026-12-14

use core::time::Duration;
use crate::fmt::{self, Debug, Formatter};
use crate::io::{self, Error, message};
use crate::net::encoding::{decode, encode, family};
use crate::net::lookup::unresolved;
use crate::net::show::socket as show;
use crate::net::socket::{Kind, Socket};
use crate::net::{Ipv4Addr, Ipv6Addr, SocketAddr, ToSocketAddrs};
use crate::os::fd::{AsFd, AsRawFd, BorrowedFd, FromRawFd, IntoRawFd, OwnedFd, RawFd, descriptor_impls};

/// Receiving a datagram that is too long for the buffer loses its end.
pub struct UdpSocket(Socket);

impl UdpSocket {
    /// It tries each address in turn. Linux picks the port if it is 0.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn bind<A: ToSocketAddrs>(addresses: A) -> io::Result<UdpSocket> {
        let mut last = unresolved();
        for address in addresses.to_socket_addrs()? {
            match UdpSocket::bind_to(address) {
                Ok(socket) => return Ok(socket),
                Err(error) => last = error,
            }
        }
        Err(last)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    fn bind_to(address: SocketAddr) -> io::Result<UdpSocket> {
        let socket = Socket::new(family(address), Kind::Datagrams)?;
        socket.bind(encode(address).as_slice())?;
        Ok(UdpSocket(socket))
    }

    /// Picks the peer for `send`, and receives only from it.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn connect<A: ToSocketAddrs>(&self, addresses: A) -> io::Result<()> {
        let mut last = unresolved();
        for address in addresses.to_socket_addrs()? {
            match self.0.connect(encode(address).as_slice()) {
                Ok(()) => return Ok(()),
                Err(error) => last = error,
            }
        }
        Err(last)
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

    /// It uses only the first address.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn send_to<A: ToSocketAddrs>(&self, bytes: &[u8], addresses: A) -> io::Result<usize> {
        match addresses.to_socket_addrs()?.next() {
            Some(address) => self.0.send_to(bytes, encode(address).as_slice()),
            None => Err(Error::with_message(message!(InvalidInput, "no addresses to send data to"))),
        }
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

    /// Receives a datagram, and leaves it to be received again.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn peek(&self, buffer: &mut [u8]) -> io::Result<usize> {
        self.0.receive_data(buffer, true)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn peek_from(&self, buffer: &mut [u8]) -> io::Result<(usize, SocketAddr)> {
        let (count, sender) = self.0.receive(buffer, true)?;
        Ok((count, decode(sender)?))
    }

    /// Another descriptor for the same socket.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn try_clone(&self) -> io::Result<UdpSocket> {
        Ok(UdpSocket(self.0.try_clone()?))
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

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn broadcast(&self) -> io::Result<bool> {
        self.0.broadcast()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_broadcast(&self, is_on: bool) -> io::Result<()> {
        self.0.set_broadcast(is_on)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn ttl(&self) -> io::Result<u32> {
        self.0.ttl()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_ttl(&self, ttl: u32) -> io::Result<()> {
        self.0.set_ttl(ttl)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn multicast_ttl_v4(&self) -> io::Result<u32> {
        self.0.multicast_ttl_v4()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_multicast_ttl_v4(&self, ttl: u32) -> io::Result<()> {
        self.0.set_multicast_ttl_v4(ttl)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn multicast_loop_v4(&self) -> io::Result<bool> {
        self.0.multicast_loop_v4()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_multicast_loop_v4(&self, is_on: bool) -> io::Result<()> {
        self.0.set_multicast_loop_v4(is_on)
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn multicast_loop_v6(&self) -> io::Result<bool> {
        self.0.multicast_loop_v6()
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn set_multicast_loop_v6(&self, is_on: bool) -> io::Result<()> {
        self.0.set_multicast_loop_v6(is_on)
    }

    /// Linux picks the interface if its address is unspecified.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn join_multicast_v4(&self, group: &Ipv4Addr, interface: &Ipv4Addr) -> io::Result<()> {
        self.0.join_v4(membership_v4(group, interface))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn leave_multicast_v4(&self, group: &Ipv4Addr, interface: &Ipv4Addr) -> io::Result<()> {
        self.0.leave_v4(membership_v4(group, interface))
    }

    /// Linux picks the interface if its index is 0.
    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn join_multicast_v6(&self, group: &Ipv6Addr, interface: u32) -> io::Result<()> {
        self.0.join_v6(membership_v6(group, interface))
    }

    #[partial]
    #[never_panics]
    #[unconfined]
    pub fn leave_multicast_v6(&self, group: &Ipv6Addr, interface: u32) -> io::Result<()> {
        self.0.leave_v6(membership_v6(group, interface))
    }
}

fn membership_v4(group: &Ipv4Addr, interface: &Ipv4Addr) -> [u8; 8] {
    let [a, b, c, d] = group.octets();
    let [e, f, g, h] = interface.octets();
    [a, b, c, d, e, f, g, h]
}

fn membership_v6(group: &Ipv6Addr, interface: u32) -> [u8; 20] {
    let [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p] = group.octets();
    let [q, r, s, t] = interface.to_le_bytes();
    [a, b, c, d, e, f, g, h, i, j, k, l, m, n, o, p, q, r, s, t]
}

impl Drop for UdpSocket {
    #[partial]
    #[never_panics]
    #[unconfined]
    fn drop(&mut self);
}

descriptor_impls!(UdpSocket, Socket);

impl Debug for UdpSocket {
    #[partial]
    #[unconfined]
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        show("UdpSocket", &self.0, false, f)
    }
}
