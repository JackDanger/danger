//! Makes calls whose buffer's size is in memory, between its own sockets on the loopback.

#![never_panics]

use std::os::linux;

const AF_INET: u32 = 2;
const SOCK_STREAM: u32 = 1;
const SOCK_DGRAM: u32 = 2;
const SOL_SOCKET: u32 = 1;
const SO_TYPE: u32 = 3;

/// A buffer starts out full of these.
const UNWRITTEN: u8 = 0xaa;

#[derive(Clone, Copy, Drop)]
struct Socket {
    descriptor: u32,
    port_high: u8,
    port_low: u8,
}

fn loopback(port_high: u8, port_low: u8) -> [u8; 16] {
    [2, 0, port_high, port_low, 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]
}

/// Whether a call gave this socket's address and its size, and wrote nothing just past it.
fn is_address_of(socket: Socket, address: &[u8; 128], size: &[u8; 4]) -> bool {
    size[0] == 16
        && address[2] == socket.port_high
        && address[3] == socket.port_low
        && address[4] == 127
        && address[16] == UNWRITTEN
}

/// Binds a new socket to any free port, and asks which.
#[unconfined]
fn bind(answer: isize) -> Option<Socket> {
    if answer < 0 || answer > 0x7fff_ffff {
        return None;
    }
    let descriptor = answer as u32;
    if linux::bind(descriptor, Some(&loopback(0, 0)), 16) != 0 {
        return None;
    }

    let mut address = [UNWRITTEN; 128];
    let mut size = [128, 0, 0, 0];
    if linux::getsockname(descriptor, &mut address, &mut size) != 0 {
        return None;
    }
    let socket = Socket { descriptor, port_high: address[2], port_low: address[3] };
    if is_address_of(socket, &address, &size) { Some(socket) } else { None }
}

#[unconfined]
fn has_type(socket: Socket, wanted: u32) -> bool {
    let mut value = [UNWRITTEN; 128];
    let mut size = [128, 0, 0, 0];
    linux::getsockopt_type(socket.descriptor, SOL_SOCKET, SO_TYPE, &mut value, &mut size) == 0
        && size[0] == 4
        && value[0] as u32 == wanted
        && value[4] == UNWRITTEN
}

#[unconfined]
fn accepts(server: Socket, client: Socket) -> bool {
    if linux::listen(server.descriptor, 1) != 0 {
        return false;
    }
    if linux::connect(client.descriptor, Some(&loopback(server.port_high, server.port_low)), 16) != 0 {
        return false;
    }

    let mut peer = [UNWRITTEN; 128];
    let mut size = [128, 0, 0, 0];
    linux::accept(server.descriptor, &mut peer, &mut size) >= 0
        && is_address_of(client, &peer, &size)
}

#[unconfined]
fn receives(receiver: Socket, sender: Socket) -> bool {
    let to = loopback(receiver.port_high, receiver.port_low);
    if linux::sendto(sender.descriptor, b"hi", 0, Some(&to), 16) != 2 {
        return false;
    }

    let mut data = [UNWRITTEN; 8];
    let mut peer = [UNWRITTEN; 128];
    let mut size = [128, 0, 0, 0];
    linux::recvfrom(receiver.descriptor, &mut data, 0, &mut peer, &mut size) == 2
        && data[1] == b'i'
        && data[2] == UNWRITTEN
        && is_address_of(sender, &peer, &size)
}

/// The server is already listening.
#[unconfined]
fn needs_no_address(server: Socket, client: Socket) -> bool {
    if linux::connect(client.descriptor, Some(&loopback(server.port_high, server.port_low)), 16) != 0 {
        return false;
    }
    let accepted = linux::accept4_no_address(server.descriptor, 0, 0, 0);
    if accepted < 0 || accepted > 0x7fff_ffff {
        return false;
    }

    let mut data = [UNWRITTEN; 8];
    linux::write(client.descriptor, b"hi") == 2
        && linux::recvfrom_no_address(accepted as u32, &mut data, 0, 0) == 2
        && data[1] == b'i'
}

#[unconfined]
fn main() -> u8 {
    let Some(server) = bind(linux::socket(AF_INET, SOCK_STREAM, 0)) else { return 1 };
    let Some(client) = bind(linux::socket(AF_INET, SOCK_STREAM, 0)) else { return 2 };
    let Some(receiver) = bind(linux::socket(AF_INET, SOCK_DGRAM, 0)) else { return 3 };
    let Some(sender) = bind(linux::socket(AF_INET, SOCK_DGRAM, 0)) else { return 4 };

    if !has_type(server, SOCK_STREAM) || !has_type(sender, SOCK_DGRAM) {
        return 5;
    }
    if !accepts(server, client) {
        return 6;
    }
    if !receives(receiver, sender) {
        return 7;
    }

    let Some(second) = bind(linux::socket(AF_INET, SOCK_STREAM, 0)) else { return 8 };
    if !needs_no_address(server, second) {
        return 9;
    }
    42
}
