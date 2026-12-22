// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sends datagrams between two sockets on 127.0.0.1. Its port is fixed, so it needs a network of its own.

use std::io::{self, IoSlice, IoSliceMut};
use std::os::linux;

const INTERNET: u32 = 2;

const DATAGRAMS: u32 = 2;

const LOST_BYTES: usize = 0x20;

const NO_WAIT: u32 = 0x40;

const WOULD_BLOCK: u16 = 11;

#[partial]
#[unconfined]
fn sends(socket: u32, address: &[u8]) -> bool
    requires { length address.now ≤ 128 }
{
    let list = [
        IoSlice::new(b"abc"),
        IoSlice::new(b""),
        IoSlice::new(b"defgh"),
    ];
    match io::send_message(socket, &list, address, 0) {
        Ok(count) => count == 8,
        Err(_) => false,
    }
}

#[partial]
#[unconfined]
fn receives_the_start(socket: u32, address: &mut [u8]) -> bool
    requires { length address.old ≤ 128 }
{
    let mut front = [0; 2];
    let mut back = [0; 4];
    let mut list = [IoSliceMut::new(&mut front), IoSliceMut::new(&mut back)];
    let Ok(message) = io::receive_message(socket, &mut list, address, 0) else {
        return false;
    };
    let is_cut = message.count == 6 && message.flags == LOST_BYTES;
    is_cut && message.address_size == 16 && front[0] == b'a' && back[3] == b'f'
}

#[partial]
#[unconfined]
fn has_nothing(socket: u32) -> bool {
    let mut no_room: [IoSliceMut<'_>; 0] = [];
    let mut no_address = [];
    match io::receive_message(socket, &mut no_room, &mut no_address, NO_WAIT) {
        Ok(_) => false,
        Err(error) => error.0 == WOULD_BLOCK,
    }
}

#[unconfined]
fn main() -> u8 {
    let near = linux::socket(INTERNET, DATAGRAMS, 0);
    let far = linux::socket(INTERNET, DATAGRAMS, 0);
    if near < 0 || near > 99 || far < 0 || far > 99 {
        return 1;
    }
    let near = near as u32;
    let far = far as u32;

    let far_address = [2, 0, 0x1b, 0x59, 127, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0];
    if linux::bind(far, Some(&far_address), 16) != 0 {
        return 2;
    }

    // Neither socket is connected, so a message needs an address.
    if sends(near, b"") || !has_nothing(far) {
        return 3;
    }

    let mut near_address = [0; 16];
    if !sends(near, &far_address) {
        return 4;
    }
    if !receives_the_start(far, &mut near_address) {
        return 5;
    }

    // There is room for only the family and the port.
    let mut start = [0; 4];
    if !sends(far, &near_address) {
        return 6;
    }
    if !receives_the_start(near, &mut start) || start[3] != 0x59 {
        return 7;
    }
    0
}
