// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Claims that rest on what a raw call leaves in its buffers.

use std::os::linux;

const POLLIN: u8 = 1;

/// The entry is a function of the call.
pub fn polled() -> [u8; 8]
    always io { specs.Own (specs.Appends specs.polls io.old) io.log }
    ensures io { (it : specs.Appends specs.polls io.old io.new) × (result ≡ specs.over it.call 0 specs.entry) }
{
    let mut entry = [0, 0, 0, 0, POLLIN, 0, 0, 0];
    linux::poll(&mut entry, 1, 0);
    entry
}

/// So are the data, the sender and its size.
pub fn received(socket: u32, data: &mut [u8]) -> ([u8; 128], [u8; 4])
    always io { specs.Own (specs.Appends (specs.receives socket (length data.old)) io.old) io.log }
    ensures io {
        (it : specs.Appends (specs.receives socket (length data.old)) io.old io.new)
        × (data.new ≡ specs.over it.call 0 data.old)
        × (result.0 ≡ specs.over it.call 1 (specs.replicate 128 0))
        × (result.1 ≡ specs.over it.call 2 [ 128, 0, 0, 0 ])
    }
{
    let mut sender = [0; 128];
    let mut size = [128, 0, 0, 0];
    linux::recvfrom(socket, data, 0, &mut sender, &mut size);
    (sender, size)
}

#[unconfined]
pub fn datagram<'a>(socket: u32, data: &'a mut [u8]) -> Option<&'a [u8]> {
    let answer = linux::recvfrom(socket, data, 0, &mut [0; 128], &mut [128, 0, 0, 0]);
    if answer < 0 { None } else { Some(data.split_at(answer as usize).0) }
}
