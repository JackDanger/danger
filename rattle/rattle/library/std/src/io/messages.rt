// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sending and receiving a list of buffers on a socket, with the peer's address.
//!
//! There is no control data, so no descriptor can be passed. Linux drops any that the peer sends.

use core::result;
use crate::intrinsics;
use crate::io::{Errno, IoSlice, IoSliceMut, decode};

/// Linux's `msghdr`: an address and its size, a list and its length, control data and its size, and flags.
/// Each takes a word, and a number is held as a pointer's address.
type Header = [*mut u8; 7];

/// What `receive_message` got. Its contract covers only `count`.
#[derive(Clone, Copy)]
pub struct Received {
    pub count: usize,
    /// The size of the peer's whole address, which may be more than there was room for. It is 0 if `address`
    /// is empty.
    pub address_size: usize,
    /// Linux's `MSG_` flags, such as `MSG_TRUNC` if the message didn't fit.
    pub flags: usize,
}

/// `write_vectored`, with any of Linux's `MSG_` flags but `MSG_PROBE`, `MSG_ZEROCOPY`, `MSG_FASTOPEN` and the
/// top bit. An empty address means the peer that the socket is connected to. The contract says only what was
/// asked: a connected socket may ignore the address.
#[partial]
#[unconfined]
pub fn send_message(
    socket: u32,
    buffers: &[IoSlice<'_>],
    address: &[u8],
    flags: u32,
) -> result::Result<usize, Errno>
    requires { length address.now ≤ 128 × (specs.messages.allows_flags "sendmsg" flags ≡ true) × length buffers.now ≤ 1024 }
    ensures { (count : ℕ) → result ≡ Ok count → count ≤ length (specs.io.joined buffers.now) }
    panics_only_if { ⊥ }

    always io { specs.io.Own (specs.messages.Sends socket buffers.now address.now flags io.old) io.log }
    ensures io {
        (it : specs.messages.Sends socket buffers.now address.now flags io.old io.new)
        × (result ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) it.call.result)
    }
{
    let count = buffers.len();
    let list = buffers.as_ptr() as *mut u8;
    let size = address.len();
    let start = address.as_ptr() as *mut u8;
    let peer = if size == 0 {
        intrinsics::with_addr(start, 0)
    } else {
        start
    };
    let zero = intrinsics::with_addr(list, 0);
    let header: Header = [
        peer,
        intrinsics::with_addr(list, size),
        list,
        intrinsics::with_addr(list, count),
        zero,
        zero,
        zero,
    ];
    decode(unsafe { intrinsics::sendmsg(socket, &raw const header, flags) })
}

/// `read_vectored`, with any of Linux's `MSG_` flags but `MSG_OOB`, `MSG_TRUNC`, `MSG_SOCK_DEVMEM` and the top
/// bit. It writes the peer's address, if there is one, to the start of `address`. What doesn't fit of a
/// datagram is lost, and an empty one gives 0.
#[partial]
#[unconfined]
pub fn receive_message(
    socket: u32,
    buffers: &mut [IoSliceMut<'_>],
    address: &mut [u8],
    flags: u32,
) -> result::Result<Received, Errno>
    requires { length address.old ≤ 128 × (specs.messages.allows_flags "recvmsg" flags ≡ true) × length buffers.old ≤ 1024 }
    ensures same_rooms { specs.vectored.AreSame buffers.old buffers.new }
    ensures same_length { length address.new ≡ length address.old }
    ensures at_most { (count : ℕ) → specs.messages.map_ok result (λ it. it.count) ≡ Ok count → count ≤ length (specs.vectored.contents buffers.old) }
    panics_only_if { ⊥ }

    always io { specs.io.Own (specs.messages.Receives socket (specs.vectored.sizes buffers.old) (length address.old) flags io.old) io.log }
    ensures io {
        (it : specs.messages.Receives socket (specs.vectored.sizes buffers.old) (length address.old) flags io.old io.new)
        × specs.vectored.StartWith buffers.new it.call
        × specs.messages.HoldsAddress (length address.old) address.new it.call
        × (specs.messages.map_ok result (λ it. it.count) ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) it.call.result)
    }
{
    let count = buffers.len();
    let list = buffers.as_mut_ptr() as *mut u8;
    let size = address.len();
    let start = address.as_mut_ptr();
    let peer = if size == 0 {
        intrinsics::with_addr(start, 0)
    } else {
        start
    };
    let zero = intrinsics::with_addr(list, 0);
    let mut header: Header = [
        peer,
        intrinsics::with_addr(list, size),
        list,
        intrinsics::with_addr(list, count),
        zero,
        zero,
        zero,
    ];
    let answer = unsafe { intrinsics::recvmsg(socket, &raw mut header, flags) };
    let [_, size, _, _, _, _, flags] = header;
    decode_message(answer, intrinsics::addr(size), intrinsics::addr(flags))
}

fn decode_message(
    answer: isize,
    address_size: usize,
    flags: usize,
) -> result::Result<Received, Errno>
    requires { specs.io.IsAnswer answer }
    ensures { specs.messages.map_ok result (λ it. it.count) ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) answer }
{
    match decode(answer) {
        Ok(count) => Ok(Received {
            count,
            address_size,
            flags,
        }),
        Err(error) => Err(error),
    }
}
