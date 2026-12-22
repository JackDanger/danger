// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading and writing a list of buffers in one system call.

pub(super) mod lists;
mod slices;

use core::marker::{Owns, PhantomData};
use core::result;
use crate::intrinsics;
use crate::io::{Errno, decode};

/// Linux refuses a longer list.
const MAX_BUFFERS: usize = 1024;

/// A `&[u8]`, laid out as Linux reads it. A contract sees its bytes.
#[repr(C)]
pub struct IoSlice<'a> {
    /// It points to the bytes, and its type only holds the lifetime. Its address is 0 if there are no bytes,
    /// since Linux may reject an empty slice's.
    start: *const PhantomData<&'a [u8]>,
    size: usize,
}

unsafe impl<'a> Owns for IoSlice<'a> {
    ghost Value = { List ℕ };

    ghost decode = { specs.vectored.decode_shared };

    ghost definition = { specs.vectored.shared_definition Self-mir lifetime-a };
}

unsafe impl Send for IoSlice<'_> {}

unsafe impl Sync for IoSlice<'_> {}

impl<'a> IoSlice<'a> {
    pub fn new(bytes: &'a [u8]) -> IoSlice<'a>
        ensures { result ≡ bytes.now }
    {
        let size = bytes.len();
        let start = bytes.as_ptr() as *const PhantomData<&'a [u8]>;
        if size == 0 {
            return IoSlice {
                start: intrinsics::with_addr(start, 0),
                size,
            };
        }
        IoSlice { start, size }
    }
}

impl Copy for IoSlice<'_> {}

impl Clone for IoSlice<'_> {
    ghost is_clone = { specs.clone.Equal };
    ghost exact = { specs.clone.always };

    #[inline]
    fn clone(&self) -> Self {
        *self
    }
}

/// The same for a `&mut [u8]`. A contract sees that reference.
#[repr(C)]
pub struct IoSliceMut<'a> {
    start: *const PhantomData<&'a mut [u8]>,
    size: usize,
}

unsafe impl<'a> Owns for IoSliceMut<'a> {
    ghost Value = { specs.vectored.Room };

    ghost decode = { specs.vectored.decode_mutable };

    ghost definition = { specs.vectored.mutable_definition Self-mir lifetime-a };
}

unsafe impl Send for IoSliceMut<'_> {}

unsafe impl Sync for IoSliceMut<'_> {}

impl<'a> IoSliceMut<'a> {
    pub fn new(buffer: &'a mut [u8]) -> IoSliceMut<'a>
        ensures { result ≡ buffer }
    {
        let size = buffer.len();
        let start = buffer.as_mut_ptr() as *const PhantomData<&'a mut [u8]>;
        if size == 0 {
            return IoSliceMut {
                start: intrinsics::with_addr(start, 0),
                size,
            };
        }
        IoSliceMut { start, size }
    }
}

unsafe impl<#[may_dangle] 'a, level l> Drop<l> for IoSliceMut<'a> logic l {
    ghost dropped = { λ it. Lift {0, l} (it.new ≡ it.old) };

    fn drop(&mut self);
}

/// Fills the buffers in order, as `read` fills one, and returns how many bytes that was. It makes one call,
/// which uses only the first 1024 buffers. So it also returns 0 if those are all empty.
/// The rest of the buffers may change too, even on an error.
#[partial]
#[unconfined]
pub fn read_vectored(file: u32, buffers: &mut [IoSliceMut<'_>]) -> result::Result<usize, Errno>
    ensures same_rooms { specs.vectored.AreSame buffers.old buffers.new }
    ensures at_most { (count : ℕ) → result ≡ Ok count → count ≤ length (specs.vectored.contents buffers.old) }
    panics_only_if { ⊥ }

    always io { specs.io.Own (specs.io.ReadsList file (specs.vectored.sizes (take 1024 buffers.old)) io.old) io.log }
    ensures io {
        (it : specs.io.ReadsList file (specs.vectored.sizes (take 1024 buffers.old)) io.old io.new)
        × specs.vectored.StartWith buffers.new it.call
        × (result ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) it.call.result)
    }
{
    let count = usable(buffers.len());
    decode(unsafe { intrinsics::readv(file, buffers.as_mut_ptr(), count) })
}

/// Writes the start of the buffers' bytes, in order, and returns how many that was. It makes one call, which
/// uses only the first 1024 buffers.
#[partial]
#[unconfined]
pub fn write_vectored(file: u32, buffers: &[IoSlice<'_>]) -> result::Result<usize, Errno>
    ensures { (count : ℕ) → result ≡ Ok count → count ≤ length (specs.io.joined buffers.now) }
    panics_only_if { ⊥ }

    always io { specs.io.Own (specs.io.WritesList file (take 1024 buffers.now) io.old) io.log }
    ensures io {
        (it : specs.io.WritesList file (take 1024 buffers.now) io.old io.new)
        × (result ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) it.call.result)
    }
{
    let count = usable(buffers.len());
    decode(unsafe { intrinsics::writev(file, buffers.as_ptr(), count) })
}

/// `read_vectored`, from this offset. It doesn't move the file's cursor.
#[partial]
#[unconfined]
pub fn read_vectored_at(
    file: u32,
    buffers: &mut [IoSliceMut<'_>],
    offset: usize,
) -> result::Result<usize, Errno>
    ensures same_rooms { specs.vectored.AreSame buffers.old buffers.new }
    ensures at_most { (count : ℕ) → result ≡ Ok count → count ≤ length (specs.vectored.contents buffers.old) }
    panics_only_if { ⊥ }

    always io { specs.io.Own (specs.io.Scatters "preadv" file [ offset ] (specs.vectored.sizes (take 1024 buffers.old)) io.old) io.log }
    ensures io {
        (it : specs.io.Scatters "preadv" file [ offset ] (specs.vectored.sizes (take 1024 buffers.old)) io.old io.new)
        × specs.vectored.StartWith buffers.new it.call
        × (result ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) it.call.result)
    }
{
    let count = usable(buffers.len());
    decode(unsafe { intrinsics::preadv(file, buffers.as_mut_ptr(), count, offset) })
}

/// `write_vectored`, with an offset. The contract says only what was asked: Linux ignores the offset if the
/// file was opened to append.
#[partial]
#[unconfined]
pub fn write_vectored_at(
    file: u32,
    buffers: &[IoSlice<'_>],
    offset: usize,
) -> result::Result<usize, Errno>
    ensures { (count : ℕ) → result ≡ Ok count → count ≤ length (specs.io.joined buffers.now) }
    panics_only_if { ⊥ }

    always io { specs.io.Own (specs.io.Gathers "pwritev" file [ offset ] (take 1024 buffers.now) io.old) io.log }
    ensures io {
        (it : specs.io.Gathers "pwritev" file [ offset ] (take 1024 buffers.now) io.old io.new)
        × (result ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) it.call.result)
    }
{
    let count = usable(buffers.len());
    decode(unsafe { intrinsics::pwritev(file, buffers.as_ptr(), count, offset) })
}

/// `read_vectored_at`, with Linux's `RWF_` flags. An offset of `usize::MAX` uses the cursor, and moves it.
#[partial]
#[unconfined]
pub fn read_vectored_with(
    file: u32,
    buffers: &mut [IoSliceMut<'_>],
    offset: usize,
    flags: u32,
) -> result::Result<usize, Errno>
    requires { flags < 0x200 }
    ensures same_rooms { specs.vectored.AreSame buffers.old buffers.new }
    ensures at_most { (count : ℕ) → result ≡ Ok count → count ≤ length (specs.vectored.contents buffers.old) }
    panics_only_if { ⊥ }

    always io { specs.io.Own (specs.io.Scatters "preadv2" file [ offset, 0, flags ] (specs.vectored.sizes (take 1024 buffers.old)) io.old) io.log }
    ensures io {
        (it : specs.io.Scatters "preadv2" file [ offset, 0, flags ] (specs.vectored.sizes (take 1024 buffers.old)) io.old io.new)
        × specs.vectored.StartWith buffers.new it.call
        × (result ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) it.call.result)
    }
{
    let count = usable(buffers.len());
    decode(unsafe { intrinsics::preadv2(file, buffers.as_mut_ptr(), count, offset, 0, flags) })
}

/// `write_vectored_at`, with Linux's `RWF_` flags. An offset of `usize::MAX` uses the cursor, and `RWF_APPEND`
/// writes at the end whatever the offset. At the cursor and with no flags, it is just `write_vectored`.
#[partial]
#[unconfined]
pub fn write_vectored_with(
    file: u32,
    buffers: &[IoSlice<'_>],
    offset: usize,
    flags: u32,
) -> result::Result<usize, Errno>
    requires { flags < 0x200 }
    ensures { (count : ℕ) → result ≡ Ok count → count ≤ length (specs.io.joined buffers.now) }
    panics_only_if { ⊥ }

    always io { specs.io.Own (specs.io.WritesWith file offset flags (take 1024 buffers.now) io.old) io.log }
    ensures io {
        (it : specs.io.WritesWith file offset flags (take 1024 buffers.now) io.old io.new)
        × (result ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) it.call.result)
    }
{
    if offset as u64 == u64::MAX && flags == 0 {
        return write_vectored(file, buffers);
    }
    write_with_options(file, buffers, offset, flags)
}

/// At the cursor it needs a flag, since the form with none is kept for panics.
#[partial]
#[unconfined]
fn write_with_options(
    file: u32,
    buffers: &[IoSlice<'_>],
    offset: usize,
    flags: u32,
) -> result::Result<usize, Errno>
    requires { flags < 0x200 × (offset < 0xffff_ffff_ffff_ffff ⊎ 0 < flags) }
    ensures { (count : ℕ) → result ≡ Ok count → count ≤ length (specs.io.joined buffers.now) }
    panics_only_if { ⊥ }

    always io { specs.io.Own (specs.io.Gathers "pwritev2" file [ offset, 0, flags ] (take 1024 buffers.now) io.old) io.log }
    ensures io {
        (it : specs.io.Gathers "pwritev2" file [ offset, 0, flags ] (take 1024 buffers.now) io.old io.new)
        × (result ≡ specs.io.decode Ok (λ error. Err (record { field-0 = error })) it.call.result)
    }
{
    let count = usable(buffers.len());
    decode(unsafe { intrinsics::pwritev2(file, buffers.as_ptr(), count, offset, 0, flags) })
}

pub(crate) fn usable(count: usize) -> usize
    ensures { result ≡ min 1024 count }
{
    if count < MAX_BUFFERS {
        count
    } else {
        MAX_BUFFERS
    }
}
