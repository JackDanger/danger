// Modified by Anthropic, 2026-12-14

//! Reading a descriptor to its end, with no copy and no zeroing.

use crate::io::{self, DEFAULT_CAPACITY, Errno, filling};
use crate::vec::Vec;

const INTERRUPTED: u16 = 4;

/// Appends all that is left. On an error, what was read so far stays.
#[partial]
#[never_panics]
#[unconfined]
pub(crate) fn read_to_end(file: u32, bytes: &mut Vec<u8>) -> Result<usize, Errno>
    ensures { specs.streams.AppendsRest tt bytes.old bytes.new (specs.io.described result λ errno. errno.field-0) tt }

    always io { specs.io.Own (specs.descriptors.IsReading file io.old) io.log }
    ensures io {
        specs.descriptors.ReadsRest file io.old bytes.old bytes.new (specs.io.described result λ errno. errno.field-0) io.new
    }
{
    let (start, first_capacity) = (bytes.len(), bytes.capacity());
    loop {
        let answer = if bytes.len() == first_capacity {
            probe(file, bytes)
        } else {
            read_more(file, bytes)
        };
        match answer {
            Ok(0) => return Ok(bytes.len() - start),
            Ok(_) | Err(Errno(INTERRUPTED)) => {}
            Err(errno) => return Err(errno),
        }
    }
}

/// The vector may be just the right size, so this grows it only if there is more.
#[partial]
#[never_panics]
#[unconfined]
fn probe(file: u32, bytes: &mut Vec<u8>) -> Result<usize, Errno>
    ensures { specs.streams.Appends bytes.old bytes.new (specs.io.described result λ errno. errno.field-0) }

    always io { specs.io.Own (specs.descriptors.ReadsSome file io.old) io.log }
    ensures io {
        specs.descriptors.AppendsRead file io.old bytes.old bytes.new (specs.io.described result λ errno. errno.field-0) io.new
    }
{
    let mut few = [0; 32];
    let count = io::read(file, &mut few)?;
    bytes.extend_from_bytes(few.split_at(count).0);
    Ok(count)
}

#[partial]
#[never_panics]
#[unconfined]
fn read_more(file: u32, bytes: &mut Vec<u8>) -> Result<usize, Errno>
    ensures { specs.streams.Appends bytes.old bytes.new (specs.io.described result λ errno. errno.field-0) }

    always io { specs.io.Own (specs.descriptors.ReadsSome file io.old) io.log }
    ensures io {
        specs.descriptors.AppendsRead file io.old bytes.old bytes.new (specs.io.described result λ errno. errno.field-0) io.new
    }
{
    if bytes.len() == bytes.capacity() {
        bytes.reserve(DEFAULT_CAPACITY);
    }
    io::decode(filling::read(bytes, file))
}
