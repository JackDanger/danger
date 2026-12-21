//! Tests whether the file `in` can be opened, with raw calls and a claim about them.

use std::os::linux;

const O_NOCTTY: u32 = 0x100;

#[never_panics]
fn main() -> u8
    always io { specs.Own specs.Probing io.log }
    ensures io { specs.Exits result (specs.all_calls io.log) }
{
    let answer = linux::open(&[b'i', b'n', 0], O_NOCTTY, 0);
    if answer < 0 {
        return 1;
    }
    unsafe { linux::close(answer as u32) };
    0
}
