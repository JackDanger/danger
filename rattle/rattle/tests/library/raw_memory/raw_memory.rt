// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::alloc::{self, Layout};
use std::mem::{self, ManuallyDrop, MaybeUninit};
use std::ptr::{self, NonNull};

#[derive(Debug)]
struct Loud(u8);

impl Drop for Loud {
    fn drop(&mut self) {
        println!("dropped {}", self.0);
    }
}

fn pointers() {
    let mut words = [1u32, 2, 3, 4];
    let first = words.as_mut_ptr();
    unsafe {
        let last = first.add(3);
        first.swap(last);
        println!("{} {}", last.sub(1).replace(9), first.cast_const().offset_from(last));
        first.offset(1).copy_from(first, 2);

        let odd = first.cast::<u8>().add(1).cast::<u16>();
        odd.write_unaligned(0x102);
        println!("{} {} {:?}", odd.read_unaligned(), odd.is_aligned(), last.byte_sub(4).as_ref());
        last.write_bytes(1, 1);
        ptr::swap_nonoverlapping(first, first.add(2), 2);
        *NonNull::new(last).unwrap().as_mut() += NonNull::from(&7).read();
    }
    println!("{words:?} {} {}", ptr::null::<u8>().is_null(), NonNull::<u64>::dangling().as_ptr().addr());
    println!("{} {}", ptr::eq(&words[0], &words[0]), ptr::eq(ptr::addr_of!(words[0]), &words[1]));
}

fn rooms() {
    let mut rooms = [MaybeUninit::<u16>::uninit(); 2];
    rooms[1].write(5);
    let (mut filled, _leaked) = (MaybeUninit::new(Loud(1)), MaybeUninit::new(Loud(2)));
    let (mut taken, mut ended) = (ManuallyDrop::new(Loud(3)), ManuallyDrop::new(Loud(4)));
    unsafe {
        println!("{} {:?} {:?}", rooms[1].assume_init(), filled.assume_init_ref(), ManuallyDrop::take(&mut taken));
        filled.assume_init_drop();
        ManuallyDrop::drop(&mut ended);
        println!("{} {:?}", mem::transmute::<[u8; 4], u32>([1, 2, 0, 0]), mem::zeroed::<(u64, bool)>());
    }
}

fn blocks() {
    let (pair, offset) = Layout::new::<u8>().extend(Layout::array::<u32>(3).unwrap()).unwrap();
    println!("{} {offset} {:?}", pair.size(), pair.align_to(64).unwrap().pad_to_align());
    println!("{:?} {}", Layout::from_size_align(1, 3), Layout::array::<u16>(1 << 62).unwrap_err());

    let mut grown = unsafe {
        let block = alloc::alloc_zeroed(pair);
        block.write(7);
        alloc::dealloc(alloc::alloc(pair), pair);
        Vec::from_raw_parts(alloc::realloc(block, pair, 24).cast::<u32>(), 4, 6)
    };
    grown.spare_capacity_mut()[0].write(8);
    unsafe {
        grown.as_mut_ptr().add(5).write(9);
        grown.set_len(6);
    }
    println!("{grown:?}");
}

fn main() {
    pointers();
    rooms();
    blocks();
}
