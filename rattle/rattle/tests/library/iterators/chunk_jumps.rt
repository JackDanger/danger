// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    let all = [1u8, 2, 3, 4, 5, 6, 7];
    for len in [0, 1, 3, 6, 7] {
        let items = &all[..len];
        for index in [0, 1, 2, len, usize::MAX] {
            let (mut windows, mut chunks, mut exact) = (items.windows(3), items.chunks(3), items.chunks_exact(3));
            let (mut back, mut back_exact) = (items.rchunks(3), items.rchunks_exact(3));
            print!("{:?} {:?} ", windows.nth(index), windows.next());
            print!("{:?} {:?} ", chunks.nth(index), chunks.next());
            print!("{:?} {:?} ", exact.nth(index), exact.next());
            print!("{:?} {:?} ", back.nth(index), back.next());
            print!("{:?} {:?} ", back_exact.nth(index), back_exact.next());
            print!("{} {} {} {} ", windows.len(), chunks.len(), exact.len(), back.len());
            println!("{:?} {:?}", exact.remainder(), back_exact.remainder());
        }
        print!("{} {:?} ", items.windows(3).count(), items.windows(3).last());
        print!("{} {:?} ", items.chunks(3).count(), items.chunks(3).last());
        print!("{} {:?} ", items.chunks_exact(3).count(), items.chunks_exact(3).last());
        print!("{} {:?} ", items.rchunks(3).count(), items.rchunks(3).last());
        println!("{} {:?}", items.rchunks_exact(3).count(), items.rchunks_exact(3).last());
    }
}
