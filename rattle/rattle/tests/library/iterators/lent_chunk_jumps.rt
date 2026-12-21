// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn mark(chunk: Option<&mut [u8]>) -> Option<usize> {
    let chunk = chunk?;
    chunk.iter_mut().for_each(|item| *item += 10);
    Some(chunk.len())
}

fn main() {
    for len in [0, 1, 3, 6, 7] {
        for index in [0, 1, 2, len, usize::MAX] {
            let mut all = [[1u8, 2, 3, 4, 5, 6, 7]; 4];
            let [one, two, three, four] = &mut all;
            let mut chunks = one[..len].chunks_mut(3);
            let mut exact = two[..len].chunks_exact_mut(3);
            let mut back = three[..len].rchunks_mut(3);
            let mut back_exact = four[..len].rchunks_exact_mut(3);
            print!("{:?} {} {:?} ", mark(chunks.nth(index)), chunks.len(), chunks.next());
            print!("{:?} {} {:?} ", mark(exact.nth(index)), exact.len(), exact.next());
            print!("{:?} {} {:?} ", mark(back.nth(index)), back.len(), back.next());
            print!("{:?} {} {:?} ", mark(back_exact.nth(index)), back_exact.len(), back_exact.next());
            print!("{:?} {:?} ", exact.into_remainder(), back_exact.into_remainder());
            println!("{all:?}");
        }
        let mut all = [1u8, 2, 3, 4, 5, 6, 7];
        let items = &mut all[..len];
        print!("{} {:?} ", items.chunks_mut(3).count(), mark(items.chunks_mut(3).last()));
        print!("{} {:?} ", items.chunks_exact_mut(3).count(), mark(items.chunks_exact_mut(3).last()));
        print!("{} {:?} ", items.rchunks_mut(3).count(), mark(items.rchunks_mut(3).last()));
        print!("{} {:?} ", items.rchunks_exact_mut(3).count(), mark(items.rchunks_exact_mut(3).last()));
        println!("{all:?}");
    }
}
