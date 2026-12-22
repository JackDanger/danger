// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn mark(chunk: Option<&mut [u8]>) -> Option<usize> {
    let chunk = chunk?;
    chunk.iter_mut().for_each(|item| *item += 10);
    Some(chunk.len())
}

fn main() {
    for len in [0, 1, 3, 6, 7, 8] {
        for index in [0, 1, 2, len, usize::MAX] {
            let mut all = [[1u8, 2, 3, 4, 5, 6, 7, 8]; 4];
            let items = &all[0][..len];
            let (mut windows, mut chunks, mut exact) = (items.windows(3), items.chunks(3), items.chunks_exact(3));
            let (mut back, mut back_exact) = (items.rchunks(3), items.rchunks_exact(3));
            print!("{:?} {:?} ", windows.nth_back(index), windows.next_back());
            print!("{:?} {:?} ", chunks.nth_back(index), chunks.next_back());
            print!("{:?} {:?} ", exact.nth_back(index), exact.next_back());
            print!("{:?} {:?} ", back.nth_back(index), back.next_back());
            print!("{:?} {:?} ", back_exact.nth_back(index), back_exact.next_back());
            println!("{:?} {:?}", exact.remainder(), back_exact.remainder());

            let [one, two, three, four] = &mut all;
            let mut chunks = one[..len].chunks_mut(3);
            let mut exact = two[..len].chunks_exact_mut(3);
            let mut back = three[..len].rchunks_mut(3);
            let mut back_exact = four[..len].rchunks_exact_mut(3);
            print!("{:?} {} {:?} ", mark(chunks.nth_back(index)), chunks.len(), chunks.next_back());
            print!("{:?} {} {:?} ", mark(exact.nth_back(index)), exact.len(), exact.next_back());
            print!("{:?} {} {:?} ", mark(back.nth_back(index)), back.len(), back.next_back());
            print!("{:?} {} {:?} ", mark(back_exact.nth_back(index)), back_exact.len(), back_exact.next_back());
            println!("{all:?}");
        }
    }
}
