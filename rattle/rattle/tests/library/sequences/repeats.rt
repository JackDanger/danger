// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::collections::HashMap;
use std::io::{Cursor, Read, Seek, SeekFrom, Write};

fn main() {
    // Counts around each doubling, and past the longest copy.
    for count in [0, 1, 2, 3, 7, 8, 9, 16, 17, 100, 3000] {
        let numbers = [1u16, 2, 3].repeat(count);
        let is_right = numbers
            .iter()
            .enumerate()
            .all(|(index, number)| *number as usize == index % 3 + 1);
        let text = "é-".repeat(count);
        let mut bytes = vec![0; count];
        std::io::repeat(7).read_exact(&mut bytes).unwrap();
        let sum: usize = bytes.iter().map(|byte| *byte as usize).sum();
        println!("{count}: {} {is_right} {} {} {sum}", numbers.len(), text.len(), text.matches('é').count());
    }
    println!("{:?} {:?} {}", [0u8; 0].repeat(5), "".repeat(9), [(); 3].repeat(4).len());

    let mut cursor = Cursor::new(vec![9]);
    cursor.seek(SeekFrom::Start(20)).unwrap();
    cursor.write_all(&[1]).unwrap();
    println!("{:?}", cursor.get_ref());

    let mut map: HashMap<u32, u32> = (0..500).map(|key| (key, key)).collect();
    map.clear();
    map.insert(3, 4);
    println!("{} {:?} {:?}", map.len(), map.get(&3), map.get(&499));
}
