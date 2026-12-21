// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    // Characters of each width, so that they cross each block's end.
    let characters = ['a', 'é', '\u{7f}', '\u{80}', '€', '\u{ffff}', '\u{10ffff}'];
    let (mut found, mut wrong) = (0, 0);
    for first in 0..7 {
        let mut all = Vec::new();
        for count in 0..120 {
            let text: String = all.iter().collect();
            for index in 0..count + 40 {
                let mut rest = text.chars();
                let character = rest.nth(index);
                let after: String = all.iter().skip(index + 1).collect();
                wrong += (character != all.get(index).copied() || rest.as_str() != after) as u32;
                found += character.is_some() as u32;
            }
            all.push(characters[(first + count * count) % 7]);
        }
    }
    println!("{found} {wrong}");

    let text = "a".repeat(64);
    println!("{:?} {:?} {:?}", text.chars().nth(63), text.chars().nth(64), text.chars().nth(usize::MAX));
    println!("{:?} {}", "ñandú".chars().skip(4).next(), "añb€cd".chars().step_by(2).collect::<String>());
}
