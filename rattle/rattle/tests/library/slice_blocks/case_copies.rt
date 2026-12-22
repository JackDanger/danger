// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    // Each length, so that a character lies across each end of a block.
    let mut wrong = 0;
    for len in 0..150 {
        let text: String = "aZé[`@{mÅ~".chars().cycle().take(len).collect();
        let upper: Vec<u8> = text.bytes().map(|byte| byte.to_ascii_uppercase()).collect();
        let lower: Vec<u8> = text.bytes().map(|byte| byte.to_ascii_lowercase()).collect();
        wrong += (text.as_bytes().to_ascii_uppercase() != upper) as u32;
        wrong += (text.as_bytes().to_ascii_lowercase() != lower) as u32;
        wrong += (text.to_ascii_uppercase().as_bytes() != upper) as u32;
        wrong += (text.to_ascii_lowercase().as_bytes() != lower) as u32;
    }
    println!("{wrong}");
    println!("{}", "Many words, 70 bytes or so, with é and Å, go by a block and a rest.".to_ascii_uppercase());
    println!("{}", "MANY WORDS THAT ARE ALL ASCII GO THE SAME WAY, BY A BLOCK AND A REST.".to_lowercase());
}
