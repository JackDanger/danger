// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn mix(digest: u64, value: u64) -> u64 {
    digest.wrapping_mul(1_099_511_628_211).wrapping_add(value)
}

fn main() {
    for plane in 0..17u32 {
        let (mut classes, mut cases, mut escaped) = (0u64, 0u64, 0u32);
        for character in (plane << 16..(plane + 1) << 16).filter_map(char::from_u32) {
            let tests = [
                character.is_alphabetic(),
                character.is_numeric(),
                character.is_alphanumeric(),
                character.is_lowercase(),
                character.is_uppercase(),
            ];
            classes = tests
                .iter()
                .fold(classes, |digest, test| mix(digest, *test as u64));
            let others = character.to_lowercase().chain(character.to_uppercase());
            cases = others.fold(cases, |digest, other| mix(digest, other as u64));
            escaped += (character.escape_debug().len() > 1) as u32;
        }
        println!("{plane} {classes:016x} {cases:016x} {escaped}");
    }

    // Whether a sigma ends a word depends on what is cased and what is passed over.
    let finals = ('\u{80}'..='\u{3000}')
        .filter(|it| format!("{it}Σ").to_lowercase().ends_with('ς'))
        .count();
    let inner = ('\u{80}'..='\u{3000}')
        .filter(|it| format!("aΣ{it}a").to_lowercase().starts_with("aσ"))
        .count();
    println!("{finals} {inner}");
}
