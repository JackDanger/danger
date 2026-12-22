// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    let texts = [
        "\u{301}",
        "\u{301}\u{301}",
        "e\u{301}",
        "\n\u{300}\u{34e}\u{34f}\u{350}\u{36f}\u{370}",
        "a\u{2ff}\u{5be}\u{5bf}\u{5c0}",
        "a\u{200c}\u{fe0f}\u{e0100}\u{ad}\u{378}",
        "a\u{1e944}\u{1e94a}\u{1e94b}\u{10ffff}",
        "\u{9be}'\u{9be}\"\0\u{7f}",
    ];
    for text in texts {
        let shown = text.escape_debug().to_string();
        println!("{} {}", shown.escape_default(), text.escape_debug().count());
    }

    // Every character, alone and after another.
    let (mut alone, mut inside, mut hash) = (0, 0, 0u64);
    for c in (0..0x11_0000).filter_map(char::from_u32) {
        let mut bytes = [b'a'; 5];
        let len = c.encode_utf8(&mut bytes[1..]).len();
        let text = std::str::from_utf8(&bytes[..len + 1]).unwrap();
        let (first, later) = (text[1..].escape_debug().count(), text.escape_debug().count() - 1);
        alone += (first == 1) as u32;
        inside += (later == 1) as u32;
        hash = hash.wrapping_mul(31).wrapping_add((first * 16 + later) as u64);
    }
    println!("{alone} {inside} {hash:x}");
}
