// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn lowered(byte: u8) -> u8 {
    if (b'A'..=b'Z').contains(&byte) {
        byte + 32
    } else {
        byte
    }
}

fn main() {
    // One byte differs, at each place of each length.
    let (mut ascii, mut same, mut wrong) = (0, 0, 0);
    for len in 0..200 {
        let text: Vec<u8> = (0..len).map(|index| b"aZ[`@{m~"[index % 8]).collect();
        let upper = text.to_ascii_uppercase();
        wrong += !(text.is_ascii() && text.eq_ignore_ascii_case(&upper)) as u32;
        for place in 0..len {
            for changed in [
                0x80,
                0xff,
                text[place] ^ 0x20,
                text[place] ^ 0x80,
                text[place] ^ 1,
            ] {
                let mut other = upper.clone();
                other[place] = changed;
                let (is_ascii, is_same) = (other.is_ascii(), text.eq_ignore_ascii_case(&other));
                wrong += (is_ascii != (changed < 0x80)) as u32;
                wrong += (is_same != (lowered(changed) == lowered(text[place]))) as u32;
                ascii += is_ascii as u32;
                same += is_same as u32;
            }
        }
    }
    println!("{ascii} {same} {wrong}");

    // Each pair of bytes, in a word and in a block.
    let mut equal = [0; 2];
    for one in 0..=255 {
        for other in 0..=255 {
            equal[0] += [one; 11].eq_ignore_ascii_case(&[other; 11]) as u32;
            equal[1] += [one; 70].eq_ignore_ascii_case(&[other; 70]) as u32;
        }
    }
    println!("{equal:?} {}", b"abc".eq_ignore_ascii_case(b"abcd"));

    for text in [
        "",
        " ",
        "\t\n\x0c\r ",
        "\x0ba\x0b",
        " é ",
        "\u{a0}x\u{85}",
        "  a b\n",
        "\u{2003} \u{2003}",
    ] {
        println!("{:?} {:?} {:?}", text.trim_ascii_start(), text.trim_ascii_end(), text.trim_ascii());
        let bytes = text.as_bytes();
        println!("{:?} {:?} {:?}", bytes.trim_ascii_start(), bytes.trim_ascii_end(), bytes.trim_ascii());
    }
    let kept = (0..=255u8)
        .filter(|byte| [*byte].trim_ascii().len() == 1)
        .count();
    println!("{kept} {} {}", "né".is_ascii(), "É".eq_ignore_ascii_case("é"));
}
