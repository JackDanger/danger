// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

/// Folds both fields of each result into one number.
fn mix(sum: u64, bytes: &[u8]) -> u64 {
    let (valid, len) = match std::str::from_utf8(bytes) {
        Ok(text) => (text.len(), 7),
        Err(error) => (error.valid_up_to(), error.error_len().unwrap_or(5)),
    };
    sum.wrapping_mul(1_000_003).wrapping_add(valid as u64 * 8 + len as u64)
}

fn mix_chunks(mut sum: u64, bytes: &[u8]) -> u64 {
    for chunk in bytes.utf8_chunks() {
        sum = sum.wrapping_mul(1_000_003).wrapping_add(chunk.valid().len() as u64 * 8 + chunk.invalid().len() as u64);
    }
    sum
}

const EDGES: [u8; 22] = [
    0x00, 0x7f, 0x80, 0x8f, 0x90, 0x9f, 0xa0, 0xbf, 0xc0, 0xc1, 0xc2, 0xdf, 0xe0, 0xe1, 0xec, 0xed, 0xee, 0xef,
    0xf0, 0xf1, 0xf4, 0xf5,
];

const FAULTS: [&[u8]; 14] = [
    b"\x80",
    b"\xff",
    b"\xc0\x80",
    b"\xc3",
    b"\xe0\x9f\xbf",
    b"\xe2",
    b"\xe2\x82",
    b"\xed\xa0\x80",
    b"\xf0\x8f\xbf\xbf",
    b"\xf0",
    b"\xf0\x9f",
    b"\xf0\x9f\x98",
    b"\xf4\x90\x80\x80",
    b"\xf0\x9f\x98\x80\x80",
];

fn main() {
    for fault in FAULTS {
        let followed = [b"ab".as_slice(), fault, b"c".as_slice()].concat();
        println!("{:?} {:?}", std::str::from_utf8(fault), std::str::from_utf8(&followed));
    }

    let mut sum = 0;
    for first in 0..=255u8 {
        for second in 0..=255u8 {
            sum = mix(sum, &[first, second]);
        }
    }
    println!("every pair {sum}");

    for first in EDGES {
        for second in EDGES {
            for third in EDGES {
                sum = mix(sum, &[first, second, third]);
                for fourth in EDGES {
                    sum = mix_chunks(mix(sum, &[first, second, third, fourth]), &[first, second, third, fourth]);
                }
            }
        }
    }
    println!("edges {sum}");

    // A fault at each position of each kind of text, with and without more after it.
    for filler in ["a", "é", "€", "😀", "aé€😀", "aaaaaaaaaaaaaaaaaaaé"] {
        let text = filler.repeat(80);
        for start in 0..4 {
            for end in start..start + 71 {
                let front = &text.as_bytes()[start..end];
                sum = mix_chunks(mix(sum, front), front);
                for fault in FAULTS {
                    let ended = [front, fault].concat();
                    let followed = [front, fault, &text.as_bytes()[..40]].concat();
                    sum = mix_chunks(mix(mix(sum, &ended), &followed), &followed);
                }
            }
        }
        println!("{filler} {sum}");
    }

    let mut all = String::new();
    all.extend(('\0'..=char::MAX).step_by(97));
    println!("{} {}", all.len(), mix(0, all.as_bytes()));
    println!("{:?}", String::from_utf8_lossy(b"\xf0\x9f\x98aaaaaaaaaaaaaaaa\xed\xa0\x80\xe2\x82\xacb\xe2\x82"));
    println!("{}", b"".utf8_chunks().count());
}
