// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    // Each length and each byte at each place, between bytes that have to stay as they are.
    let (mut changed, mut wrong) = (0, 0);
    for len in 0..140 {
        for shift in 0..=255u8 {
            let old: Vec<u8> = (0..len + 2)
                .map(|index| (index as u8).wrapping_mul(7).wrapping_add(shift))
                .collect();
            let (mut lower, mut upper) = (old.clone(), old.clone());
            lower[1..len + 1].make_ascii_lowercase();
            upper[1..len + 1].make_ascii_uppercase();
            for place in 0..len + 2 {
                let (byte, is_inside) = (old[place], place != 0 && place != len + 1);
                let is_capital = is_inside && (b'A'..=b'Z').contains(&byte);
                let is_small = is_inside && (b'a'..=b'z').contains(&byte);
                wrong += (lower[place] != if is_capital { byte + 32 } else { byte }) as u32;
                wrong += (upper[place] != if is_small { byte - 32 } else { byte }) as u32;
                changed += (is_capital || is_small) as u32;
            }
        }
    }
    println!("{changed} {wrong}");
    println!("{}", "Zoë [@`{] and Ångström at AZaz, Ñandú".to_ascii_lowercase());
    println!("{}", "Zoë [@`{] and Ångström at AZaz, Ñandú".to_ascii_uppercase());

    // Characters of each width, so that they cross each block's end.
    let characters = ['a', 'é', '\u{7f}', '\u{80}', '€', '\u{ffff}', '\u{10ffff}'];
    let (mut counted, mut miscounted) = (0, 0);
    for first in 0..7 {
        let mut text = String::new();
        for count in 0..150 {
            miscounted += (text.chars().count() != count) as u32;
            counted += text.chars().count();
            text.push(characters[(first + count * count) % 7]);
        }
    }
    println!("{counted} {miscounted}");

    // One match, at each place of each length.
    let mut misplaced = 0;
    for len in 1..140 {
        for place in 0..len {
            let mut text = vec![b'a'; len];
            text[place] = b'#';
            let text = String::from_utf8(text).unwrap();
            misplaced += (text.find('#') != Some(place) || text.rfind('#') != Some(place)) as u32;
            misplaced += (text.find('"').is_some() || text.rfind('$').is_some()) as u32;
        }
    }
    println!("{misplaced}");
}
