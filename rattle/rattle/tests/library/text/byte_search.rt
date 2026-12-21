// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

/// The same search, one byte at a time.
fn expected(text: &str, wanted: char) -> Option<usize> {
    text.char_indices().find(|(_, c)| *c == wanted).map(|(index, _)| index)
}

/// Each filler is a byte or a bit away from the one that is sought, or has its high bit set.
fn check(wanted: char, filler: char) -> usize {
    let mut checked = 0;
    for len in 0..140 {
        for place in 0..=len {
            let mut whole = String::new();
            for index in 0..len {
                whole.push(if index == place || index == place + 9 { wanted } else { filler });
            }
            for skipped in [0, 1, 3, 7, 8] {
                let Some(text) = whole.get(skipped * filler.len_utf8()..) else {
                    continue;
                };
                if text.find(wanted) != expected(text, wanted) {
                    println!("{wanted:?} among {filler:?}: {len} {place} {skipped} gives {:?}", text.find(wanted));
                }
                checked += 1;
            }
        }
    }
    checked
}

fn main() {
    for (wanted, filler) in [('a', 'b'), ('a', '`'), ('\0', '\u{1}'), ('\u{1}', '\0'), ('\u{7f}', 'é'), ('é', 'a')] {
        println!("{wanted:?} {filler:?} {}", check(wanted, filler));
    }
    println!("{}", check('é', 'è'));

    let long = "x".repeat(5000) + "," + &"y".repeat(33) + ",,z";
    println!("{:?}", long.match_indices(',').map(|(index, _)| index).collect::<Vec<_>>());
    println!("{:?}", long.split(',').map(str::len).collect::<Vec<_>>());
    println!("{:?} {:?} {}", long.find(",z"), long.find('w'), long.contains("yy,"));
}
