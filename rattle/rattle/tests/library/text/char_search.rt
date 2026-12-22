// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

/// Each filler shares bytes with the character that is sought.
fn check(wanted: char, fillers: &[char]) -> usize {
    let mut checked = 0;
    for len in 0..75 {
        for place in 0..=len {
            let mut text = String::new();
            for index in 0..len {
                text.push(if index == place || index == place + 5 {
                    wanted
                } else {
                    fillers[index % fillers.len()]
                });
            }
            let places: Vec<usize> = text
                .char_indices()
                .filter(|(_, c)| *c == wanted)
                .map(|(index, _)| index)
                .collect();
            let forward: Vec<usize> = text.match_indices(wanted).map(|(index, _)| index).collect();
            let mut backward: Vec<usize> = text
                .rmatch_indices(wanted)
                .map(|(index, _)| index)
                .collect();
            backward.reverse();
            let ends = (text.find(wanted), text.rfind(wanted));
            if forward != places
                || backward != places
                || ends != (places.first().copied(), places.last().copied())
            {
                println!("{wanted:?} in {text:?} gives {forward:?} {backward:?} {ends:?}");
            }
            checked += 1;
        }
    }
    checked
}

fn main() {
    println!("{}", check('#', &['a', '"']));
    println!("{}", check('\0', &['\u{1}', '\u{80}']));
    println!("{}", check('й', &['и', 'ѹ', '¹']));
    println!("{}", check('€', &['₭', '¬', 'ꂬ', 'x']));
    println!("{}", check('😀', &['😁', '🙀', '\u{2f600}', 'À', '\u{600}']));
    println!("{}", check('\u{10ffff}', &['\u{ffff}', '\u{7ff}', '\u{10fffe}']));

    let long = "й".repeat(3000) + "ѹ" + &"и".repeat(3000);
    println!("{:?} {:?} {:?}", long.find('ѹ'), long.rfind('ѹ'), long.rfind('#'));
    println!("{:?} {:?}", long.find('и'), long.rfind('й'));
    println!("{:?}", "a€€b€".rsplit('€').collect::<Vec<_>>());
    println!("{:?} {:?}", "¬".find('€'), "¬".rfind('€'));
    println!("{:?} {:?}", "a,b,c".split_once(','), "a,b,c".rsplit_once(','));
}
