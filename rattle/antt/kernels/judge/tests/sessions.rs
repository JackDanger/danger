// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sessions of frames, each with the answer that is due (tests/sessions.txt).

use antt_judge::Kernel;
use std::collections::HashMap;

fn number(r: &mut &[u8]) -> u64 {
    let end = r.iter().position(|&b| b < 128).expect("a number");
    let n = (r[..=end].iter().rev()).fold(0, |n, &b| n << 7 | u64::from(b & 127));
    *r = &r[end + 1..];
    n
}

/// The class, the kind or limit, and the reads.
fn words(answer: &[u8]) -> Vec<String> {
    let (class, r) = (usize::from(answer[0]), &mut &answer[1..]);
    let mut all = vec![["yes", "differ", "no", "limit"][class].to_string()];
    if class == 2 {
        let (kind, rest) = r[1..].split_at(r[0].into());
        all.push(String::from_utf8_lossy(kind).into());
        *r = rest;
    } else if class == 3 {
        all.push([(); 4].map(|()| number(r))[0].to_string());
    }
    (0..4).for_each(|_| _ = number(r));
    while !r.is_empty() {
        let (what, id) = (number(r), number(r));
        all.push(format!("{}.{id}.{}", what >> 2, what & 3));
    }
    all
}

fn sessions() {
    let (mut kernel, mut doors, mut all) = (Kernel::open(), HashMap::new(), Vec::new());
    for line in include_str!("sessions.txt").lines() {
        let [door, room, hex, "=>", ref due @ ..] = Vec::from_iter(line.split(' '))[..] else {
            (kernel, doors) = (Kernel::open(), HashMap::new());
            continue;
        };
        let again = |n: &str| all[n.parse::<usize>().expect("a frame")];
        all.push(hex.strip_prefix('@').map_or(hex, again));
        let hex = all[all.len() - 1].replace('L', "8080802080808010");
        let byte = |at| u8::from_str_radix(&hex[at..at + 2], 16).expect("a byte");
        let frame = Vec::from_iter((0..hex.len()).step_by(2).map(byte));
        doors.remove("-");
        let door = doors.entry(door).or_insert_with(|| kernel.connect());
        let mut answer = Vec::new();
        let floor = (&raw const answer) as usize - room.parse().unwrap_or(32 << 20);
        let said = match door.exchange(&frame, floor, &mut answer) {
            true => words(&answer),
            false if answer.is_empty() => vec!["false".into()],
            false => vec!["broke".into()],
        };
        let has = |word: &&str| said.iter().any(|it| it == word);
        assert!(said[0] == due[0] && due.iter().all(has), "{line}: {said:?}");
    }
}

#[test]
#[cfg_attr(
    any(antt_plain_way, antt_lower_at_once),
    ignore = "these builds meet other limits"
)]
fn each_frame_gets_the_answer_that_is_due() {
    let thread = std::thread::Builder::new().stack_size(64 << 20);
    assert!(thread.spawn(sessions).is_ok_and(|it| it.join().is_ok()));
}
