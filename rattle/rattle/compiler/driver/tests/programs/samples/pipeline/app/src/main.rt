// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Numbers go through a stage that counts their steps to 1, and are grouped by that count.

use library::{List, Output, Pipe, Random, Tree, mix, receive, run_three, send, stage};

#[derive(Clone, Copy)]
struct Counted {
    number: u32,
    steps: u64,
}

fn count_steps(number: u32) -> Option<Counted> {
    if number % 5 == 0 {
        return None;
    }
    let (mut value, mut steps) = (number as u64, 0);
    while value != 1 {
        value = if value % 2 == 0 { value / 2 } else { 3 * value + 1 };
        steps += 1;
    }
    Some(Counted { number, steps })
}

async fn produce(pipe: &Pipe<u32>, count: u32) -> u64 {
    let mut random = Random::new(23);
    let mut left = count;
    while left > 0 {
        send(pipe, 1 + random.below(100000) as u32).await;
        left -= 1;
    }
    pipe.close();
    0
}

fn append(all: &mut List<u32>, more: List<u32>) {
    more.each(|number: &u32| all.push(*number));
}

async fn collect(pipe: &Pipe<Counted>, groups: &mut Tree<u64, List<u32>>) -> u64 {
    let mut count = 0;
    while let Some(it) = receive(pipe).await {
        groups.insert(it.steps, List::filled(it.number, 1), append);
        count += 1;
    }
    count << 20
}

fn main() -> u8 {
    let (numbers, counted) = (Pipe::new(), Pipe::new());
    let mut groups = Tree::new();
    let (sum, rounds) = run_three(
        produce(&numbers, 2000),
        stage(&numbers, &counted, count_steps),
        collect(&counted, &mut groups),
    );

    let (mut keys, mut check) = (0, 0);
    groups.each(&mut |steps: &u64, group: &List<u32>| {
        keys += 1;
        check = group.fold(mix(check ^ *steps), |sum: u64, number: &u32| mix(sum ^ *number as u64));
    });

    let mut output = Output::new();
    output.line(b'k', sum >> 20);
    output.line(b'd', sum % (1 << 20));
    output.line(b'r', rounds);
    output.line(b'g', keys);
    output.line(b'c', check);
    if output.finish() { groups.height() as u8 } else { 255 }
}
