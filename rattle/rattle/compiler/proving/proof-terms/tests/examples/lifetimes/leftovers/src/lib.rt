// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is still dropped after part of a value has moved, or one of its lifetimes has ended.

#[derive(Drop)]
enum Command {
    Quit,
    Set(Box<u8>, Box<u8>),
    Rename { from: Box<u8>, to: Box<u8> },
}

fn key(command: Command) -> Option<Box<u8>> {
    match command {
        Command::Quit => None,
        Command::Set(key, _) => Some(key),
        Command::Rename { to, .. } => Some(to),
    }
}

fn after_a_loop(command: Option<Command>, mut turns: u8) {
    if let Some(Command::Set(_, value)) = command {
        turns = *value;
    }
    while turns != 0 {
        turns = turns / 2;
    }
}

type Pair = (Box<u8>, Box<u8>);

fn nested_in_two_variants(either: Result<(Box<u8>, Option<Box<u8>>), Option<Pair>>) {
    match either {
        Err(Some((first, _))) => {}
        Ok((_, Some(second))) => {}
        _ => {}
    }
}

#[derive(Drop)]
struct Parser<'a> {
    input: &'a u8,
    output: Box<u8>,
    errors: Box<u8>,
}

fn partly_moved(text: &mut u8) {
    let parser = Parser { input: text, output: Box::new(1), errors: Box::new(0) };
    let output = parser.output;
    *text = *output;
}

fn partly_lent(text: &mut u8) {
    let parser = Parser { input: text, output: Box::new(1), errors: Box::new(0) };
    let output = &parser.output;
    *text = 0;
    *text = **output;
}

fn perhaps_moved(text: &mut u8, is_early: bool) {
    let boxed = Box::new(&*text);
    if is_early {
        drop(boxed);
    }
    *text = 0;
}

fn perhaps_set_after_a_loop(text: u8, mut turns: u8) {
    let mut boxed = Box::new(&text);
    drop(boxed);
    while turns != 0 {
        turns = turns / 2;
    }
    if text == 0 {
        boxed = Box::new(&text);
    }
}

#[derive(Drop)]
enum Only {
    Both(Box<u8>, Box<u8>),
}

fn of_one_variant(only: Only, is_wanted: bool) {
    if is_wanted {
        let Only::Both(first, _) = only;
    }
}

#[derive(Drop)]
struct Entry {
    key: Box<u8>,
    value: Box<u8>,
    depth: u8,
    ghost is_shallow: { depth < 9 },
}

fn next() -> Option<Entry> {
    None
}

fn broken_in_each_turn(mut turns: u8) {
    let mut entry = next();
    while turns != 0 {
        entry = next();
        if let Some(Entry { key, .. }) = entry {
            turns = *key;
        }
    }
}

fn holds_a_slice(bytes: &mut [u8]) -> usize {
    let boxed = Box::new(&mut *bytes);
    bytes.len()
}

fn matched_again(command: &Command, mut turns: u8) {
    if let Command::Quit = command {
        while turns != 0 {
            turns = match command {
                Command::Set(..) => turns / 2,
                _ => 0,
            };
        }
    }
}
