// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

fn eat(_it: Box<u8>) {}

fn only_one_reaches(it: Box<u8>, early: bool) {
    if early {
        return eat(it);
    }
    let _other = it;
    eat(it);
}

fn in_an_earlier_turn(it: Box<u8>) {
    loop {
        let _value = *it;
        eat(it);
    }
}

fn by_a_pattern(it: Option<Box<u8>>) {
    if let Some(_inner) = it {}
    let _again = it;
}
