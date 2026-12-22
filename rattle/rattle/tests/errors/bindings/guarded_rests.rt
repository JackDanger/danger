// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A guard can't change an array whose rest its arm binds, even after its last use of the rest.

fn writes_before_the_use(mut array: [u8; 3]) {
    match array {
        [_, rest @ ..] if { array[1] = 7; rest[0] == 2 } => {}
        _ => {}
    }
}

fn writes_after_the_use(mut array: [u8; 3]) {
    match array {
        [_, rest @ ..] if { let holds = rest[0] == 2; array[1] = 7; holds } => {}
        _ => {}
    }
}

fn writes_inside_an_element(mut array: [(u8, u8); 3]) {
    match array {
        [_, rest @ ..] if { let holds = rest[0].0 == 2; array[1].1 = 7; holds } => {}
        _ => {}
    }
}

fn points_elsewhere<'a>(mut array: &'a mut [u8; 3], other: &'a mut [u8; 3]) {
    match *array {
        [_, rest @ ..] if { let holds = rest[0] == 2; array = other; holds } => {}
        _ => {}
    }
}

fn lends_and_writes(mut array: [u8; 3]) {
    match array {
        [_, ref rest @ ..] if { let holds = rest[0] == 2; array = [0; 3]; holds } => {}
        _ => {}
    }
}
