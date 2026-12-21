// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Nothing is asked after a branch that panics on every way.

pub fn dial_setting(wanted: u16, plugged_in: bool, door_shut: bool) -> u16 {
    if plugged_in {
        wanted
    } else if door_shut {
        panic!("the oven has no power")
    } else {
        panic!("the oven has no power and its door is open")
    }
}

pub fn nested(found: Option<u8>, count: &mut u8) -> u8 {
    match found {
        Some(it) => it,
        None => {
            if *count == 0 {
                *count = 1;
                panic!("none")
            } else {
                match *count {
                    1 => return 1,
                    2 => panic!("two"),
                    _ => panic!("many"),
                }
            }
        }
    }
}
