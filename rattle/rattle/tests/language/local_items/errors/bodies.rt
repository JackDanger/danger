// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

macro_rules! declare {
    () => { const B: u8 = 1; };
}

fn captures(x: u8) {
    fn inner() -> u8 {
        x
    }
}

fn after_its_block() -> u8 {
    {
        const A: u8 = 1;
    }
    A
}

fn written_by_a_call_in_pieces() {
    joined!(! declare);
}

fn in_a_length() {
    [0u8; { const N: usize = 1; N }];
}

macro_rules! joined {
    ($bang:tt $name:ident) => { $name $bang (); };
}

fn count() -> u8 {
    1
}

fn hidden_by_a_parameter(count: u8) {
    fn inner() -> u8 {
        count()
    }
}

fn hidden_by_a_pattern(given: Option<u8>) {
    fn before() -> u8 {
        count()
    }

    if let Some(count) = given {
        fn in_scope() -> fn() -> u8 {
            count
        }

        fn imports_it() -> u8 {
            use crate::count;
            count()
        }
    } else {
        fn out_of_scope() -> u8 {
            count()
        }
    }
}
