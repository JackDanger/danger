// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Items in functions' bodies, and what their names hide. It exits with 0.

mod shapes {
    pub fn sides() -> u8 {
        4
    }

    pub trait Corners {
        fn corners(&self) -> u8;
    }

    impl Corners for u8 {
        fn corners(&self) -> u8 {
            const NONE: u8 = 0;
            if *self < 3 { NONE } else { *self }
        }
    }
}

fn sides() -> u8 {
    3
}

fn imports_end_with_their_block() -> bool {
    let inner = {
        use shapes::*;
        sides().corners() == 4 && self::sides() == 3
    };
    inner && sides() == 3
}

fn items_hide_only_outer_variables(count: u8) -> bool {
    let outer = count;
    {
        let first = count();
        let count = 2u8;

        fn count() -> u8 {
            1
        }

        outer == 7 && first == 1 && count == 2
    }
}

fn items_see_the_blocks_around_them() -> bool {
    #[derive(Clone, Copy)]
    enum Light {
        Red,
        Green,
    }

    use Light::{Green, Red};

    impl Light {
        fn next(self) -> Light {
            fn other(is_red: bool) -> Light {
                if is_red { Green } else { Red }
            }

            match self {
                Red => other(true),
                Green => other(false),
            }
        }
    }

    match Red.next() {
        Red => false,
        Green => true,
    }
}

fn blocks_can_share_a_name(is_small: bool) -> u8 {
    if is_small {
        const SIZE: u8 = 1;
        SIZE
    } else {
        const SIZE: u8 = 2;
        SIZE
    }
}

fn main() -> u8 {
    if imports_end_with_their_block()
        && items_hide_only_outer_variables(7)
        && items_see_the_blocks_around_them()
        && blocks_can_share_a_name(false) == 2
    {
        0
    } else {
        1
    }
}
