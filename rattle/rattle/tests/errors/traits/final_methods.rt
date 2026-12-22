// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

trait Shape {
    fn sides(&self) -> u8;

    final fn is_triangle(&self) -> bool {
        self.sides() == 3
    }
}

struct Square;

impl Shape for Square {
    fn sides(&self) -> u8 {
        4
    }

    fn is_triangle(&self) -> bool {
        true
    }
}

impl Iterator for Square {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        None
    }
}

// Every iterator has this already.
impl IntoIterator for Square {
    type Item = u8;
    type IntoIter = Square;

    fn into_iter(self) -> Square {
        self
    }
}
