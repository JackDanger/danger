// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::fmt::{self, Display, Formatter, LowerExp, UpperExp};

struct Both<T>(T);

impl<T: LowerExp + UpperExp> Display for Both<T> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        LowerExp::fmt(&self.0, f)?;
        f.write_str("|")?;
        UpperExp::fmt(&self.0, f)
    }
}

fn main() {
    for value in [0.0, -0.0, 1.0, 2.5, 0.125, 999.99, -1200.0, 5e-324, f64::MAX, f64::NEG_INFINITY, f64::NAN] {
        println!("{0} {0:.0} {0:+.2} {0:012.1} {1:<9}", Both(value), Both(value as f32));
    }
}
