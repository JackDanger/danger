// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl sees each option of its hole, by each macro.

#![dialect(Rust)]

use std::fmt::{self, Display, Formatter, Write};

struct Seen;

impl Display for Seen {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        let (fill, align, width, precision) = (f.fill(), f.align(), f.width(), f.precision());
        let flags = (f.sign_plus(), f.alternate(), f.sign_aware_zero_pad());
        write!(f, "{fill:?} {align:?} {width:?} {precision:?} {flags:?}")
    }
}

/// The holes inside it have options of their own, and its own come back afterwards.
struct Around;

impl Display for Around {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "{} | {:-^3} | ", Seen, Seen)?;
        Seen.fmt(f)
    }
}

macro_rules! by_each {
    ($($argument:tt)*) => {{
        let mut written = String::new();
        write!(written, $($argument)*).unwrap();
        println!("{}", written == format!($($argument)*));
        println!($($argument)*);
    }};
}

fn main() {
    by_each!("{}", Seen);
    by_each!("{:<}", Seen);
    by_each!("{:>0}", Seen);
    by_each!("{:é^+#09.2}", Seen);
    by_each!("{:*>01}", Seen);
    by_each!("{:.0}", Seen);
    by_each!("{:1$.2$}", Seen, 0, 0);
    by_each!("{:1$.2$}", Seen, 65535, 65535);
    by_each!("{:_<+7.1}", Around);
    by_each!("[{:<05}] [{:^05}] [{:>05}] [{:^5}] [{:#06x}]", 7, -7, 7, 7, 255);
}
