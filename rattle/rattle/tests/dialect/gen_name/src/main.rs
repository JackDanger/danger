// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `gen` is a name here, and `r#gen` is the same one.

mod gen;

#[derive(Debug)]
struct Age {
    gen: u8,
    #[cfg(any())]
    other: Missing,
}

trait Source {
    fn gen(&self) -> u8;
}

impl Source for i32 {
    fn r#gen(&self) -> u8 {
        4
    }
}

macro_rules! gen {
    (#[cfg($condition:meta)] $gen:expr) => {
        stringify!($condition)
    };
    ($gen:expr) => {
        $gen + 1
    };
    (gen $name:ident) => {{
        let gen = 9;
        format!("{gen} {}", $name)
    }};
}

fn main() {
    let gen = gen::gen(8);
    let r#gen = r#gen + 1;
    assert_eq!(gen, 5);
    assert_eq!((1.gen(), 1.r#gen()), (4, 4));

    let age = Age { gen };
    assert_eq!(format!("{age:?} {gen} {}", age.r#gen), "Age { gen: 5 } 5 5");
    assert_eq!(format!("{gen}", r#gen = 7), "7");
    assert_eq!(format!("{:gen$}", 1, gen = 3), "  1");

    assert_eq!(gen!(gen), 6);
    assert_eq!(gen!(#[cfg(all())] gen), "all()");
    assert_eq!(r#gen!(gen gen), "9 5");
    assert_eq!(stringify!(gen(x).gen), "gen(x).gen");
    assert_eq!((r#gen, column!()), (5, 24));
}
