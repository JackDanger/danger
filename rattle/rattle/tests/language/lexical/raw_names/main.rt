// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A keyword after `r#` is a name.

#![dialect(Rust)]
#![allow(non_camel_case_types)]

mod r#mod {
    pub const r#const: u8 = 3;

    pub fn r#fn(r#in: u8) -> u8 {
        let r#let = r#in / 2;
        r#let
    }
}

#[derive(Clone, Debug)]
struct r#struct {
    r#type: u8,
    r#match: Option<u8>,
}

#[derive(Debug)]
enum Word {
    r#enum,
    r#as { r#dyn: u8 },
    r#try(u8),
}

trait r#trait {
    type r#type;
    fn r#gen(&self) -> Self::r#type;
}

impl r#trait for u8 {
    type r#type = u16;

    fn r#gen(&self) -> u16 {
        7
    }
}

macro_rules! r#yield {
    ($r#box:ident) => {
        $r#box + 1
    };
}

macro_rules! spelled {
    ($name:ident) => {
        fn $name() -> &'static str {
            stringify!($name)
        }
    };
}

spelled!(r#override);

fn main() {
    let value = r#struct { r#type: 1, r#match: Some(2) };
    let r#struct { r#type, .. } = value.clone();
    println!("{value:?} {type} {fn} {:in$}|", 1, r#fn = 2, r#in = 3);
    println!("{:?} {:?} {:?}", Word::r#enum, Word::r#as { r#dyn: 1 }, Word::r#try(2));

    let r#loop = 4;
    let r#move = |r#static: u8| r#static + r#loop;
    println!("{} {} {}", r#mod::r#fn(r#mod::r#const), 1u8.r#gen(), r#move(1));
    println!("{} {} {}", r#yield!(r#loop), r#override(), r#"raw"#);
    for r#for in 0..2 {
        match r#for {
            r#ref if r#ref > 0 => println!("{}", r#ref),
            _ => {}
        }
    }
}
