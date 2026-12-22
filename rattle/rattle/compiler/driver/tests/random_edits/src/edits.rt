// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Edits to the program that `tests/generate` writes. Many are errors, alone or together.

/// Each module gets these too, so that its headers depend on other modules' and crates'.
pub const HEADERS: &str = "
pub struct Node {
    id: u32,
    // pointer.
    // link 0.
    // link 1.
    // inline.
    // shown.
}

pub struct Holder<T> {
    pub held: Box<T>,
}

pub struct Ring(crate::module1::Holder<Ring>);
pub struct Watcher(crate::module0::Color);

pub enum Color {
    Red,
    Green,
    // variant.
}

pub type Number = u32;
pub const SIZE: usize = 2;

pub trait Source { type Out; }
impl Source for Watcher { type Out = u8; }
impl<T: Clone> Source for Holder<T> { type Out = bool; }

pub fn fill(numbers: &[crate::module0::Number; crate::module1::SIZE]) {}
pub fn project(out: &<crate::module0::Watcher as crate::module0::Source>::Out) {}
pub fn green() -> crate::module1::Color { crate::module1::Color::Green }
pub fn pass(node: crate::module0::Node) -> crate::module0::Node { node }

// negative.
// written drop.
// import.
// shadow.
// variant import.
// export.
// glob.
// trait import.
// new trait.
// new call.
// new type.
// hidden type.
// old impl.
// foreign impl.
// inherent.
// new function.
// needs added.
// both namespaces.
// derived.
// inner module.
// subtrait.
// subtrait user.
";

/// Each replaces the first text with the second, in the root.
pub const ROOT: [(&str, &str); 12] = [
    (
        "pub fn mix",
        "pub struct Extra(pub module0::Node);\npub  fn mix",
    ),
    (
        "pub trait Measure",
        "pub use module1::Color;\npub  trait Measure",
    ),
    ("left * 31", "left * 29"),
    ("fn mix(left: u32", "fn mix(left: u64"),
    ("pub fn mix", "pub fn blend"),
    (
        "pub trait Measure",
        "pub fn helper() -> u32 { 3 }\npub trait  Measure",
    ),
    ("    TooLarge(u32),", "    TooLarge(u32) ,\n    Other(u64),"),
    (
        "    Empty,\n    TooLarge(u32),",
        "    TooLarge( u32),\n    Empty,",
    ),
    ("#[derive(Clone, Copy)]", "#[derive(Drop)]"),
    (
        "    fn size(&self) -> u32;",
        "    fn extra(&self) -> u32 { 5 }\n    fn size(&self) ->  u32;",
    ),
    ("fn shift(&mut self", "fn shift(&self"),
    (
        "fn main()",
        "impl module0::Point { pub fn size(&self) -> u32 { 4 } }\nfn  main()",
    ),
];

/// The same, in any other module.
pub const MODULE: [(&str, &str); 69] = [
    ("let mut result = start;", "let result = start;"),
    (
        "    stack.size()\n",
        "    let held = &stack;\n    stack.shift(1);\n    held.size()\n",
    ),
    (
        "/// A singly linked list",
        "// Moved.\n/// One singly linked list",
    ),
    (
        "let mut total = mix(seed, ",
        "let mut total = mix(1 + seed, ",
    ),
    ("let size = value.size();", "let size = (;"),
    ("pub fn run(", "fn added() {}\npub  fn run("),
    ("pub fn checked<", "pub fn renamed<"),
    ("pub fn larger<", "pub(self) fn larger<"),
    (
        "value: T, label: u32) -> u32",
        "value: T, label: u32) -> u64",
    ),
    (
        "pub fn checked<T: Measure>",
        "pub fn checked<T: Measure + Drop>",
    ),
    (
        "pub fn checked<T: Measure>",
        "pub fn checked<T: Measure + Send>",
    ),
    ("right: &'a T) -> &'a T", "right: &'a T) -> &'static T"),
    (
        "use crate::{Error, Measure, mix};",
        "use crate::{Error, Measure};\nfn mix(a: u32, b: u32) -> u32 { (a + b) % 1000 }",
    ),
    ("use crate::{Error, Measure, mix};", "use crate::*;"),
    ("mix(self.x, self.y)", "mix(self.x, crate::helper())"),
    ("mix(self.x, self.y)", "mix(self.x, self.extra())"),
    (
        "    pub x: u32,\n    pub y: u32,",
        "    pub y: u32,\n    pub x: u32,",
    ),
    ("    pub y: u32,", "    y: u32,"),
    ("#[derive(Clone, Copy)]", "#[derive(Clone, Drop)]"),
    (
        "impl Measure for Point",
        "impl Point { pub fn size(&self) -> u32 { 9 } }\nimpl  Measure for Point",
    ),
    (
        "impl Measure for Shape",
        "impl !Send for Shape {}\nimpl  Measure for Shape",
    ),
    (
        "    pub fn new(seed",
        "    pub fn size(&self) -> u32 { 8 }\n    pub fn  new(seed",
    ),
    (
        "    pub fn new(seed",
        "    pub fn shift(&self, amount: u32) {}\n    pub  fn new(seed",
    ),
    (
        "    Empty,\n    Circle(Point, u32),",
        "    Circle(Point, u32),\n    Empty,",
    ),
    ("#[derive(Drop)]\npub struct Pair", "pub  struct Pair"),
    (
        "    pub first: A,\n    pub second: B,",
        "    pub second: B,\n    pub first: A,",
    ),
    (
        "    value: T,\n    next: Option<Box<Link<T>>>,",
        "    next: Option<Box<Link<T>>>,\n    value: T,",
    ),
    ("pub fn push(", "pub(self) fn push("),
    ("pub fn pop(", "pub fn take("),
    (
        "impl<T: Measure + Drop> Measure for Stack",
        "impl<T: Drop + Measure> Measure for Stack",
    ),
    (
        "fn size_of_any(",
        "async fn later(x: u32) -> u32 { x }\nfn  size_of_any(",
    ),
    ("fn checked_sum<", "struct Unused(u8);\nfn  checked_sum<"),
    // These are in `HEADERS`.
    ("// subtrait.", "pub trait Sub: crate::module0::Source {}"),
    (
        "// subtrait user.",
        "pub struct User<T: crate::module1::Sub<Out = bool>>(T);",
    ),
    ("// pointer.", "raw: *const u8,"),
    ("// link 0.", "zero: Box<crate::module0::Node>,"),
    ("// link 1.", "one: Box<crate::module1::Node>,"),
    ("// inline.", "inline: crate::module1::Node,"),
    ("// shown.", "pub shown: crate::module0::Color,"),
    ("    id: u32,", "    id: u64,"),
    ("pub held: Box<T>,", "pub held: T,"),
    ("pub held: Box<T>,", "pub held: fn(T),"),
    ("    Red,\n    Green,", "    Green,\n    Red,"),
    ("// variant.", "Blue(u64),"),
    ("Number = u32", "Number = u64"),
    ("Number = u32", "Number = crate::module0::Number"),
    ("Number = u32", "Number = crate::module1::Number"),
    ("SIZE: usize = 2", "SIZE: usize = 3"),
    ("type Out = u8", "type Out = u16"),
    ("// negative.", "impl !Send for Node {}"),
    (
        "// written drop.",
        "impl Drop for Color { fn drop(&mut self) {} }",
    ),
    ("// import.", "use crate::module1::Color as Tint;"),
    ("// shadow.", "use crate::module1::Holder as Box;"),
    (
        "// variant import.",
        "pub use crate::module0::Color::Green;",
    ),
    ("// export.", "pub use crate::module0::Watcher as Exported;"),
    ("// glob.", "use crate::module0::Color::*;"),
    ("// trait import.", "use crate::module0::Named as _;"),
    (
        "// new trait.",
        "pub trait Named { fn name(&self) -> u8; }\nimpl Named for Color { fn name(&self) -> u8 { 1 } }",
    ),
    (
        "// new call.",
        "fn call(color: &crate::module0::Color) -> u8 { color.name() }",
    ),
    (
        "// new type.",
        "#[derive(Clone, Copy)]\npub struct Added(pub u8);\nimpl Source for Added { type Out = bool; }",
    ),
    (
        "// hidden type.",
        "struct Hidden(u8);\nimpl Source for Hidden { type Out = bool; }",
    ),
    ("// old impl.", "impl Source for Color { type Out = bool; }"),
    (
        "// foreign impl.",
        "impl Source for crate::module1::Ring { type Out = bool; }",
    ),
    (
        "// inherent.",
        "impl Color { pub fn name(&self) -> u8 { 2 } }",
    ),
    (
        "// new function.",
        "pub fn reveal(ring: &crate::module0::Ring) {}",
    ),
    (
        "// needs added.",
        "pub fn take(added: crate::module0::Added) {}",
    ),
    ("// both namespaces.", "pub fn Color() {}"),
    (
        "// derived.",
        "pub fn late(out: &<Holder<crate::module1::Point> as Source>::Out) {}",
    ),
    (
        "// inner module.",
        "pub mod inner { pub struct Inner(pub super::Node); }",
    ),
];
