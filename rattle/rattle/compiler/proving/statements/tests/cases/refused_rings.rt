// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each section is a crate of its own. A ring needs `alloc`'s box.

// ---- A pattern swaps the fields of a ring's struct: MisplacedField

pub struct Node { pub low: u8, pub high: u8, pub next: Option<Box<Node>> }

pub fn f(node: &Node)
    requires { elim node.now [ types.make high low _ ↦ 0 < low ] }
{
}

// ---- So does one after its type: MisplacedField

pub struct Node { pub low: u8, pub high: u8, pub next: Option<Box<Node>> }

pub fn f(node: &Node)
    requires { elim node.now [ types.Node.make high low _ ↦ 0 < low ] }
{
}

// ---- So does one that is given its fields in two steps: MisplacedField

pub struct Node { pub low: u8, pub high: u8, pub next: Option<Box<Node>> }
pub struct Chain { pub next: Option<Box<Chain>> }

pub fn f(low: u8, high: u8, node: &Node)
    requires { (next : types.Node-option) → (types.make (high)) (low) next ≡ node.now → 0 < low }
{
}

// ---- It would suit another struct: MisplacedField

pub struct Node { pub low: u8, pub high: u8, pub next: Option<Box<Node>> }
pub struct Triple(pub u8, pub u8, pub Option<Box<Triple>>);

pub fn f(node: &Node)
    requires { elim node.now [ types.make (high) (low) next ↦ 0 < low ] }
{
}

// ---- It has the names of another struct that has as many fields: MisplacedField

pub struct Node { pub low: u8, pub high: u8, pub next: Option<Box<Node>> }
pub struct Span { pub start: u8, pub end: u8, pub rest: Option<Box<Span>> }

pub fn f(node: &Node)
    requires { elim node.now [ types.make start end rest ↦ 0 < start ] }
{
}

// ---- A pattern's number of fields tells two structs apart: accepted

pub struct Node { pub low: u8, pub high: u8, pub next: Option<Box<Node>> }
pub struct Link { pub high: u8, pub next: Option<Box<Link>> }

pub fn f(node: &Node, link: &Link)
    requires { elim node.now [ types.make low high next ↦ 0 < low ] }
    requires { elim link.now [ types.make high _ ↦ 0 < high ] }
{
}

// ---- So does a type's name: accepted

pub struct Node { pub low: u8, pub high: u8, pub next: Option<Box<Node>> }
pub struct Span { pub start: u8, pub end: u8, pub rest: Option<Box<Span>> }

pub fn f(span: &Span)
    requires { elim span.now [ types.Span.make start end rest ↦ 0 < start ] }
{
}

// ---- A model reads nothing from a variant that leads back: MissingAny
// Described: no theorem rests on this refusal.

pub struct Node { value: u8, next: (u8, Option<Box<Node>>) }

impl core::marker::Model for Node {
    ghost Value = { ℕ };
    ghost Node = { λ value _. value };
}

// ---- A type on the way round has a ghost field and no model: UnmodeledRing
// Described: no theorem rests on this refusal.

pub struct Pool { jobs: Option<Box<Job>> }
pub struct Job { pool: Box<Pool>, turns: u8, ghost few: { turns < 10 } }
