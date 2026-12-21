// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a caller knows of a derived default.

use core::marker::{Model, PhantomData};

#[derive(Default, Drop)]
pub struct Counts {
    pub hits: u32,
    pub is_full: bool,
    pub unit: (),
}

pub fn no_hits() -> Counts
    ensures { result.hits ≡ 0 × result.is_full ≡ false }
{
    Counts::default()
}

#[derive(Drop)]
pub struct Port(pub u16);

impl Default for Port {
    ghost is_default = { λ it. it.field-0 ≡ 80 };

    fn default() -> Port {
        Port(80)
    }
}

/// The private field comes first in the source, and last among the fields.
#[derive(Default, Drop)]
pub struct Server {
    counts: Counts,
    pub port: Port,
}

pub fn nested() -> u32
    ensures { result ≡ 80 }
{
    let server = Server::default();
    server.counts.hits + server.port.0 as u32
}

#[derive(Default, Drop)]
pub struct Pair<T>(pub T, pub Option<T>, PhantomData<T>);

pub fn generic() -> u8
    ensures { result ≡ 0 }
{
    Pair::<u8>::default().0
}

pub fn long() -> u8
    ensures { result ≡ 0 }
{
    <(u8, u8, u8, u8, u8, u8, u8, bool)>::default().6
}

#[derive(Default, Drop)]
pub struct Nothing;

#[derive(Clone, Copy, Default)]
pub enum Level {
    Low,
    #[default]
    Middle,
    High(u8),
}

pub fn middle() -> bool
    ensures { result ≡ true }
{
    matches!(Level::default(), Level::Middle)
}

#[derive(Default, Drop)]
pub enum Chain {
    Link(u8, Box<Chain>),
    #[default]
    End,
}

pub fn ends() -> Chain
    ensures { result ≡ types.End }
{
    Chain::default()
}

#[derive(Default, Drop)]
pub struct Node {
    pub value: u8,
    pub next: Option<Box<Node>>,
}

pub fn first_value() -> u8
    ensures { result ≡ 0 }
{
    Node::default().value
}

/// A clause sees only the sum.
#[derive(Default, Drop)]
pub struct Halves {
    pub low: u8,
    pub high: u8,
}

impl Model for Halves {
    ghost Value = { ℕ };
    ghost Halves = { λ low high. low + high };
}

/// Its default says nothing.
#[derive(Default, Drop)]
pub struct Hidden {
    byte: u8,
}

impl Model for Hidden {
    ghost Value = { ℕ };
    ghost Hidden = { λ byte. byte };
}

pub fn empty() -> Halves
    ensures { result ≡ 0 }
{
    Halves::default()
}
