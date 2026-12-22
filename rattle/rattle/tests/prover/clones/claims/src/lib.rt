// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a caller knows of a derived clone.

pub struct Memo {
    pub key: u8,
    pub hits: u32,
}

impl Clone for Memo {
    ghost is_clone = { λ original clone. clone.key ≡ original.key };

    fn clone(&self) -> Memo {
        Memo { key: self.key, hits: 0 }
    }
}

#[derive(Clone)]
pub struct Cache {
    pub memo: Memo,
    pub size: u8,
}

pub fn keeps_key(cache: &Cache) -> Cache
    ensures { result.memo.key ≡ cache.now.memo.key }
{
    cache.clone()
}

#[derive(Clone, Copy)]
pub struct Point(u8, u8);

pub fn copy_point(point: &Point) -> Point
    ensures { result ≡ point.now }
{
    point.clone()
}

#[derive(Clone)]
pub enum Shape {
    Dot(Point),
    Path(Vec<Point>, bool),
}

pub fn copy_shape(shape: &Shape) -> Shape
    ensures { result ≡ shape.now }
{
    shape.clone()
}

#[derive(Clone)]
pub enum Chain<T> {
    End,
    Link(T, Box<Chain<T>>),
}

pub fn copy_chain(chain: &Chain<u8>) -> Chain<u8>
    ensures { result ≡ chain.now }
{
    chain.clone()
}

/// Its fields are just copied, so its invariant needs no proof.
#[derive(Clone)]
pub struct Span {
    start: u8,
    end: u8,
    ghost is_ordered: { start ≤ end },
}

/// The crate's tactic proves this one's.
#[derive(Clone)]
pub struct Bounded {
    value: u8,
    limit: Box<u8>,
    ghost fits: { value ≤ limit },
}

/// And this one's is proved by hand.
#[derive(Clone)]
pub struct NonEmpty {
    items: Vec<Memo>,
    ghost has_one: { 0 < length items },
}
