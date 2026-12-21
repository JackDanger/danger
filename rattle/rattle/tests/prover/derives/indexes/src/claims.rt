// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Such a type's derives go by its fields, and say nothing of one whose impl takes the type's own.

use crate::Node;
use core::marker::PhantomData;
use std::fmt::{self, Debug, Formatter};

/// Unlike `Id`'s, its impls have no bound.
pub struct Index<T>(u32, PhantomData<T>);

impl<T> Copy for Index<T> {}

impl<T> Clone for Index<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Debug for Index<T> {
    fn fmt(&self, _out: &mut Formatter<'_>) -> fmt::Result {
        Ok(())
    }
}

pub fn clone_node(node: &Node) -> Node
    ensures { result.value ≡ node.now.value }
{
    node.clone()
}

#[derive(Clone, Drop)]
pub struct Edge {
    pub to: Index<Vertex>,
    pub weight: u8,
}

#[derive(Clone, Drop)]
pub struct Vertex {
    pub first: Edge,
    pub others: Vec<Edge>,
}

pub fn clone_vertex(vertex: &Vertex) -> Vertex
    ensures { result.first.weight ≡ vertex.now.first.weight }
{
    vertex.clone()
}

/// These two impls would cite each other.
#[derive(Clone, Drop)]
pub struct Arrow {
    pub to: crate::Id<Point>,
}

#[derive(Clone, Drop)]
pub struct Point {
    pub arrow: Arrow,
    pub weight: u8,
}

pub fn clone_point(point: &Point) -> Point
    ensures { result.weight ≡ point.now.weight }
{
    point.clone()
}

#[derive(Debug, Drop)]
pub enum Chain {
    End,
    Next(Index<Chain>),
}

pub fn shown() -> String
    ensures { result ≡ [ 69, 110, 100 ] }
{
    format!("{:?}", Chain::End)
}

#[derive(Default, Drop)]
pub struct Slot {
    pub next: Option<Index<Slot>>,
    pub count: u8,
}

pub fn empty() -> Slot
    ensures { result.count ≡ 0 }
{
    Slot::default()
}

#[derive(Drop)]
pub struct Lender<'a> {
    pub next: Option<Index<Lender<'a>>>,
    pub count: &'a mut u8,
}

pub fn give_back(lender: Lender<'_>)
    ensures { lender.count.new ≡ lender.count.old }
{
    drop(lender)
}

/// Its drop would cite itself, through the index's.
pub struct Owning<T>(PhantomData<T>);

impl<T: Drop> Drop for Owning<T> {
    #[total]
    fn drop(&mut self) {}
}

#[derive(Drop)]
pub struct Entry<T> {
    pub next: Owning<Entry<T>>,
    pub item: T,
}

#[derive(Debug, Default, Drop)]
pub struct Key<T>(u32, PhantomData<T>);

#[derive(Debug, Default, Drop)]
pub struct Row {
    pub parent: Key<Row>,
    pub count: u8,
}
