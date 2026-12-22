// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types with models may recur through each other, or through a generic one.

use core::marker::Model;
use std::collections::{BTreeMap, VecDeque};
use std::rc::Rc;

#[derive(Drop)]
pub struct Tree {
    kind: Kind,
}

#[derive(Drop)]
pub enum Kind {
    Leaf,
    Many(Vec<Tree>),
}

impl Model for Tree {
    ghost Value = { ℕ };
    ghost Tree = { λ kind. kind };
    ghost any = { 0 };
}

impl Model for Kind {
    ghost Value = { ℕ };
    ghost Leaf = { 0 };
    ghost Many = { λ all. length all };
}

pub fn leaf() -> Tree
    ensures { result ≡ 0 }
{
    Tree { kind: Kind::Leaf }
}

#[derive(Drop)]
pub struct Several<T>(Vec<T>);

#[derive(Drop)]
pub struct Bush(Several<Bush>, BTreeMap<u8, Bush>, VecDeque<Rc<Bush>>);

impl Model for Bush {
    ghost Value = { ℕ };
    ghost Bush = { λ _ _ _. 0 };
    ghost any = { 0 };
}

/// One model on the way round is enough.
#[derive(Drop)]
pub struct Part {
    number: u32,
    slot: Box<Slot>,
}

impl Model for Part {
    ghost Value = { ℕ };
    ghost Part = { λ number _. number };
    ghost any = { 0 };
}

#[derive(Drop)]
pub enum Slot {
    Of(Owner),
    Free,
}

#[derive(Drop)]
pub struct Owner {
    pub part: Part,
}

pub fn number_of(owner: &Owner) -> u32
    ensures { result ≡ owner.now.part }
{
    owner.part.number
}

/// Either may have a ghost field.
#[derive(Drop)]
pub struct Route {
    depth: usize,
    next: Step,
    ghost is_shallow: { depth ≤ 5 },
}

#[derive(Drop)]
pub enum Step {
    End,
    Then { route: Box<Route>, weight: usize, ghost is_light: { weight ≤ route } },
}

impl Model for Route {
    ghost Value = { ℕ };
    ghost Route = { λ _ next. next + 1 };
    ghost any = { 0 };
}

impl Model for Step {
    ghost Value = { ℕ };
    ghost End = { 0 };
    ghost Then = { λ route _. route + 1 };
}

pub fn shortest() -> Route
    ensures { result ≡ 1 }
{
    Route { depth: 0, next: Step::End }
}

pub fn step_to(route: Route) -> Step
    ensures { result ≡ route + 1 }
{
    Step::Then { route: Box::new(route), weight: 0 }
}

pub fn depth_of(route: &Route) -> usize
    ensures { result ≤ 5 }
{
    route.depth
}
