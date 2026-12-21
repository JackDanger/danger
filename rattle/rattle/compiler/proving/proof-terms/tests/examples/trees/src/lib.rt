// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A recursive enum, and a recursive struct with a model.

#![total]

use core::marker::Model;

pub enum Tree<T> {
    Leaf,
    Fork(T, Box<Tree<T>>),
}

pub fn leaf<T>() -> Tree<T>
    ensures { result ≡ types.Leaf }
{
    Tree::Leaf
}

pub fn fork<T>(value: T, below: Box<Tree<T>>) -> Tree<T>
    ensures { result ≡ types.Fork value below }
{
    Tree::Fork(value, below)
}

pub fn is_leaf<T>(tree: &Tree<T>) -> bool
    ensures { result ≡ true → tree.now ≡ types.Leaf }
{
    match tree {
        Tree::Leaf => return true,
        Tree::Fork(_, _) => return false,
    }
}

pub struct Chain {
    pub value: u8,
    pub next: Option<Box<Chain>>,
}

impl Model for Chain {
    ghost Value = { specs.Chain };
    ghost Chain = { λ value next. specs.chain value next };
    ghost any = { specs.chain 0 None };
}

pub fn single(value: u8) -> Chain
    ensures { result.first ≡ value }
{
    Chain { value, next: None }
}

pub fn first(chain: &Chain) -> u8
    ensures { result ≡ chain.now.first }
{
    chain.value
}

pub fn set_first(chain: &mut Chain, value: u8)
    ensures is_set { chain.new.first ≡ value }
    ensures keeps_rest { chain.new.rest ≡ chain.old.rest }
{
    chain.value = value;
}

pub fn first_mut(chain: &mut Chain) -> &mut u8
    ensures { chain.new.first ≡ result.new }
{
    &mut chain.value
}

pub fn into_next(chain: Chain) -> Option<Box<Chain>>
    ensures { specs.listed result ≡ chain.rest }
{
    chain.next
}

/// It is opened again after the join, and in each turn.
#[partial]
pub fn clear(chain: &mut Chain, at_once: bool) {
    if at_once {
        chain.value = 0;
    }
    while chain.value != 0 {
        chain.value = 0;
    }
}
