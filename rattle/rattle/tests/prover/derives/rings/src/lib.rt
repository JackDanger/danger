// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Clauses and specs see inside recursive types, also where those recur through each other.

#[derive(Clone, Drop, PartialEq)]
pub struct Rose {
    pub value: u32,
    pub children: Vec<Rose>,
}

pub fn bud(value: u32) -> Rose
    ensures { specs.count result ≡ 1 }
{
    Rose {
        value,
        children: Vec::new(),
    }
}

pub fn width(rose: &Rose) -> usize
    ensures {
        elim rose.now [ types.make _ children ↦ result ≡ length (types.Rose-list-view children) ]
    }
{
    rose.children.len()
}

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Expr<T> {
    Atom(T),
    Call(Box<Expr<T>>, Vec<Expr<T>>),
    Block(Block<T>),
    Empty,
}

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Statement<U> {
    Let { name: u8, value: Option<Expr<U>> },
    Cases(Vec<(u8, Block<U>)>),
    Empty,
}

#[derive(Clone, Drop, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Block<T> {
    statements: Vec<Statement<T>>,
    pub label: u8,
    last: Option<Box<Expr<T>>>,
}

pub fn around<T>(label: u8, inner: Expr<T>) -> Expr<T>
    ensures { specs.depth result ≡ specs.depth inner + 1 }
{
    Expr::Block(Block {
        statements: Vec::new(),
        label,
        last: Some(Box::new(inner)),
    })
}

pub fn name_of<T>(statement: &Statement<T>) -> u8
    ensures {
        elim statement.now [
          | types.Let name _ ↦ result ≡ name
          | types.Cases _ ↦ result ≡ 1
          | types.Statement::Empty ↦ result ≡ 0
        ]
    }
{
    match statement {
        Statement::Let { name, .. } => *name,
        Statement::Cases(_) => 1,
        Statement::Empty => 0,
    }
}
