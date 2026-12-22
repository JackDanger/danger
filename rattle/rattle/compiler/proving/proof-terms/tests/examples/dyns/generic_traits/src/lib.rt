// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Generic traits that mention their own `dyn`s, and one whose parameter's bound has an associated type.

pub trait Node<R> {
    fn accept(&self, visitor: &mut dyn Visitor<R>) -> R;

    fn size(&self) -> u8;
}

pub trait Visitor<R> {
    fn visit(&mut self, node: &dyn Node<R>) -> R;
}

impl Node<u8> for u8 {
    fn accept(&self, visitor: &mut dyn Visitor<u8>) -> u8 {
        visitor.visit(self)
    }

    fn size(&self) -> u8 {
        *self
    }
}

impl Visitor<u8> for bool {
    fn visit(&mut self, node: &dyn Node<u8>) -> u8 {
        node.size()
    }
}

fn walk<R>(node: &dyn Node<R>, visitor: &mut dyn Visitor<R>) -> R {
    node.accept(visitor)
}

pub fn measure(byte: u8) -> u8 {
    walk(&byte, &mut true)
}

pub trait Chain<'a> {
    fn next(&self) -> Option<&'a dyn Chain<'a>>;
}

pub fn third<'a>(first: &dyn Chain<'a>) -> Option<&'a dyn Chain<'a>> {
    first.next()?.next()
}

/// Its bound mentions no `dyn`, so it may have a clause.
pub trait Peer<T: Peer<T>> {
    fn rank(&self) -> u8
        ensures { result ≡ 1 };
}

pub trait Source {
    type Token;
}

impl Source for u8 {
    type Token = bool;
}

pub trait Parser<S: Source> {
    fn run(&self, source: &mut S) -> u8;
}

impl Parser<u8> for bool {
    fn run(&self, source: &mut u8) -> u8 {
        *source
    }
}

fn parse<S: Source>(parser: &dyn Parser<S>, source: &mut S) -> u8 {
    parser.run(source)
}

pub fn parse_byte(mut byte: u8) -> u8 {
    parse(&true, &mut byte)
}
