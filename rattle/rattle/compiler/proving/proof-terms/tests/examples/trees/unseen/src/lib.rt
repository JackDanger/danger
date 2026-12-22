// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Clauses may name and compare the values of a type whose fields they can't see.

use std::collections::BTreeMap;

#[derive(Clone, Drop)]
pub enum Json {
    Null,
    Number(u64),
    List(Vec<Json>),
    Object(BTreeMap<String, Json>),
}

pub fn cost(it: &Json, limit: u8) -> u8
    requires { 0 < limit }
    ensures { result ≤ limit }
{
    match it {
        Json::List(_) | Json::Object(_) => limit,
        _ => 1,
    }
}

pub fn take(it: &mut Json) -> Json
    ensures { result ≡ it.old }
{
    std::mem::replace(it, Json::Null)
}

pub fn is_null(it: &mut Json) -> bool
    ensures { it.new ≡ it.old }
{
    matches!(*it, Json::Null)
}

pub fn clear_number(it: &mut Json) {
    if let Json::Number(number) = it {
        *number = 0;
    }
}

#[derive(Drop)]
pub struct Document {
    root: Json,
    size: u8,
    ghost has_a_root: { 0 < size },
}

pub fn document() -> Document {
    Document {
        root: Json::Null,
        size: 1,
    }
}

#[derive(Clone, Copy)]
pub struct Span {
    start: u8,
    end: u8,
    ghost is_ordered: { start ≤ end },
}

#[derive(Drop)]
pub struct Section {
    span: Span,
    parts: BTreeMap<u8, Section>,
}

// The span's invariant is broken where the branches join.
pub fn reset(section: &mut Section, is_first: bool) {
    if is_first {
        section.span.start = 0;
    } else {
        section.span.start = 1;
    }
    section.span.end = section.span.start;
}

#[derive(Clone, Copy)]
pub struct Scope<'a> {
    parent: Option<&'a Scope<'a>>,
    value: u8,
}

const EMPTY: Scope<'static> = Scope {
    parent: None,
    value: 0,
};

static INNER: Scope<'static> = Scope {
    parent: Some(&EMPTY),
    value: 1,
};

pub fn fixed_scopes() -> [Scope<'static>; 3] {
    let promoted: &'static Scope<'static> = &Scope {
        parent: None,
        value: 2,
    };
    [EMPTY, INNER, *promoted]
}
