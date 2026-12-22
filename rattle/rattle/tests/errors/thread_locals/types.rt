// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A type may say what it uses, and then `uses` can name it or a constant of it. Those named `Bad` are refused.

#[thread_local]
static COUNT: u8;

#[uses(COUNT)]
struct Counter;

const COUNTER: Counter = Counter;

#[uses(Counter, COUNTER)]
enum Either {}

struct Plain;

const PLAIN: Plain = Plain;

#[uses(Plain)]
struct BadType;

#[uses(PLAIN)]
struct BadConstant;

struct Key<T>(T);

const KEY: Key<KEY::Tag> = Key(KEY::Tag);

struct Shadow {}

#[thread_local]
static Shadow: u8;

#[uses(KEY, Shadow)]
struct Both;

#[uses(COUNT)]
struct Twice {}

#[thread_local]
static Twice: u8;

#[uses(Twice)]
struct BadName;

mod KEY {
    #[uses(super::COUNT)]
    pub struct Tag;
}

const HOLDER: Key<Counter> = Key(Counter);

#[uses(HOLDER)]
struct BadArgument;

mod left {
    #[thread_local]
    pub static Either: u8;
}

mod right {
    #[thread_local]
    pub static Either: u8;
}

use left::*;
use right::*;

#[uses(Either)]
struct BadGlob;
