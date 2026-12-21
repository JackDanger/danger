// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A body as a list of pieces, each of which may jump to any later one.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.resume.specs.Pieces use added, jump, nested, pending_of, placed, with_plain };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from std.List use map };

use crate::shift::{Exits, with_exits};
use limits::{MAX_SPECIALIZED_COROUTINE_BYTES, MAX_SPECIALIZED_LABELS};
use mir::{Body, BodyBuf, Statement};
use stack::Stack;
use std::marker::Model;

/// A piece's number, counting from the body's end.
pub(crate) type Target = u32;

pub(crate) const END: Target = 0;

/// Each nests one more block, and an `await` in a straight line makes at most this many.
const PIECES_PER_LABEL: u32 = 4;

/// Code that is in no piece yet.
#[derive(Drop)]
pub(crate) struct Pending {
    code: BodyBuf,
    /// The piece that it was written to come just before.
    nearest: Target,
}

impl Pending {
    #[total]
    pub(crate) fn at(target: Target) -> Self
        ensures { pending_of result ≡ jump target }
    {
        Pending {
            code: BodyBuf::new(),
            nearest: target,
        }
    }
}

/// They are added from the last to the first, so that each jump's target is known.
#[derive(Drop)]
pub(crate) struct Pieces {
    written: Stack<BodyBuf>,
    first: Target,
    bytes: usize,
    ghost invariant: { first ≡ length written },
}

impl Model for Pieces {
    ghost Value = { List Syntax.Body };

    ghost Pieces = {
        λ written first bytes. map body_of written
    };
}

impl Pieces {
    #[total]
    pub(crate) fn new() -> Self
        ensures { result ≡ [] }
    {
        Pieces {
            written: Stack::new(),
            first: END,
            bytes: 0,
        }
    }

    /// Gives a piece that runs it. `None` if that makes too many, or too much code.
    pub(crate) fn add(&mut self, it: Pending) -> Option<Target>
        ensures { IfSome result λ target. (self.new, target) ≡ added self.old (pending_of it) }
    {
        if it.code.as_body().is_empty() {
            return Some(it.nearest);
        }
        let code = self.placed(it)?;
        let bytes = self.bytes.saturating_add(code.as_body().byte_len());
        let first = self.first.checked_add(1)?;
        if bytes > MAX_SPECIALIZED_COROUTINE_BYTES
            || first / PIECES_PER_LABEL > MAX_SPECIALIZED_LABELS
        {
            return None;
        }
        self.written.push(code);
        self.first = first;
        self.bytes = bytes;
        Some(first)
    }

    /// Puts code from the written body in front. Its exits go to `exits`, innermost first.
    pub(crate) fn with_plain(
        &self,
        plain: Body<'_>,
        exits: &[Target],
        next: Pending,
    ) -> Option<Pending>
        ensures { IfSome result λ it. pending_of it ≡ with_plain self.now (body_of plain) exits.now (pending_of next) }
    {
        if plain.is_empty() {
            return Some(next);
        }
        let mut code = with_exits(
            plain,
            Exits {
                targets: exits,
                nearest: self.first,
            },
        )?;
        code.append(&mut self.placed(next)?);
        Some(self.pending(code))
    }

    /// For code whose ways all end in what `placed` gave.
    #[total]
    pub(crate) fn pending(&self, code: BodyBuf) -> Pending
        ensures { pending_of result ≡ (body_of code, length self.now) }
    {
        Pending {
            code,
            nearest: self.first,
        }
    }

    /// As it has to be written at the end of the next piece to be added.
    pub(crate) fn placed(&self, it: Pending) -> Option<BodyBuf>
        ensures { IfSome result λ code. body_of code ≡ placed self.now (pending_of it) }
    {
        let Pending { code, nearest } = it;
        if nearest >= self.first {
            return Some(code);
        }
        let between = self.first - nearest;
        let mut moved = with_exits(
            code.as_body(),
            Exits {
                targets: &[],
                nearest: between - 1,
            },
        )?;
        moved.push(&Statement::Exit(between));
        Some(moved)
    }

    /// The code and then the pieces, with a block that ends before each.
    pub(crate) fn after(self, mut code: BodyBuf) -> BodyBuf
        ensures { body_of result ≡ nested (body_of code) self }
    {
        let Pieces { mut written, .. } = self;
        while let Some(piece) = written.pop() {
            code = in_block_before(code, piece);
        }
        in_block_before(code, BodyBuf::new())
    }
}

fn in_block_before(mut code: BodyBuf, mut next: BodyBuf) -> BodyBuf
    ensures { body_of result ≡ Syntax.◌⨾◌ (Syntax.block (body_of code)) (body_of next) }
{
    let mut all = BodyBuf::new();
    all.push_block(&mut code);
    all.append(&mut next);
    all
}
