// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the statements that have bodies.

ghost {
  from Rattle.specializer.specs.Internal.Nested.Opening use CanOpen, Continues, HasBody, IsOpen, now
};
ghost { from Rattle.specializer.types use pack-nesting-Open as Open };

use crate::code::{COND, Instruction, Op, Store};
use crate::pack::Packer;
use crate::pack::operands::{local_for, operand_of};
use crate::table::Span;
use crate::terms::{Terms, output};
use mir::{ArmBuf, BodyBuf, List, Local, Operand, Ty};

/// A statement that waits for a body.
#[derive(Drop)]
pub(super) enum Open {
    Storage(Local, Ty),
    Block,
    Loop,
    OnTrue(Operand),
    OnFalse(Operand, BodyBuf),
    Arm(Switch),
}

#[derive(Drop)]
pub(super) struct Switch {
    test: Operand,
    /// Where the store lists each arm's keys. The last arm has none.
    keys: Span,
    done: u32,
    arms: ArmBuf,
}

/// Moves the position to where the first body starts.
#[inline(always)]
#[never_panics]
pub(super) fn open_compound<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    p: &mut Packer,
    it: Instruction,
    own: u32,
    position: &mut u32,
) -> Open
where
    l >= 1,
    logic l
    requires can { (g : _) × CanOpen store.now it (now terms.old g p.old own) }
    requires next { position.old ≡ own + 1 }
    ensures {
        (g : _)
        → CanOpen store.now it (now terms.old g p.old own)
        → IsOpen store.now it
            (now terms.old g p.old own)
            (now terms.new g p.new position.new)
            result
    }
{
    match it.op {
        Op::Switch => {
            *position += 1;
            let test = operand_of(store, &p.homes, it.a);
            if it.c == COND {
                return Open::OnTrue(test);
            }
            Open::Arm(Switch {
                test,
                keys: Span {
                    start: it.c,
                    len: it.b - 1,
                },
                done: 0,
                arms: p.writer.open_arms(),
            })
        }
        Op::Storage => Open::Storage(
            local_for(terms, &mut p.homes, &mut p.locals, own, it.ty),
            output::write_type(terms, it.c),
        ),
        Op::Loop => {
            p.scopes.push(own);
            Open::Loop
        }
        _ => {
            p.scopes.push(own);
            Open::Block
        }
    }
}

/// Writes the statement, unless it waits for another body.
#[inline(always)]
#[never_panics]
pub(super) fn after_body<level l>(
    store: &Store<'_>,
    p: &mut Packer,
    statement: Open,
    mut body: BodyBuf,
) -> Option<Open>
where
    l >= 1,
    logic l
    requires { HasBody store.now p.old statement body }
    ensures { (it : HasBody store.now p.old statement body) → Continues it p.new result }
{
    match statement {
        Open::Storage(pointer, ty) => p.writer.body.push_storage(pointer, ty, &mut body),
        Open::Block => {
            p.scopes.pop();
            p.writer.body.push_block(&mut body);
        }
        Open::Loop => {
            p.scopes.pop();
            p.writer.body.push_loop(&mut body);
        }
        Open::OnTrue(test) => return Some(Open::OnFalse(test, body)),
        Open::OnFalse(test, mut on_true) => {
            p.writer.body.push_cond(test, &mut on_true, &mut body);
            p.writer.recycle(on_true);
        }
        Open::Arm(switch) => return after_arm(store, p, switch, body),
    }
    p.writer.recycle(body);
    None
}

#[inline(always)]
#[never_panics]
fn after_arm<level l>(
    store: &Store<'_>,
    p: &mut Packer,
    mut switch: Switch,
    mut body: BodyBuf,
) -> Option<Open>
where
    l >= 1,
    logic l
    requires { HasBody store.now p.old (Open.Arm switch) body }
    ensures { (it : HasBody store.now p.old (Open.Arm switch) body) → Continues it p.new result }
{
    if switch.done >= switch.keys.len {
        p.writer
            .body
            .push_switch(switch.test, &mut switch.arms, &mut body);
        p.writer.recycle(body);
        p.writer.recycle_arms(switch.arms);
        return None;
    }
    let span = store.arms.later(switch.keys.start, switch.done);
    switch
        .arms
        .push_arm(List::new(store.keys.slice(span)), &mut body);
    p.writer.recycle(body);
    switch.done += 1;
    Some(Open::Arm(switch))
}
