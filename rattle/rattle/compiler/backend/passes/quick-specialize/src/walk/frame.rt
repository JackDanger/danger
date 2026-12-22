// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a frame's positions and terms stand for.

ghost { from Rattle.specializer.specs.Internal.Building use NamesWhatExists, state_of };
ghost { from Rattle.specializer.specs.Internal.Copying use ClosesTerm, Opens, value_at };
ghost { from Rattle.specializer.specs.Internal.Lists use IsRead };
ghost {
  from Rattle.specializer.specs.Internal.Walking use
    AreUnit, CanCloseTerm, CanOpenFrame, HasSlot, StaysIntact
};
ghost { from Rattle.specializer_rules.specs.Open use row };
ghost { from native.List use set };

use super::{Frame, Returns, Walker};
use crate::builder::Builder;
use crate::code::{CONSTANT, Code, Instruction, Store, UNIT_VALUE, Value};
use crate::graph::Graph;
use crate::terms::{Environment, SCALAR_COUNT, TermId};

#[never_panics]
pub(super) fn new_frame<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    code: &Code,
    environment: Option<Environment>,
    returns: Returns,
    inlines: bool,
) -> Frame
where
    l >= 1,
    logic l
    requires { CanOpenFrame g.now b.old w.old code.now environment returns × NamesWhatExists b.old }
    ensures opens { Opens g.now b.old b.new w.old w.new code.now environment returns result }
    ensures intact { StaysIntact b.old b.new }
    ensures filled { AreUnit w.new result.values code.now.instructions.len }
    ensures len { result.len ≡ code.now.instructions.len }
{
    let frame = Frame {
        code: code.instructions.start,
        values: w.value_count,
        variables: b.variables.len(),
        len: code.instructions.len,
        environment,
        returns,
        inlines,
        is_outermost: false,
    };
    w.values.truncate(w.value_count);
    w.value_count += code.instructions.len;
    w.values.grow(w.value_count, UNIT_VALUE);

    for index in code.variables.start..code.variables.end() {
        let open = b.store.lists.item(index);
        let ty = closed(b, g, w, &frame, open);
        b.variable(ty);
    }
    frame
}

#[inline(always)]
#[never_panics]
pub(super) fn fetch(store: &Store<'_>, frame: &Frame, position: u32) -> Instruction
    requires { frame.now.code + position < length store.now.instructions }
    ensures { IsRead store.now.instructions (frame.now.code + position) result }
{
    store.instructions.later(frame.code, position)
}

/// The `ty` of an instruction that has been written.
#[inline(always)]
#[never_panics]
pub(super) fn type_at(b: &Builder<'_>, position: u32) -> u32
    requires { position < length b.now.out }
    ensures { result ≡ (row (state_of b.now).out position).ty }
{
    b.out.item(position).ty
}

#[inline(always)]
#[never_panics]
pub(super) fn value_in(w: &Walker, frame: &Frame, own: Value) -> Value
    requires { own < 2 ^ 31 → HasSlot w.now frame.now own }
    ensures { result ≡ value_at w.now frame.now own }
{
    if own < CONSTANT {
        w.values.later(frame.values, own)
    } else {
        own
    }
}

#[inline(always)]
#[never_panics]
pub(super) fn bind(w: &mut Walker, frame: &Frame, own: u32, value: Value)
    requires { HasSlot w.old frame.now own }
    ensures { w.new ≡ record w.old { values = set w.old.values (frame.now.values + own) value } }
{
    w.values.put(w.values.after(frame.values, own), value);
}

#[inline(always)]
#[never_panics]
pub(super) fn closed<level l>(
    b: &Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    frame: &Frame,
    term: TermId,
) -> TermId
where
    l >= 1,
    logic l
    requires { CanCloseTerm g.now frame.now b.now w.now term }
    ensures { ClosesTerm g.now frame.now b.now b.now w.now term result }
{
    match frame.environment {
        Some(_) if term >= SCALAR_COUNT => w.known.item(term),
        _ => term,
    }
}
