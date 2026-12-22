// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Rows that don't change where control goes.

ghost { from Rattle.specializer.specs.Internal.Building use ExistsIn, HasBits, HasConstant };
ghost {
  from Rattle.specializer.specs.Internal.Copying use
    ClosesBase, CopiesFrom, CopiesList, CopiesMentions, CopiesRow, HasOp, IsControl, ReachesPart,
    SkipsTo
};
ghost { from Rattle.specializer.specs.Internal.Tables use op_of, tables_of };
ghost { from Rattle.specializer.specs.Internal.Terms.Steps use HasTable };
ghost {
  from Rattle.specializer.specs.Internal.Walking use
    CanCopyFrom, CanCopyRow, HasRows, HasSlots, IsSteady, StaysIntact
};
ghost { from Rattle.specializer_rules.specs.Alike use has_place };
ghost { from Rattle.specializer_rules.specs.Building use can_be_read };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleSpecializer.Code use Op as Theory };
ghost { from native.List use get_elem? as get_elem__, set };
ghost { from std.Option use some };

use super::frame::{bind, closed, fetch, type_at, value_in};
use super::{Frame, Walker};
use crate::builder::{Builder, memory, simplify};
use crate::code::{
    ACCESS, CLOSES, Instruction, OPENS, Op, REACHED, READS_A, READS_B, Store, UNIT_VALUE, Value,
};
use crate::decode;
use crate::graph::Graph;
use crate::table::{NONE, Span};
use crate::terms::{SCALAR_COUNT, TermId, Terms, UNIT};

#[inline(always)]
#[never_panics]
pub(super) fn copy_row<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &Frame,
    position: u32,
)
where
    l >= 1,
    logic l
    requires {
        (len : ℕ) × CanCopyFrom g.now frame.now b.old w.old position len
          (HasOp position λ op. ¬ (IsControl op))
    }
    ensures steady {
        (len : ℕ) → IsSteady b.old w.old frame.now len → IsSteady b.new w.new frame.now len
    }
    ensures copies {
        (len : _)
        → CopiesFrom g.now frame.now b.old b.new w.old w.new position len position
            (HasOp position λ op. ¬ (IsControl op))
    }
    ensures binds {
        (value : _) × (w.new ≡ record w.old {
          values = set w.old.values (frame.now.values + position) value;
        })
    }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
{
    let mut it = fetch(&b.store, frame, position);
    if it.has(READS_A) {
        it.a = value_in(w, frame, it.a);
    }
    if it.has(READS_B) {
        it.b = value_in(w, frame, it.b);
    }
    let value = if it.has(ACCESS) {
        copy_access(b, g, w, frame, it)
    } else {
        leaf(b, g, w, frame, it)
    };
    bind(w, frame, position, value);
}

#[never_panics]
pub(super) fn skip(store: &Store<'_>, frame: &Frame, start: u32) -> u32
    requires { HasRows store.now frame.now frame.now.len }
    ensures skips { SkipsTo store.now frame.now start frame.now.len result }
    ensures inside { result ≤ frame.now.len }
{
    let mut depth = 0u32;
    for position in start..frame.len {
        let it = fetch(store, frame, position);
        if it.has(CLOSES) {
            if depth == 0 {
                return position;
            }
            depth -= 1;
        }
        depth += it.has(OPENS) as u32;
    }
    frame.len
}

#[inline(always)]
#[never_panics]
fn leaf<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    frame: &Frame,
    mut it: Instruction,
) -> Value
where
    l >= 1,
    logic l
    requires {
        CanCopyRow g.now frame.now b.old w.now it λ op. ¬ (IsControl op) × (has_place op ≡ false)
    }
    ensures intact { StaysIntact b.old b.new }
    ensures exists { can_be_read (op_of it.op) ≡ true → ExistsIn b.new result }
    ensures copies {
        CopiesRow g.now frame.now b.old b.new w.now it
          (λ op. ¬ (IsControl op) × (has_place op ≡ false))
          result
    }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
{
    match it.op {
        Op::Get => return b.get(b.variables.after(frame.variables, it.c)),
        Op::Set => {
            b.set(b.variables.after(frame.variables, it.c), it.a);
            return NONE;
        }
        Op::Construct => it.a = copy_list(&mut b.store, w, frame, it.list()),
        Op::Other => {
            it.a = copy_mentions(b, g, w, frame, it);
            it.ty = closed(b, g, w, frame, it.ty);
            return b.perform(it);
        }
        Op::SizeOf | Op::AlignOf | Op::ConstValue => {
            it.c = closed(b, g, w, frame, it.c);
            it.ty = closed(b, g, w, frame, it.ty);
            return simplify::measure(b, it);
        }
        Op::Literal => {
            let ty = closed(b, g, w, frame, it.ty);
            if ty < SCALAR_COUNT && b.store.bits(it.b) == Some(0) {
                let bits = bits_of(&b.store, it.a);
                return b.store.constant(ty, bits);
            }
        }
        Op::Unary(_) | Op::Binary(_) | Op::Cast | Op::TruncatingCast => {
            it.c = closed(b, g, w, frame, it.c);
        }
        _ => {}
    }
    it.ty = closed(b, g, w, frame, it.ty);
    let value = b.emit(it);
    unless_unit(it.ty, value)
}

#[inline(always)]
#[total]
fn unless_unit(ty: TermId, value: Value) -> Value
    ensures { result ≡ cond (eqb ty 0) (2 ^ 31) value }
{
    if ty == UNIT { UNIT_VALUE } else { value }
}

#[inline(always)]
#[never_panics]
fn copy_access<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    frame: &Frame,
    mut it: Instruction,
) -> Value
where
    l >= 1,
    logic l
    requires { CanCopyRow g.now frame.now b.old w.now it λ op. has_place op ≡ true }
    ensures intact { StaysIntact b.old b.new }
    ensures exists { can_be_read (op_of it.op) ≡ true → ExistsIn b.new result }
    ensures copies {
        CopiesRow g.now frame.now b.old b.new w.now it (λ op. has_place op ≡ true) result
    }
    ensures is_reachable { b.new.is_reachable ≡ b.old.is_reachable }
{
    if frame.environment.is_some() {
        it.c = base_type(b, g, w, frame, it);
        it.ty = if it.is_address() {
            reached_type(&mut b.terms, it)
        } else if let Op::Store = it.op {
            it.ty
        } else {
            closed(b, g, w, frame, it.ty)
        };
    }
    if !it.is_address() {
        if it.c == UNIT {
            return UNIT_VALUE;
        }
        return memory::access(b, it);
    }
    b.out.push(it)
}

/// The type of the place that the row starts from.
#[inline(always)]
#[never_panics]
fn base_type<level l>(
    b: &Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    frame: &Frame,
    it: Instruction,
) -> TermId
where
    l >= 1,
    logic l
    requires {
        CanCopyRow g.now frame.now b.now w.now it (λ op. has_place op ≡ true)
        × (true ≡ is_some frame.now.environment)
    }
    ensures { ClosesBase g.now frame.now b.now b.now w.now it result }
{
    if it.c == REACHED {
        return type_at(b, it.a);
    }
    closed(b, g, w, frame, it.c)
}

/// MIR may name a part that isn't there, in a branch that never runs.
#[inline(always)]
#[never_panics]
fn reached_type(terms: &mut Terms<'_>, step: Instruction) -> TermId
    requires { (step.c < length terms.old.nodes) × HasTable terms.old }
    ensures { ReachesPart terms.old terms.new step result }
{
    if let Op::Further = step.op {
        return step.c;
    }
    let ty = decode::reached(terms, step);
    if ty == NONE { UNIT } else { ty }
}

#[inline]
#[never_panics]
pub(super) fn copy_list(store: &mut Store<'_>, w: &Walker, frame: &Frame, list: Span) -> u32
    requires { HasSlots store.old.lists w.now frame.now list.start list.len }
    ensures { CopiesList store.old store.new w.now frame.now list.start list.len result }
{
    let start = store.lists.len();
    for index in list.start..list.end() {
        let value = value_in(w, frame, store.lists.item(index));
        store.lists.push(value);
    }
    start
}

#[never_panics]
fn copy_mentions<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    frame: &Frame,
    other: Instruction,
) -> u32
where
    l >= 1,
    logic l
    requires { CanCopyRow g.now frame.now b.old w.now other λ op. op ≡ Theory.other }
    ensures { CopiesMentions g.now frame.now b.old b.new w.now other result }
{
    let start = copy_list(&mut b.store, w, frame, other.list());
    for index in 0..term_count(&b.store, other.c) {
        let open = b.store.lists.later(other.list().end(), index);
        let term = closed(b, g, w, frame, open);
        b.store.lists.push(term);
    }
    start
}

#[never_panics]
fn bits_of(store: &Store<'_>, constant: Value) -> u64
    requires { (2 ^ 31 ≤ constant) × HasConstant store.now constant }
    ensures { HasBits store.now constant result }
{
    store.bits(constant).unwrap()
}

#[inline]
#[never_panics]
fn term_count(store: &Store<'_>, other: u32) -> u32
    requires { other < length (tables_of store.now).others }
    ensures {
        (it : _) → get_elem__ (tables_of store.now).others other ≡ some it → result ≡ it.term_count
    }
{
    store.others[other as usize].term_count
}
