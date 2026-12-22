// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statements, as `specs/Syntax.antt` has them.

use crate::{Arguments, Arms, Body, CalleeId, Operands, Place, Types, Variable, Variables};
use base::ItemId;
use types::{Access, Ty, Variance, WideBits};

/// An operand's variable lives in a local, as does a statement's destination.
#[derive(Clone, Copy, Debug)]
pub enum Operand {
    Copy(Variable),
    Move(Variable),
    /// In two's complement, or a float's pattern.
    Constant(Ty, u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnaryOp {
    Neg,
    Not,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BinaryOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    BitAnd,
    BitOr,
    BitXor,
    Shl,
    Shr,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

/// A method's `arguments` are only its own.
#[derive(Clone, Copy, Debug)]
pub enum Callee {
    Function(ItemId, Arguments),
    Method {
        witness: Ty,
        trait_id: ItemId,
        index: u32,
        arguments: Arguments,
    },
    /// Through the first operand's table, or a part of it, such as a supertrait's. If that operand
    /// is a `BoxDyn`, the call frees it.
    DynMethod {
        in_part: Option<u32>,
        trait_id: ItemId,
        index: u32,
        arguments: Arguments,
    },
    Indirect(Variable),
}

#[derive(Clone, Copy, Debug)]
pub enum Rvalue {
    Operand(Operand),
    /// A copy.
    Read(Place),
    /// A move.
    Take(Place),
    /// An owning borrow is a move.
    Borrow(Access, Place),
    /// `&raw`
    Address(Place),
    /// As a `u32`.
    VariantOf(Place),
    /// A const argument, as a `usize`.
    ConstValue(Ty),
    BorrowStatic(ItemId),
    ThreadLocal(ItemId),
    Unary(UnaryOp, Operand),
    Binary(BinaryOp, Operand, Operand),

    // These give a value of the destination's type.
    /// A constant that is too large for an operand.
    WideConstant(WideBits),
    Cast(Operand),
    /// A variant, and its fields.
    Construct(u32, Operands),
    /// `[value; length]`
    Repeat(Operand, Ty),
    /// With the array's length.
    ToSlice(Operand, Ty),
    /// A slice's or a `dyn`'s two words, as `&*` and `&mut *` give them.
    Reborrow(Place),
    /// A library's `Table<T, dyn ..>`, with the witness for the table and those for the markers.
    ToTable(Ty, Types),
    ToPointer(CalleeId),
}

/// A step of the source that does nothing at run time.
#[derive(Clone, Copy, Debug)]
pub enum Note {
    /// The clause with this number.
    Prove(u32),
    /// `let _ = place`
    Mention(Place),
    /// A type as its author wrote it.
    Ascribe(Place, Variance, Ty),
    /// A witness for a bound on the place's type, as a copy needs.
    Requires(Place, Ty),
    /// No reference to the variable may be used after this, even by a drop.
    Ends(Variable),
    /// A guard can't change the place while the variable is in use.
    Freeze(Variable, Place),
    /// A shared loan while the variable is in use. It comes before a two-phase `&mut`, as in
    /// `v.push(v.len())`. If the variable is a `&pin mut` it also pins the place, as `&pin const` needs.
    Reserve(Variable, Place),
    /// The variable is in a coroutine's frame, and is about to be used.
    Find(Variable),
}

/// Polls `future` until it is ready, and finishes it, which leaves it empty.
#[derive(Clone, Copy, Debug)]
pub struct Await {
    pub destination: Variable,
    pub future: Variable,
    /// A local of type `Poll<Output>`, which only lowering uses.
    pub polled: Variable,
    pub witness: Ty,
    /// These count from 1, in written order.
    pub state: u32,
    /// The variables that outlast it, which include all that are in scope and in memory.
    pub kept: Variables,
}

#[derive(Clone, Copy, Debug)]
pub enum Statement {
    Assign(Variable, Rvalue),
    Call(Variable, CalleeId, Operands),
    /// Doesn't drop the old value.
    Write(Place, Operand),
    /// Takes apart this variant of a packed type, so that each field can be moved or dropped on its own.
    Unpack(Place, u32),
    /// Drops the old value with this witness, and writes the new one. It is for a place that is never
    /// empty, such as `*r` or a field of a packed value.
    Replace(Place, Operand, Ty),
    /// With the witness of `Drop`. The function owns the place. If that is flagged, this does nothing
    /// when it is empty.
    Drop(Place, Ty),
    /// The variables start empty, and end with the body. It doesn't count towards an exit's depth.
    Scope(Variables, Body),

    Branch(Operand, Body, Body),
    /// On an enum's variant, or on an integer in a local. It takes the first arm with that key, or else
    /// the last body.
    Switch(Place, Arms, Body),
    Block(Body),
    Loop(Body),
    /// To the end of an enclosing block or the top of an enclosing loop, counting from 0.
    Exit(u32),
    Return(Operand),
    Unreachable,
    /// With what runs if the coroutine is dropped here.
    Await(Await, Body),

    Note(Note),
}
