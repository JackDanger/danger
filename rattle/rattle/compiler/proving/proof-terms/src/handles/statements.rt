// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statements, with a handle in place of each id.

ghost { from Rattle.body.specs.Ranges use AwaitIn, CalleeIn, OperandIn, RvalueIn };
ghost { from Rattle.proof_terms.specs.Internal.Frames use KeepsAt };
ghost { from Rattle.proof_terms.specs.Internal.Items use KnowsCallee, KnowsRvalue };
ghost { from Rattle.proof_terms.specs.Internal.Subject use body_of, frame_of, items_seen_by };

use super::{
    Arguments, Arms, Body, CalleeId, Function, Kept, Operands, Place, Point, Ty, Variable,
    Variables,
};
use crate::items::Member;
use base::ItemId;
use body::{BinaryOp, Note, Types, UnaryOp};
use levels::Tree;
use types::{Access, FunctionRef, ItemKind, TraitRef, WideBits};

#[derive(Clone, Copy)]
pub(crate) enum Operand<'a> {
    Copy(Variable<'a>),
    Move(Variable<'a>),
    Constant(Ty<'a>, u64),
}

impl<'a> Operand<'a> {
    pub(super) fn new(of: Function<'a>, operand: body::Operand) -> Self
        requires { OperandIn (body_of of) operand }
    {
        match operand {
            body::Operand::Copy(it) => Operand::Copy(Variable::new(of, it)),
            body::Operand::Move(it) => Operand::Move(Variable::new(of, it)),
            body::Operand::Constant(ty, bits) => Operand::Constant(Ty::new(of, ty), bits),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Callee<'a> {
    Function(FunctionRef<'a>, Arguments<'a>),
    /// One that proofs don't see as a function.
    Constant,
    Method {
        witness: Ty<'a>,
        of: TraitRef<'a>,
        member: Member<'a>,
        arguments: Arguments<'a>,
    },
    DynMethod { trait_id: ItemId, index: u32 },
    Indirect(Variable<'a>),
}

impl<'a> Callee<'a> {
    pub(super) fn new(of: Function<'a>, number: body::CalleeId, callee: body::Callee) -> Self
        requires listed { CalleeIn (body_of of) callee }
        requires known { KnowsCallee (items_seen_by of) callee }
    {
        let items = of.items();
        match callee {
            body::Callee::Function(id, given) => match items.item(id).get().kind() {
                ItemKind::Const(_) => Callee::Constant,
                _ => Callee::Function(items.function(id), Arguments::new(of, given, number)),
            },
            body::Callee::Method {
                witness,
                trait_id,
                index,
                arguments,
            } => {
                let declared = items.trait_of(trait_id);
                Callee::Method {
                    witness: Ty::new(of, witness).at(of.levels().witness_of_callee(number)),
                    of: declared,
                    member: Member::new(index, declared.method(index)),
                    arguments: Arguments::new(of, arguments, number),
                }
            }
            body::Callee::DynMethod {
                trait_id,
                index,
                ..
            } => Callee::DynMethod { trait_id, index },
            body::Callee::Indirect(pointer) => Callee::Indirect(Variable::new(of, pointer)),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Rvalue<'a> {
    Operand(Operand<'a>),
    Read(Place<'a>),
    Take(Place<'a>),
    Borrow(Access, Place<'a>),
    Address(Place<'a>),
    VariantOf(Place<'a>),
    ConstValue(Ty<'a>),
    BorrowStatic(ItemId),
    ThreadLocal(ItemId),
    Unary(UnaryOp, Operand<'a>),
    Binary(BinaryOp, Operand<'a>, Operand<'a>),
    WideConstant(WideBits),
    Cast(Operand<'a>),
    Construct(u32, Operands<'a>),
    Repeat(Operand<'a>, Ty<'a>),
    ToSlice(Operand<'a>, Ty<'a>),
    Reborrow(Place<'a>),
    /// No step reads the markers.
    ToTable(Ty<'a>, Types),
    ToPointer(CalleeId<'a>),
}

impl<'a> Rvalue<'a> {
    /// `witness` has the levels of the one that its statement names.
    fn new(of: Function<'a>, value: body::Rvalue, witness: Tree) -> Self
        requires listed { RvalueIn (body_of of) value }
        requires known { KnowsRvalue (items_seen_by of) (body_of of) value }
    {
        match value {
            body::Rvalue::Operand(it) => Rvalue::Operand(Operand::new(of, it)),
            body::Rvalue::Read(place) => Rvalue::Read(Place::new(of, place)),
            body::Rvalue::Take(place) => Rvalue::Take(Place::new(of, place)),
            body::Rvalue::Borrow(access, place) => Rvalue::Borrow(access, Place::new(of, place)),
            body::Rvalue::Address(place) => Rvalue::Address(Place::new(of, place)),
            body::Rvalue::VariantOf(place) => Rvalue::VariantOf(Place::new(of, place)),
            body::Rvalue::ConstValue(ty) => Rvalue::ConstValue(Ty::new(of, ty)),
            body::Rvalue::BorrowStatic(id) => Rvalue::BorrowStatic(id),
            body::Rvalue::ThreadLocal(id) => Rvalue::ThreadLocal(id),
            body::Rvalue::Unary(op, it) => Rvalue::Unary(op, Operand::new(of, it)),
            body::Rvalue::Binary(op, left, right) => Rvalue::Binary(
                op,
                Operand::new(of, left),
                Operand::new(of, right),
            ),
            body::Rvalue::WideConstant(bits) => Rvalue::WideConstant(bits),
            body::Rvalue::Cast(it) => Rvalue::Cast(Operand::new(of, it)),
            body::Rvalue::Construct(variant, fields) => Rvalue::Construct(
                variant,
                Operands::new(of, fields),
            ),
            body::Rvalue::Repeat(it, ty) => Rvalue::Repeat(Operand::new(of, it), Ty::new(of, ty)),
            body::Rvalue::ToSlice(it, ty) => Rvalue::ToSlice(Operand::new(of, it), Ty::new(of, ty)),
            body::Rvalue::Reborrow(place) => Rvalue::Reborrow(Place::new(of, place)),
            body::Rvalue::ToTable(ty, markers) => Rvalue::ToTable(
                Ty::new(of, ty).at(witness),
                markers,
            ),
            body::Rvalue::ToPointer(callee) => Rvalue::ToPointer(CalleeId::new(of, callee)),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Await<'a> {
    pub(crate) destination: Variable<'a>,
    pub(crate) future: Variable<'a>,
    pub(crate) polled: Variable<'a>,
    pub(crate) witness: Ty<'a>,
    pub(crate) state: u32,
    pub(crate) kept: Variables<'a>,
    pub(crate) saved: Kept<'a>,
}

impl<'a> Await<'a> {
    fn new(of: Function<'a>, it: body::Await, witness: Tree) -> Self
        requires has { AwaitIn (body_of of) it }
        requires keeps { KeepsAt (body_of of) (frame_of of) it }
    {
        Await {
            destination: Variable::new(of, it.destination),
            future: Variable::new(of, it.future),
            polled: Variable::new(of, it.polled),
            witness: Ty::new(of, it.witness).at(witness),
            state: it.state,
            kept: Variables::new(of, it.kept),
            saved: Kept::new(of.coroutine().unwrap(), it.kept),
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Statement<'a> {
    Assign(Variable<'a>, Rvalue<'a>),
    Call(Variable<'a>, CalleeId<'a>, Operands<'a>),
    Write(Place<'a>, Operand<'a>),
    Unpack(Place<'a>, u32),
    Replace(Place<'a>, Operand<'a>, Ty<'a>),
    Drop(Place<'a>, Ty<'a>),
    Scope(Variables<'a>, Body<'a>),
    Branch(Operand<'a>, Body<'a>, Body<'a>),
    Switch(Place<'a>, Arms<'a>, Body<'a>),
    Block(Body<'a>),
    Loop(Body<'a>),
    Exit(u32),
    Return(Operand<'a>),
    Unreachable,
    Await(Await<'a>, Body<'a>),
    /// No step reads the ids in it.
    Note(Note),
}

impl<'a> Statement<'a> {
    pub(super) fn at(point: Point<'a>) -> Self {
        let of = point.of;
        let tree = of.levels().witness(point.point);
        match *of.ranged().statement(point.point) {
            body::Statement::Assign(variable, value) => Statement::Assign(
                Variable::new(of, variable),
                Rvalue::new(of, value, tree),
            ),
            body::Statement::Call(variable, callee, operands) => Statement::Call(
                Variable::new(of, variable),
                CalleeId::new(of, callee),
                Operands::new(of, operands),
            ),
            body::Statement::Write(place, value) => Statement::Write(
                Place::new(of, place),
                Operand::new(of, value),
            ),
            body::Statement::Unpack(place, variant) => Statement::Unpack(
                Place::new(of, place),
                variant,
            ),
            body::Statement::Replace(place, value, witness) => Statement::Replace(
                Place::new(of, place),
                Operand::new(of, value),
                Ty::new(of, witness).at(tree),
            ),
            body::Statement::Drop(place, witness) => Statement::Drop(
                Place::new(of, place),
                Ty::new(of, witness).at(tree),
            ),
            body::Statement::Scope(variables, inner) => Statement::Scope(
                Variables::new(of, variables),
                Body::new(of, inner),
            ),
            body::Statement::Branch(condition, on_true, on_false) => Statement::Branch(
                Operand::new(of, condition),
                Body::new(of, on_true),
                Body::new(of, on_false),
            ),
            body::Statement::Switch(place, arms, otherwise) => Statement::Switch(
                Place::new(of, place),
                Arms::new(of, arms),
                Body::new(of, otherwise),
            ),
            body::Statement::Block(inner) => Statement::Block(Body::new(of, inner)),
            body::Statement::Loop(inner) => Statement::Loop(Body::new(of, inner)),
            body::Statement::Exit(depth) => Statement::Exit(depth),
            body::Statement::Return(value) => Statement::Return(Operand::new(of, value)),
            body::Statement::Unreachable => Statement::Unreachable,
            body::Statement::Await(it, on_cancel) => Statement::Await(
                Await::new(of, it, tree),
                Body::new(of, on_cancel),
            ),
            body::Statement::Note(note) => Statement::Note(note),
        }
    }
}
