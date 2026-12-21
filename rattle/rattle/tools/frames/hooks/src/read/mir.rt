// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! MIR's statements as lines. A key leaves out types, since inlining renumbers their terms.

use crate::listing::{Kind, Line};
use base::ItemId;
use mir::{
    AllStatements, BinaryOp, Body, FunctionRef, List, Operand, Place, Projection, Rvalue, Statement,
};

pub fn lines(body: Body<'_>) -> Vec<Line> {
    let mut lines = Vec::new();
    for statement in AllStatements::new(body) {
        lines.extend(line(&statement));
    }
    lines
}

/// `None` for a statement whose own code is at most a jump.
pub fn line(statement: &Statement<'_>) -> Option<Line> {
    Some(match statement {
        Statement::Assign(local, value) => rvalue(value).writing(*local),
        Statement::Store(to, value) => operand(place(Line::new(Kind::Store), to), *value),
        Statement::Vector(local, _) => Line::value("vector").writing(*local),
        Statement::Bulk(local, _, all) => operands(
            Line::new(Kind::Store).tagged("bulk"),
            all,
        ).writing(*local),
        Statement::Call(local, callee, all) => {
            let id = direct(callee).map_or(0, |id| id.to_bits());
            operands(Line::new(Kind::Call).with(id), all).writing(*local)
        }
        Statement::Cond(test, ..) => operand(Line::new(Kind::Branch), *test),
        Statement::Switch(test, ..) => operand(Line::new(Kind::Branch).tagged("switch"), *test),
        // The inliner turns it into a copy.
        Statement::Return(value) => copy(*value),
        Statement::Abort(kind) => Line::new(Kind::Call).with(*kind as u64),
        _ => return None,
    })
}

pub fn direct(callee: &FunctionRef<'_>) -> Option<ItemId> {
    match callee {
        FunctionRef::Function(id, _) => Some(*id),
        _ => None,
    }
}

pub fn copy(value: Operand) -> Line {
    operand(Line::value("copy"), value)
}

fn rvalue(value: &Rvalue<'_>) -> Line {
    match value {
        Rvalue::Operand(value) => copy(*value),
        Rvalue::Unary(_, _, value) => operand(Line::value("unary"), *value),
        Rvalue::Binary(op, _, left, right) => operand(
            operand(Line::value(operator(*op)), *left),
            *right,
        ),
        Rvalue::Cast(_, _, value)
        | Rvalue::TruncatingCast(_, _, value)
        | Rvalue::SaturatingCast(_, _, value)
        | Rvalue::BitCast(_, _, value) => operand(Line::value("cast"), *value),

        Rvalue::Construct(_, variant, fields) => operands(
            Line::value("make").with(*variant as u64),
            fields,
        ),
        Rvalue::Extract(value, variant, field) => {
            operand(
                Line::value("field")
                    .with(*variant as u64)
                    .with(*field as u64),
                *value,
            )
        }
        Rvalue::VariantOf(value) => operand(Line::value("tag"), *value),

        Rvalue::Load(from) => place(Line::new(Kind::Load), from),
        Rvalue::VariantAt(from) => place(Line::new(Kind::Load).tagged("tag"), from),
        Rvalue::AddressOf(of) => place(Line::value("&"), of),
        Rvalue::StaticPointer(id) | Rvalue::ThreadLocalPointer(id) => Line::value("&").with(
            id.to_bits(),
        ),

        Rvalue::Intrinsic(_, all) => operands(Line::value("intrinsic"), all),
        _ => Line::new(Kind::Value),
    }
}

fn operator(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Add(_) => "+",
        BinaryOp::Sub(_) => "-",
        BinaryOp::Mul(_) => "*",
        BinaryOp::Div(_) | BinaryOp::Rem(_) => "/",
        BinaryOp::Shl(_) | BinaryOp::Shr(_) => "<<",
        BinaryOp::Eq | BinaryOp::Ne => "=",
        BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge => "<",
        _ => "binary",
    }
}

fn operand(line: Line, operand: Operand) -> Line {
    match operand {
        Operand::Copy(local) => line.reading(local),
        Operand::Constant(_, bits) => line.with(bits),
        Operand::WideConstant(_, bits) => line.with(bits as u64),
    }
}

fn operands(mut line: Line, all: &List<'_, Operand>) -> Line {
    for each in all.clone() {
        line = operand(line, each);
    }
    line
}

fn place(line: Line, place: &Place<'_>) -> Line {
    let mut line = operand(line, place.pointer);
    for projection in place.projections.clone() {
        line = match projection {
            Projection::Field(variant, field) => line.with(variant as u64).with(field as u64),
            Projection::Element(index) | Projection::Further(index) => operand(
                line.tagged("["),
                index,
            ),
            _ => line,
        };
    }
    line
}
