// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How far the backend came with a function, to tell why it declined.

use fallback::Cause;
use mir::{Rvalue, Statement};

#[derive(Clone, Copy)]
pub enum Reached {
    Header,
    Locals,
    /// The statement that was read last, which is where reading stops.
    Statement(Kind),
    Promoting,
    Allocating,
    Encoding,
}

#[derive(Clone, Copy)]
pub enum Kind {
    Operator,
    Cast,
    Aggregate,
    Variant,
    Memory,
    Witness,
    Pointer,
    Intrinsic,
    Vector,
    Bulk,
    Call,
    Storage,
    Control,
}

impl Reached {
    pub fn at(statement: &Statement<'_>) -> Reached {
        Reached::Statement(match statement {
            Statement::Assign(_, rvalue) => kind_of(rvalue),
            Statement::Store(..) => Kind::Memory,
            Statement::Vector(..) => Kind::Vector,
            Statement::Bulk(..) => Kind::Bulk,
            Statement::Call(..) => Kind::Call,
            Statement::ReadConstant(..) | Statement::WithWitness(..) => Kind::Witness,
            Statement::WithStorage(..) => Kind::Storage,
            _ => Kind::Control,
        })
    }

    /// `has_read` says that the reader took every statement, so that only its limits can have
    /// stopped it.
    pub fn cause(self, has_read: bool) -> Cause {
        let reason = match self {
            Reached::Header => "it is generic, resumes or names an open type",
            Reached::Locals | Reached::Statement(_) if has_read => "it is too large to read",
            Reached::Locals => "a variable's type is over 1 MiB, or has no layout",
            Reached::Statement(kind) => unsupported(kind),
            Reached::Promoting => "it is too large to build again",
            Reached::Allocating => "it misses a limit on liveness or on its frame",
            Reached::Encoding => "its code is too large",
        };
        Cause {
            pass: "the flat backend",
            reason,
        }
    }
}

fn kind_of(rvalue: &Rvalue<'_>) -> Kind {
    match rvalue {
        Rvalue::Unary(..) | Rvalue::Binary(..) | Rvalue::MulAdd(..) | Rvalue::ChooseBits(..) =>
            Kind::Operator,
        Rvalue::Cast(..)
        | Rvalue::TruncatingCast(..)
        | Rvalue::SaturatingCast(..)
        | Rvalue::BitCast(..)
        | Rvalue::RoundingCast(..) => Kind::Cast,
        Rvalue::Operand(_) | Rvalue::Construct(..) | Rvalue::Extract(..) => Kind::Aggregate,
        Rvalue::VariantOf(_) | Rvalue::VariantAt(_) => Kind::Variant,
        Rvalue::Load(_) | Rvalue::AddressOf(_) => Kind::Memory,
        Rvalue::SizeOf(_)
        | Rvalue::AlignOf(_)
        | Rvalue::SizeFrom(_)
        | Rvalue::AlignFrom(_)
        | Rvalue::ConstValue(_)
        | Rvalue::IsSame(..) => Kind::Witness,
        Rvalue::FunctionPointer(_)
        | Rvalue::CFunctionPointer(_)
        | Rvalue::TablePointer(_)
        | Rvalue::StaticPointer(_)
        | Rvalue::ThreadLocalPointer(_) => Kind::Pointer,
        Rvalue::Intrinsic(..) => Kind::Intrinsic,
    }
}

fn unsupported(kind: Kind) -> &'static str {
    match kind {
        Kind::Operator => "it has no code for one of its operators",
        Kind::Cast => "it has no code for one of its casts",
        Kind::Aggregate => "it has no code for a use of a struct or an enum",
        Kind::Variant => "it reads tags with gaps too often, or has no code for such a read",
        Kind::Memory => "it has no code for one of its loads or stores",
        Kind::Witness => "it has no code for a use of a witness or of a type's size",
        Kind::Pointer => "it has no code for a pointer to an item",
        Kind::Intrinsic => "it has no code for one of its intrinsics",
        Kind::Vector => "it has no code for one of its operations on vectors",
        Kind::Bulk => "it has no code for an operation on a run of memory",
        Kind::Call => "it has no code for one of its calls",
        Kind::Storage => "it has no room for a variable's storage",
        Kind::Control => "it has no code for one of its tests or returns",
    }
}
