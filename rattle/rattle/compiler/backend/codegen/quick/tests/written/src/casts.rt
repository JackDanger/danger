// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Programs that cast between integers of 128 bits and floats, and expect what the interpreter gives.

use crate::writer::Writer;
use base::ItemId;
use interpreter::{Options, Outcome};
use mir::BinaryOp::{BitOr, Ne};
use mir::Mode::{AnyNan, Strict};
use mir::Operand::{Constant, Copy};
use mir::{
    BodyBuf, Format, FunctionRef, IntTy, List, Mode, Operand, PackedFunction, Rvalue, Statement, Ty,
};
use test_programs::{Fixed, Program, interpret};

const FIRST_SUBJECT: u64 = 2000;

#[derive(Clone, Copy)]
enum How {
    Exactly,
    Rounding(Mode),
    Truncating,
    Saturating,
}

#[derive(Clone, Copy)]
struct Cast {
    how: How,
    from: Ty,
    to: Ty,
}

impl Cast {
    /// A float is given as its bits.
    fn result(self) -> Ty {
        match self.to {
            Ty::Float(Format::Binary32) | Ty::MaybeNan(Format::Binary32) => Ty::Int(IntTy::U32),
            Ty::Float(Format::Binary64) | Ty::MaybeNan(Format::Binary64) => Ty::Int(IntTy::U64),
            other => other,
        }
    }

    fn write(self, w: &mut Writer, value: Operand) -> Operand {
        let Cast { how, from, to } = self;
        let cast = w.compute(
            to,
            match how {
                How::Exactly => Rvalue::Cast(from, to, value),
                How::Rounding(mode) => Rvalue::RoundingCast(mode, from, to, value),
                How::Truncating => Rvalue::TruncatingCast(from, to, value),
                How::Saturating => Rvalue::SaturatingCast(from, to, value),
            },
        );
        match to {
            Ty::Float(_) => w.compute(self.result(), Rvalue::BitCast(to, self.result(), cast)),
            Ty::MaybeNan(format) => {
                let float = Ty::Float(format);
                let chosen = w.compute(float, Rvalue::ChooseBits(format, cast));
                w.compute(self.result(), Rvalue::BitCast(float, self.result(), chosen))
            }
            _ => cast,
        }
    }

    fn subject(self) -> PackedFunction {
        let mut w = Writer {
            locals: vec![self.from],
            body: BodyBuf::new(),
        };
        let result = self.write(&mut w, Copy(0));
        w.finish(1, self.result(), result)
    }

    /// Nothing if the cast isn't defined there.
    fn expected(self, bits: u128) -> Option<u128> {
        let mut w = Writer {
            locals: Vec::new(),
            body: BodyBuf::new(),
        };
        let result = self.write(&mut w, Operand::constant(self.from, bits));
        let program = Program {
            functions: vec![(Fixed::Main.id(), w.finish(0, self.result(), result))],
            declarations: Vec::new(),
        };
        match interpret(&program, &Options::new()).outcome() {
            Outcome::Returned(found) => Some(found),
            _ => None,
        }
    }
}

fn casts(integer: Ty, format: Format) -> Vec<Cast> {
    let mut all = Vec::new();
    for float in [Ty::Float(format), Ty::MaybeNan(format)] {
        for how in [How::Exactly, How::Rounding(Strict)] {
            let (from, to) = (integer, float);
            all.push(Cast { how, from, to });
        }
        for how in [How::Exactly, How::Truncating, How::Saturating] {
            let (from, to) = (float, integer);
            all.push(Cast { how, from, to });
        }
    }
    all.push(Cast {
        how: How::Rounding(AnyNan),
        from: integer,
        to: Ty::Float(format),
    });
    all
}

/// Powers of two, the halves between floats of either format, their neighbors and their negations.
fn integers() -> Vec<u128> {
    let mut all = vec![0, 3, 0x1234_5678_9ABC_DEF0_0FED_CBA9_8765_4321];
    for top in [0u32, 24, 53, 62, 63, 64, 65, 100, 126, 127] {
        let power = 1u128 << top;
        all.push(power);
        all.push(power - 1);
        all.push(power + 1);
        for digits in [24, 53] {
            if top >= digits {
                let half = power >> digits;
                all.push(power + half);
                all.push(power + half + 1);
                all.push(power + 3 * half);
                all.push(power + 3 * half - 1);
            }
        }
    }
    for index in 0..all.len() {
        all.push(all[index].wrapping_neg());
    }
    all
}

/// The ends of each range, the smallest and the largest numbers, infinities and NaNs.
fn floats(format: Format) -> Vec<u128> {
    let (fraction_bits, bias): (u32, u128) = match format {
        Format::Binary32 => (23, 127),
        Format::Binary64 => (52, 1023),
    };
    let mut exponents = vec![0, 1, 2 * bias, 2 * bias + 1, bias - 1];
    for power in [0, 1, 23, 52, 62, 63, 64, 65, 126, 127, 128] {
        exponents.push(bias + power);
    }
    let (mut all, unit) = (Vec::new(), 1u128 << fraction_bits);
    for exponent in exponents {
        for fraction in [0, 1, unit / 2, unit - 1] {
            all.push(exponent * unit + fraction);
            all.push((2 * bias + 2 + exponent) * unit + fraction);
        }
    }
    all
}

/// It prints `y` if every result is right. Also gives how many there are.
pub fn program(integer: IntTy, format: Format) -> (Program, u64) {
    let mut w = Writer {
        locals: vec![Ty::NonNull],
        body: BodyBuf::new(),
    };
    let (mut functions, mut checked) = (Vec::new(), 0);
    let mut differs = Constant(Ty::Bool, 0);
    for cast in casts(Ty::Int(integer), format) {
        let id = ItemId::from_bits(FIRST_SUBJECT + functions.len() as u64);
        functions.push((id, cast.subject()));
        let values = match cast.from {
            Ty::Int(_) => integers(),
            _ => floats(format),
        };
        let ty = cast.result();
        w.locals.push(ty);
        let found = w.locals.len() as u32 - 1;
        let any = w.compute(Ty::Bool, Rvalue::Operand(differs));
        let wrong = w.locals.len() as u32;
        w.locals.push(Ty::Bool);
        for bits in values {
            let Some(wanted) = cast.expected(bits) else {
                continue;
            };
            let arguments = [Operand::constant(cast.from, bits)];
            let callee = FunctionRef::Function(id, List::new(&[]));
            let test = Rvalue::Binary(Ne, ty, Copy(found), Operand::constant(ty, wanted));
            let either = Rvalue::Binary(BitOr, Ty::Bool, any, Copy(wrong));
            w.body
                .push(&Statement::Call(found, callee, List::new(&arguments)));
            w.body.push(&Statement::Assign(wrong, test));
            w.body.push(&Statement::Assign(wrong - 1, either));
            checked += 1;
        }
        differs = any;
    }
    functions.push((Fixed::Main.id(), w.report(differs)));
    let program = Program {
        functions,
        declarations: Vec::new(),
    };
    (program, checked)
}
