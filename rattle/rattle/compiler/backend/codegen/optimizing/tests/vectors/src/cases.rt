// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A case is one operation on vectors, in a function of its own.

use crate::pools::{Pool, bits_in, type_name};
use crate::writer::{Shape, WORD, Writer};
use mir::Operand::{Constant, Copy};
use mir::{
    BinaryOp, Format, List, Local, Mask, Mode, Operand, PackedFunction, Rvalue, Statement, Ty,
    UnaryOp, VectorOp,
};

/// A static that holds how often a loop turns.
pub const TURNS: u64 = 21;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Conversion {
    Plain,
    Truncating,
    Saturating,
    Rounding(Mode),
    Bits,
}

#[derive(Clone, Copy, Debug)]
pub enum Op {
    Same,
    Unary(UnaryOp, Ty),
    Binary(BinaryOp, Ty),
    MulAdd(Mode, Ty),
    Cast(Conversion, Ty, Ty),
    ChooseBits(Format),
    Test(BinaryOp, Ty),
    IsNan(Ty),
    Indices,
    Select,
    SelectByBits,
    Fold(BinaryOp),
    GetLane,
    SetLane,
    Shuffle,
    Swizzle(Option<u32>),
    Bitmask,
    Reinterpret,
    /// Nothing but the way in and the way out.
    Moved,
    /// The bitmask of a test, whose mask has lanes of the second type.
    Probe(BinaryOp, Ty, Ty),
    /// Selects the first or the last operand, by a test of the first two.
    Chosen(BinaryOp, Ty, Ty),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Input {
    Absent,
    Vector(Ty, u32, Pool),
    /// A scalar that is known only at run time.
    Loaded(Ty, Pool),
    Constant(Ty, u64),
}

impl Input {
    pub fn shape(self) -> Option<Shape> {
        match self {
            Input::Vector(ty, count, _) => Some(Shape::Vector(ty, count)),
            Input::Loaded(ty, _) => Some(Shape::Scalar(ty)),
            _ => None,
        }
    }

    fn name(self) -> String {
        match self {
            Input::Absent => String::new(),
            Input::Vector(ty, count, _) => format!(" {}x{}", type_name(ty), count),
            Input::Loaded(ty, _) => format!(" {}", type_name(ty)),
            Input::Constant(ty, bits) => format!(" {}_{}", bits, type_name(ty)),
        }
    }
}

/// How the operands come and where the result goes. A number is the operand that the result replaces.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Style {
    Loaded(Option<usize>),
    Passed(Option<usize>),
    Wrapped,
    /// The first operand is the second too.
    Doubled(Option<usize>),
    Looped(usize),
}

#[derive(Drop)]
pub struct Case {
    pub op: Op,
    pub inputs: [Input; 3],
    pub result: Shape,
    pub indices: Vec<u32>,
    pub style: Style,
    /// The width of the floats whose NaNs may have any bits, or 0.
    pub nan_width: u32,
    /// The case that the interpreter runs to tell what this one gives.
    pub leader: usize,
}

impl Case {
    pub fn name(&self) -> String {
        let mut name = format!("{:?} {:?}", self.style, self.op);
        for input in self.inputs {
            name.push_str(&input.name());
        }
        match self.result {
            Shape::Vector(ty, count) => name.push_str(&format!(" -> {}x{}", type_name(ty), count)),
            _ => name.push_str(" -> scalar"),
        }
        if !self.indices.is_empty() {
            name.push_str(&format!(" {:?}", self.indices));
        }
        name
    }

    /// What each operand is, and the size of a vector.
    pub fn kind(&self) -> String {
        let (mut kind, mut bytes) = (String::new(), 0);
        for input in self.inputs {
            match input {
                Input::Absent => {}
                Input::Vector(..) => kind.push('v'),
                Input::Loaded(..) => kind.push('s'),
                Input::Constant(..) => kind.push('c'),
            }
        }
        for shape in [
            self.inputs[1].shape(),
            self.inputs[0].shape(),
            Some(self.result),
        ] {
            if let Some(Shape::Vector(ty, count)) = shape {
                bytes = bits_in(ty) / 8 * count;
            }
        }
        format!("{} {} bytes", kind, bytes)
    }

    pub fn is_passed(&self) -> bool {
        matches!(self.style, Style::Passed(_) | Style::Wrapped)
    }

    /// Takes a pointer for each operand and one for the result.
    pub fn entry(&self, passed_to: u64) -> PackedFunction {
        let mut writer = Writer::new(&[Shape::Scalar(Ty::NonNull); 4]);
        let mut operands = [Constant(Ty::Unit, 0); 3];
        let mut arguments = Vec::new();
        for at in 0..3 {
            operands[at] = fetch(&mut writer, self.inputs[at], Copy(at as u32));
            if let Some(shape) = self.inputs[at].shape() {
                arguments.push(self.wrap(&mut writer, shape, operands[at]));
            }
        }

        let result = if self.is_passed() {
            let returned = writer.call(self.outer(self.result), passed_to, &arguments);
            self.unwrap(&mut writer, self.result, returned)
        } else {
            self.apply(&mut writer, operands)
        };
        put(&mut writer, self.result, result, Copy(3));
        writer.finish(Shape::Scalar(Ty::Unit), Constant(Ty::Unit, 0))
    }

    /// Takes and gives values.
    pub fn passed(&self) -> PackedFunction {
        let mut parameters = Vec::new();
        for input in self.inputs {
            if let Some(shape) = input.shape() {
                parameters.push(self.outer(shape));
            }
        }

        let mut writer = Writer::new(&parameters);
        let (mut operands, mut next) = ([Constant(Ty::Unit, 0); 3], 0);
        for at in 0..3 {
            if let Some(shape) = self.inputs[at].shape() {
                operands[at] = self.unwrap(&mut writer, shape, Copy(next));
                next += 1;
            } else if let Input::Constant(ty, bits) = self.inputs[at] {
                operands[at] = Constant(ty, bits);
            }
        }
        let result = self.apply(&mut writer, operands);
        let result = self.wrap(&mut writer, self.result, result);
        writer.finish(self.outer(self.result), result)
    }

    fn outer(&self, shape: Shape) -> Shape {
        match (self.style, shape) {
            (Style::Wrapped, Shape::Vector(ty, count)) => Shape::Wrapped(ty, count),
            _ => shape,
        }
    }

    fn wrap(&self, writer: &mut Writer, shape: Shape, value: Operand) -> Operand {
        let outer = self.outer(shape);
        if outer == shape {
            return value;
        }
        let ty = writer.ty(outer);
        writer.compute(outer, Rvalue::Construct(ty, 0, List::new(&[value])))
    }

    fn unwrap(&self, writer: &mut Writer, shape: Shape, value: Operand) -> Operand {
        if self.outer(shape) == shape {
            return value;
        }
        writer.compute(shape, Rvalue::Extract(value, 0, 0))
    }

    fn apply(&self, writer: &mut Writer, mut operands: [Operand; 3]) -> Operand {
        let over = match self.style {
            Style::Loaded(over) | Style::Passed(over) | Style::Doubled(over) => over,
            Style::Looped(over) => Some(over),
            Style::Wrapped => None,
        };
        if let Style::Doubled(_) = self.style {
            operands[1] = operands[0];
        }
        let local = match over.map(|at| operands[at]) {
            Some(Copy(local)) => local,
            _ => writer.local(self.result),
        };

        if let Style::Looped(_) = self.style {
            let pointer = writer.static_pointer(TURNS);
            let turns = writer.load(pointer, Shape::Scalar(WORD));
            let counter = writer.open_loop();
            self.operate(writer, local, operands);
            writer.close_loop(counter, Constant(WORD, 1), turns);
        } else {
            self.operate(writer, local, operands);
        }
        Copy(local)
    }

    fn operate(&self, writer: &mut Writer, local: Local, operands: [Operand; 3]) {
        let [a, b, c] = operands;
        let op = match self.op {
            Op::Same => VectorOp::EachLane(Rvalue::Operand(a)),
            Op::Unary(op, ty) => VectorOp::EachLane(Rvalue::Unary(op, ty, a)),
            Op::Binary(op, ty) => VectorOp::EachLane(Rvalue::Binary(op, ty, a, b)),
            Op::MulAdd(mode, ty) => VectorOp::EachLane(Rvalue::MulAdd(mode, ty, a, b, c)),
            Op::Cast(how, from, to) => VectorOp::EachLane(cast(how, from, to, a)),
            Op::ChooseBits(format) => VectorOp::EachLane(Rvalue::ChooseBits(format, a)),
            Op::Test(op, ty) => VectorOp::AllOnesIf(Rvalue::Binary(op, ty, a, b)),
            Op::IsNan(ty) => VectorOp::AllOnesIf(Rvalue::Unary(UnaryOp::IsNan, ty, a)),
            Op::Indices => VectorOp::LaneIndices,
            Op::Select => VectorOp::Select(Mask::TopBits(a), b, c),
            Op::SelectByBits => VectorOp::Select(Mask::SetBits(a), b, c),
            Op::Fold(op) => VectorOp::Fold(op, a, b),
            Op::GetLane => VectorOp::GetLane(a, b),
            Op::SetLane => VectorOp::SetLane(a, b, c),
            Op::Shuffle => VectorOp::Shuffle(a, b, List::new(&self.indices)),
            Op::Swizzle(block) => VectorOp::Swizzle(block, a, b),
            Op::Bitmask => VectorOp::ToBitmask(a),
            Op::Reinterpret => VectorOp::Reinterpret(a),
            Op::Moved => return writer.set(local, Rvalue::Operand(a)),
            Op::Probe(op, ty, mask) => VectorOp::ToBitmask(self.tested(writer, op, ty, mask, a, b)),
            Op::Chosen(op, ty, mask) => {
                let flags = self.tested(writer, op, ty, mask, a, b);
                VectorOp::Select(Mask::TopBits(flags), a, c)
            }
        };
        writer.push(Statement::Vector(local, op));
    }

    /// Spreads a scalar first, as the library does.
    fn tested(
        &self,
        writer: &mut Writer,
        op: BinaryOp,
        ty: Ty,
        mask: Ty,
        left: Operand,
        right: Operand,
    ) -> Operand {
        let Input::Vector(_, count, _) = self.inputs[0] else {
            return left;
        };
        let spread = VectorOp::EachLane(Rvalue::Operand(right));
        let right = writer.vector(Shape::Vector(ty, count), spread);
        let test = VectorOp::AllOnesIf(Rvalue::Binary(op, ty, left, right));
        writer.vector(Shape::Vector(mask, count), test)
    }
}

fn cast<'a>(how: Conversion, from: Ty, to: Ty, value: Operand) -> Rvalue<'a> {
    match how {
        Conversion::Plain => Rvalue::Cast(from, to, value),
        Conversion::Truncating => Rvalue::TruncatingCast(from, to, value),
        Conversion::Saturating => Rvalue::SaturatingCast(from, to, value),
        Conversion::Rounding(mode) => Rvalue::RoundingCast(mode, from, to, value),
        Conversion::Bits => Rvalue::BitCast(from, to, value),
    }
}

fn fetch(writer: &mut Writer, input: Input, pointer: Operand) -> Operand {
    match input {
        Input::Absent => Constant(Ty::Unit, 0),
        Input::Constant(ty, bits) => Constant(ty, bits),
        Input::Loaded(ty, _) => writer.load(pointer, Shape::Scalar(ty)),
        Input::Vector(ty, count, _) => {
            let array = writer.load(pointer, Shape::Array(ty, count));
            writer.vector(Shape::Vector(ty, count), VectorOp::FromArray(array))
        }
    }
}

fn put(writer: &mut Writer, shape: Shape, value: Operand, pointer: Operand) {
    let Shape::Vector(ty, count) = shape else {
        return writer.store(pointer, shape, value);
    };
    let array = writer.vector(Shape::Array(ty, count), VectorOp::ToArray(value));
    writer.store(pointer, Shape::Array(ty, count), array);
}
