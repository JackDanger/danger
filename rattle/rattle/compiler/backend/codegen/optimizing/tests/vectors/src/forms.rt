// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The cases of each form: every type of lane, size, kind of operand and destination.

use crate::cases::{Case, Conversion, Input, Op, Style};
use crate::patterns::patterns;
use crate::pools::{Pool, bits_in, format_of, is_signed, mixed, value};
use crate::writer::{Shape, WORD};
use mir::BinaryOp::*;
use mir::Format::{Binary32, Binary64};
use mir::IntTy::{I8, I16, I32, I64, U8, U16, U32, U64};
use mir::Mode::{AnyNan, Saturating, Strict, Wrapping};
use mir::{BinaryOp, Mode, Rounding, Ty, UnaryOp};

pub const FORMS: [&'static str; 26] = [
    "probe",
    "moved",
    "add",
    "sub",
    "mul",
    "bits",
    "min-max",
    "shl",
    "shr",
    "unary",
    "float",
    "float-unary",
    "test",
    "test-float",
    "cast",
    "cast-float",
    "select",
    "select-bits",
    "fold",
    "get-lane",
    "set-lane",
    "shuffle",
    "swizzle",
    "bitmask",
    "reinterpret",
    "unlisted",
];

const INTEGERS: [Ty; 9] = [
    Ty::Int(U8),
    Ty::Int(I8),
    Ty::Int(U16),
    Ty::Int(I16),
    Ty::Int(U32),
    Ty::Int(I32),
    Ty::Int(U64),
    Ty::Int(I64),
    Ty::Usize,
];

const FLOATS: [Ty; 4] = [
    Ty::Float(Binary32),
    Ty::Float(Binary64),
    Ty::MaybeNan(Binary32),
    Ty::MaybeNan(Binary64),
];

const TESTS: [BinaryOp; 6] = [Eq, Ne, Lt, Le, Gt, Ge];

const MOST_BYTES: u32 = 64;

/// How many of a pool's first values are tried as constants.
const CONSTANTS: u32 = 6;

#[derive(Drop)]
struct Cases {
    all: Vec<Case>,
    /// If not, constants and styles take turns.
    has_every_choice: bool,
    turn: usize,
}

pub fn cases(form: &str, has_every_choice: bool) -> Vec<Case> {
    let mut cases = Cases {
        all: Vec::new(),
        has_every_choice,
        turn: 0,
    };
    match form {
        "probe" => cases.probes(),
        "moved" => cases.moves(),
        "add" => cases.arithmetic(&[Add(Wrapping), Add(Saturating), Add(Strict)]),
        "sub" => cases.arithmetic(&[Sub(Wrapping), Sub(Saturating), Sub(Strict)]),
        "mul" => cases.arithmetic(&[Mul(Wrapping), Mul(Saturating), Mul(Strict)]),
        "bits" => cases.arithmetic(&[BitAnd, BitOr, BitXor]),
        "min-max" => cases.arithmetic(&[Min(Strict), Max(Strict)]),
        "shl" => cases.shifts(&[Shl(Wrapping), Shl(Strict)]),
        "shr" => cases.shifts(&[Shr(Wrapping), Shr(Strict)]),
        "unary" => cases.unary(),
        "float" => cases.floats(),
        "float-unary" => cases.float_unary(),
        "test" => cases.tests(&INTEGERS),
        "test-float" => cases.tests(&FLOATS),
        "cast" => cases.casts(),
        "cast-float" => cases.float_casts(),
        "select" => cases.selects(),
        "select-bits" => cases.selects_by_bits(),
        "fold" => cases.folds(),
        "get-lane" => cases.lane_accesses(false),
        "set-lane" => cases.lane_accesses(true),
        "shuffle" => cases.shuffles(),
        "swizzle" => cases.swizzles(),
        "bitmask" => cases.bitmasks(),
        "reinterpret" => cases.reinterprets(),
        _ => cases.unlisted(),
    }
    let Cases { all, .. } = cases;
    all
}

fn every_type() -> Vec<Ty> {
    let mut types = INTEGERS.to_vec();
    types.extend_from_slice(&FLOATS);
    types
}

/// The counts of lanes that suit all of these types.
fn counts(types: &[Ty]) -> Vec<u32> {
    let (mut counts, mut count) = (Vec::new(), 1);
    while types
        .iter()
        .all(|&ty| count * bits_in(ty) <= 8 * MOST_BYTES)
    {
        counts.push(count);
        count *= 2;
    }
    counts
}

fn signed_like(ty: Ty) -> Ty {
    match bits_in(ty) {
        8 => Ty::Int(I8),
        16 => Ty::Int(I16),
        32 => Ty::Int(I32),
        _ => Ty::Int(I64),
    }
}

fn unsigned_like(ty: Ty) -> Ty {
    match bits_in(ty) {
        8 => Ty::Int(U8),
        16 => Ty::Int(U16),
        32 => Ty::Int(U32),
        _ => Ty::Int(U64),
    }
}

/// A mask for lanes of this type: of their width, and of another.
fn masks(ty: Ty) -> [Ty; 2] {
    [
        signed_like(ty),
        if bits_in(ty) == 8 {
            Ty::Int(U16)
        } else {
            Ty::Int(U8)
        },
    ]
}

/// The mode in which arithmetic takes any operands.
fn total_mode(ty: Ty) -> Mode {
    if matches!(ty, Ty::Float(_)) {
        AnyNan
    } else {
        Strict
    }
}

fn is_strict(op: BinaryOp) -> bool {
    matches!(
        op,
        Add(Strict) | Sub(Strict) | Mul(Strict) | Div(_) | Rem(_) | Shl(Strict) | Shr(Strict)
    )
}

fn lane_type(shape: Shape) -> Ty {
    match shape {
        Shape::Scalar(ty) | Shape::Vector(ty, _) | Shape::Array(ty, _) | Shape::Wrapped(ty, _) =>
            ty,
    }
}

fn has_exact_bits(op: Op) -> bool {
    match op {
        Op::Unary(op, _) => matches!(op, UnaryOp::Neg | UnaryOp::Abs(_) | UnaryOp::Canonical),
        Op::Binary(op, _) => op == CopySign,
        Op::MulAdd(..) | Op::ChooseBits(_) | Op::Fold(_) => false,
        Op::Cast(how, _, _) => how == Conversion::Bits,
        _ => true,
    }
}

impl Cases {
    /// Adds a case in each style. A total operation is defined on its own results.
    fn add(&mut self, op: Op, inputs: [Input; 3], made: Shape, indices: &[u32], is_total: bool) {
        let leader = self.all.len();
        let has_constant = inputs.iter().any(|it| matches!(it, Input::Constant(..)));
        let mut styles = vec![Style::Loaded(None)];
        if !has_constant {
            styles.push(Style::Passed(None));
            styles.push(Style::Wrapped);
        }
        for at in 0..3 {
            if inputs[at].shape() == Some(made) {
                styles.push(Style::Loaded(Some(at)));
                styles.push(Style::Passed(Some(at)));
                if is_total {
                    styles.push(Style::Looped(at));
                }
            }
        }
        if inputs[0] == inputs[1] && inputs[0].shape().is_some() {
            styles.push(Style::Doubled(None));
            if inputs[0].shape() == Some(made) {
                styles.push(Style::Doubled(Some(0)));
            }
        }

        if !self.has_every_choice && styles.len() > 1 {
            styles = vec![styles[0], styles[1 + self.next(styles.len() - 1)]];
        }

        let nan_width = match lane_type(made) {
            Ty::Float(_) if has_exact_bits(op) => 0,
            Ty::Float(_) | Ty::MaybeNan(_) => bits_in(lane_type(made)),
            _ => 0,
        };
        for style in styles {
            let leader = match style {
                Style::Looped(_) | Style::Doubled(_) => self.all.len(),
                _ => leader,
            };
            self.all.push(Case {
                op,
                inputs,
                result: made,
                indices: indices.to_vec(),
                style,
                nan_width,
                leader,
            });
        }
    }

    fn next(&mut self, count: usize) -> usize {
        self.turn += 1;
        mixed(self.turn as u64) as usize % count
    }

    /// The places in a pool of the constants to try.
    fn constants(&mut self, count: u32) -> Vec<u32> {
        if self.has_every_choice {
            (0..count).collect()
        } else {
            vec![self.next(count as usize) as u32]
        }
    }

    fn one(&mut self, op: Op, input: Input, made: Shape, is_total: bool) {
        self.add(
            op,
            [input, Input::Absent, Input::Absent],
            made,
            &[],
            is_total,
        );
    }

    /// With a vector, a scalar or a constant for the operand.
    fn each_one(&mut self, op: Op, from: (Ty, Pool), to: Ty, is_total: bool) {
        for count in counts(&[from.0, to]) {
            let result = Shape::Vector(to, count);
            self.one(op, Input::Vector(from.0, count, from.1), result, is_total);
            self.one(op, Input::Loaded(from.0, from.1), result, false);
            for at in self.constants(2) {
                let bits = value(from.1, from.0, at);
                self.one(op, Input::Constant(from.0, bits), result, false);
            }
        }
    }

    /// The same for either of two operands.
    fn each_two(&mut self, op: Op, left: (Ty, Pool), right: (Ty, Pool), to: Ty, is_total: bool) {
        for count in counts(&[left.0, right.0, to]) {
            let result = Shape::Vector(to, count);
            let first = Input::Vector(left.0, count, left.1);
            let second = Input::Vector(right.0, count, right.1);
            let (one, other) = (
                Input::Loaded(left.0, left.1),
                Input::Loaded(right.0, right.1),
            );

            let mut pairs = vec![(first, second), (first, other), (one, second), (one, other)];
            for at in self.constants(CONSTANTS) {
                pairs.push((first, Input::Constant(right.0, value(right.1, right.0, at))));
                pairs.push((Input::Constant(left.0, value(left.1, left.0, at)), second));
            }
            for (a, b) in pairs {
                self.add(op, [a, b, Input::Absent], result, &[], is_total);
            }
        }
    }

    fn probes(&mut self) {
        for ty in every_type() {
            for count in counts(&[ty]) {
                let lanes = Input::Vector(ty, count, Pool::Edges);
                let others = [
                    Input::Loaded(ty, Pool::Edges),
                    Input::Constant(ty, 0x80),
                    lanes,
                ];
                for other in others {
                    for test in [Eq, Lt] {
                        let (mask, last) =
                            (signed_like(ty), Input::Vector(ty, count, Pool::Distinct));
                        let (probe, chosen) =
                            (Op::Probe(test, ty, mask), Op::Chosen(test, ty, mask));
                        self.add(
                            probe,
                            [lanes, other, Input::Absent],
                            Shape::Scalar(WORD),
                            &[],
                            false,
                        );
                        self.add(
                            chosen,
                            [lanes, other, last],
                            Shape::Vector(ty, count),
                            &[],
                            true,
                        );
                    }
                }
            }
        }
    }

    fn moves(&mut self) {
        for ty in every_type() {
            self.each_one(Op::Same, (ty, Pool::Edges), ty, true);
            for count in counts(&[ty]) {
                let result = Shape::Vector(ty, count);
                self.one(
                    Op::Moved,
                    Input::Vector(ty, count, Pool::Distinct),
                    result,
                    false,
                );
                if format_of(ty).is_none() {
                    self.one(Op::Indices, Input::Absent, result, false);
                }
            }
        }
    }

    fn arithmetic(&mut self, ops: &[BinaryOp]) {
        for &op in ops {
            for ty in INTEGERS {
                let (left, right) = match op {
                    Div(_) | Rem(_) => (Pool::Edges, Pool::Divisors),
                    _ if is_strict(op) => (Pool::Upper, Pool::Lower),
                    _ => (Pool::Edges, Pool::Edges),
                };
                self.each_two(
                    Op::Binary(op, ty),
                    (ty, left),
                    (ty, right),
                    ty,
                    !is_strict(op),
                );
            }
        }
    }

    fn shifts(&mut self, ops: &[BinaryOp]) {
        for &op in ops {
            for ty in INTEGERS {
                let amounts = if is_strict(op) {
                    Pool::Below(bits_in(ty))
                } else {
                    Pool::Amounts(bits_in(ty))
                };
                let mut types = vec![ty];
                for at in self.constants(3) {
                    types.push([Ty::Int(U32), Ty::Int(I8), Ty::Int(U64)][at as usize]);
                }
                for by in types {
                    let each = Op::Binary(op, ty);
                    self.each_two(each, (ty, Pool::Edges), (by, amounts), ty, !is_strict(op));
                }
            }
        }
    }

    fn unary(&mut self) {
        for ty in INTEGERS {
            self.each_one(Op::Unary(UnaryOp::Not, ty), (ty, Pool::Edges), ty, true);
            if is_signed(ty) {
                self.each_one(Op::Unary(UnaryOp::Neg, ty), (ty, Pool::Lower), ty, true);
                for mode in [Wrapping, Saturating] {
                    self.each_one(
                        Op::Unary(UnaryOp::Abs(mode), ty),
                        (ty, Pool::Edges),
                        ty,
                        true,
                    );
                }
                self.each_one(
                    Op::Unary(UnaryOp::Abs(Strict), ty),
                    (ty, Pool::Lower),
                    ty,
                    true,
                );
            }
        }
    }

    fn floats(&mut self) {
        for ty in FLOATS {
            let mode = total_mode(ty);
            for op in [
                Add(mode),
                Sub(mode),
                Mul(mode),
                Div(mode),
                Min(mode),
                Max(mode),
            ] {
                self.each_two(
                    Op::Binary(op, ty),
                    (ty, Pool::Edges),
                    (ty, Pool::Edges),
                    ty,
                    true,
                );
            }
            for op in [Add(Strict), Div(Strict), Min(Strict)] {
                self.each_two(
                    Op::Binary(op, ty),
                    (ty, Pool::Upper),
                    (ty, Pool::Lower),
                    ty,
                    false,
                );
            }
        }
    }

    fn float_unary(&mut self) {
        for ty in FLOATS {
            let mode = total_mode(ty);
            let ops = [
                UnaryOp::Neg,
                UnaryOp::Abs(Strict),
                UnaryOp::Sqrt(mode),
                UnaryOp::ToWhole(mode, Rounding::TowardZero),
                UnaryOp::ToWhole(mode, Rounding::TowardNegative),
                UnaryOp::ToWhole(mode, Rounding::TowardPositive),
                UnaryOp::ToWhole(mode, Rounding::TiesAway),
                UnaryOp::ToWhole(mode, Rounding::TiesEven),
            ];
            for op in ops {
                self.each_one(Op::Unary(op, ty), (ty, Pool::Edges), ty, true);
            }
            if let Some(format) = format_of(ty) {
                let canonical = Op::Unary(UnaryOp::Canonical, ty);
                self.each_one(canonical, (ty, Pool::Edges), Ty::Float(format), true);
            }
            for count in counts(&[ty]) {
                let (lanes, one) = (
                    Input::Vector(ty, count, Pool::Edges),
                    Input::Loaded(ty, Pool::Edges),
                );
                for inputs in [
                    [lanes, lanes, lanes],
                    [lanes, one, lanes],
                    [lanes, lanes, one],
                ] {
                    self.add(
                        Op::MulAdd(mode, ty),
                        inputs,
                        Shape::Vector(ty, count),
                        &[],
                        true,
                    );
                }
            }
        }
    }

    fn tests(&mut self, types: &[Ty]) {
        for &ty in types {
            for test in TESTS {
                for mask in masks(ty) {
                    let each = (ty, Pool::Edges);
                    self.each_two(Op::Test(test, ty), each, each, mask, true);
                }
            }
            if format_of(ty).is_some() {
                self.each_one(Op::IsNan(ty), (ty, Pool::Edges), signed_like(ty), false);
            } else if !is_signed(ty) {
                let each = (ty, Pool::Edges);
                self.each_two(Op::Test(Le, ty), each, each, ty, true);
            }
        }
    }

    fn cast(&mut self, how: Conversion, from: Ty, pool: Pool, to: Ty) {
        self.each_one(Op::Cast(how, from, to), (from, pool), to, false);
    }

    fn casts(&mut self) {
        for from in INTEGERS {
            for to in INTEGERS {
                self.cast(Conversion::Plain, from, Pool::Exact(to), to);
                self.cast(Conversion::Truncating, from, Pool::Edges, to);
                self.cast(Conversion::Saturating, from, Pool::Edges, to);
            }
        }
    }

    fn float_casts(&mut self) {
        for float in FLOATS {
            for int in INTEGERS {
                self.cast(Conversion::Plain, int, Pool::Exact(float), float);
                self.cast(Conversion::Rounding(Strict), int, Pool::Edges, float);
                self.cast(Conversion::Plain, float, Pool::Exact(int), int);
                self.cast(Conversion::Truncating, float, Pool::Truncated(int), int);
                self.cast(Conversion::Saturating, float, Pool::Around(int), int);
            }
            for to in FLOATS {
                self.cast(Conversion::Plain, float, Pool::Exact(to), to);
                self.cast(Conversion::Rounding(total_mode(to)), float, Pool::Edges, to);
            }
            match float {
                Ty::MaybeNan(format) => {
                    let plain = Ty::Float(format);
                    self.each_one(Op::ChooseBits(format), (float, Pool::Edges), plain, false);
                }
                _ => {
                    self.cast(Conversion::Bits, float, Pool::Edges, unsigned_like(float));
                    self.cast(Conversion::Bits, unsigned_like(float), Pool::Edges, float);
                }
            }
        }
    }

    fn selects(&mut self) {
        for ty in every_type() {
            for mask in masks(ty) {
                for count in counts(&[ty, mask]) {
                    let flags = Input::Vector(mask, count, Pool::Edges);
                    let mut sides = vec![
                        Input::Vector(ty, count, Pool::Distinct),
                        Input::Loaded(ty, Pool::Distinct),
                    ];
                    for at in self.constants(3) {
                        sides.push(Input::Constant(ty, value(Pool::Edges, ty, at)));
                    }
                    for &on_true in &sides {
                        for &on_false in &sides {
                            let inputs = [flags, on_true, on_false];
                            self.add(Op::Select, inputs, Shape::Vector(ty, count), &[], true);
                        }
                    }
                }
            }
        }
    }

    fn selects_by_bits(&mut self) {
        for ty in every_type() {
            for count in counts(&[ty]) {
                for (bits, width) in [(U8, 8), (U16, 16), (U32, 32), (U64, 64)] {
                    if width < count {
                        continue;
                    }
                    let mask = Ty::Int(bits);
                    let mut all = vec![
                        Input::Loaded(mask, Pool::Edges),
                        Input::Loaded(mask, Pool::Distinct),
                    ];
                    for at in self.constants(3) {
                        all.push(Input::Constant(mask, value(Pool::Distinct, mask, at)));
                    }
                    let sides = [
                        Input::Vector(ty, count, Pool::Distinct),
                        Input::Loaded(ty, Pool::Distinct),
                        Input::Constant(ty, value(Pool::Edges, ty, 1)),
                    ];
                    for flags in all {
                        for &on_true in &sides {
                            for &on_false in &sides {
                                let (inputs, shape) =
                                    ([flags, on_true, on_false], Shape::Vector(ty, count));
                                self.add(Op::SelectByBits, inputs, shape, &[], true);
                            }
                        }
                    }
                }
            }
        }
    }

    fn folds(&mut self) {
        for ty in every_type() {
            let mode = total_mode(ty);
            let ops = match format_of(ty) {
                Some(_) => vec![Add(mode), Sub(mode), Mul(mode), Min(mode), Max(mode)],
                None => vec![
                    Add(Wrapping),
                    Sub(Wrapping),
                    Mul(Wrapping),
                    Add(Saturating),
                    BitAnd,
                    BitOr,
                    BitXor,
                    Min(Strict),
                    Max(Strict),
                ],
            };
            for op in ops {
                for count in counts(&[ty]) {
                    for pool in [Pool::Edges, Pool::Distinct] {
                        let mut starts = vec![Input::Loaded(ty, pool)];
                        for at in self.constants(5) {
                            starts.push(Input::Constant(ty, value(Pool::Edges, ty, at)));
                        }
                        for start in starts {
                            let inputs = [start, Input::Vector(ty, count, pool), Input::Absent];
                            self.add(Op::Fold(op), inputs, Shape::Scalar(ty), &[], true);
                        }
                    }
                }
            }
        }
    }

    fn lane_accesses(&mut self, is_set: bool) {
        for ty in every_type() {
            for count in counts(&[ty]) {
                let mut indices = Vec::new();
                for by in [Ty::Usize, Ty::Int(U32), Ty::Int(I8)] {
                    indices.push(Input::Loaded(by, Pool::Below(count)));
                }
                for at in 0..count {
                    indices.push(Input::Constant(Ty::Usize, at as u64));
                }
                let lanes = Input::Vector(ty, count, Pool::Distinct);
                for index in indices {
                    if !is_set {
                        let inputs = [lanes, index, Input::Absent];
                        self.add(Op::GetLane, inputs, Shape::Scalar(ty), &[], false);
                        continue;
                    }
                    let constant = Input::Constant(ty, value(Pool::Edges, ty, 2));
                    for new in [Input::Loaded(ty, Pool::Edges), constant] {
                        let result = Shape::Vector(ty, count);
                        self.add(Op::SetLane, [lanes, index, new], result, &[], true);
                    }
                }
            }
        }
    }

    fn shuffles(&mut self) {
        for ty in every_type() {
            if is_signed(ty) && !self.has_every_choice {
                continue;
            }
            for first in counts(&[ty]) {
                for second in [first, 1, first * 2] {
                    for made in [first, first / 2, first * 2] {
                        let most = second.max(made) * bits_in(ty);
                        if made == 0 || most > 8 * MOST_BYTES {
                            continue;
                        }
                        let inputs = [
                            Input::Vector(ty, first, Pool::Distinct),
                            Input::Vector(ty, second, Pool::Distinct),
                            Input::Absent,
                        ];
                        for indices in patterns(first, second, made) {
                            let result = Shape::Vector(ty, made);
                            self.add(Op::Shuffle, inputs, result, &indices, true);
                        }
                    }
                }
            }
        }
    }

    fn swizzles(&mut self) {
        for ty in INTEGERS {
            for by in [ty, Ty::Int(U8), Ty::Int(U32)] {
                for count in counts(&[ty, by]) {
                    for entries in counts(&[ty]) {
                        self.swizzle(None, ty, entries, by, count, entries);
                        if entries <= count {
                            self.swizzle(Some(entries), ty, count, by, count, entries);
                        }
                    }
                }
            }
        }
    }

    fn swizzle(&mut self, block: Option<u32>, ty: Ty, entries: u32, by: Ty, count: u32, end: u32) {
        let inputs = [
            Input::Vector(ty, entries, Pool::Distinct),
            Input::Vector(by, count, Pool::Indices(end)),
            Input::Absent,
        ];
        let is_total = !is_signed(by);
        self.add(
            Op::Swizzle(block),
            inputs,
            Shape::Vector(ty, count),
            &[],
            is_total,
        );
    }

    fn bitmasks(&mut self) {
        for ty in INTEGERS {
            for count in counts(&[ty]) {
                for pool in [Pool::Edges, Pool::Distinct] {
                    let lanes = Input::Vector(ty, count, pool);
                    self.one(Op::Bitmask, lanes, Shape::Scalar(WORD), false);
                }
            }
        }
    }

    fn reinterprets(&mut self) {
        for from in every_type() {
            for to in every_type() {
                for count in counts(&[from]) {
                    let made = count * bits_in(from) / bits_in(to);
                    if made > 0 && !matches!(from, Ty::MaybeNan(_)) {
                        let lanes = Input::Vector(from, count, Pool::Distinct);
                        self.one(Op::Reinterpret, lanes, Shape::Vector(to, made), true);
                    }
                }
            }
        }
    }

    /// Operators that no library has asked for yet.
    fn unlisted(&mut self) {
        self.arithmetic(&[Div(Strict), Rem(Strict), BitNand]);
        for ty in INTEGERS {
            for op in [RotateLeft, RotateRight] {
                let amounts = (ty, Pool::Amounts(bits_in(ty)));
                self.each_two(Op::Binary(op, ty), (ty, Pool::Edges), amounts, ty, true);
            }
            let ops = [
                UnaryOp::LeadingZeros,
                UnaryOp::TrailingZeros,
                UnaryOp::CountOnes,
                UnaryOp::SwapBytes,
                UnaryOp::ReverseBits,
            ];
            for op in ops {
                self.each_one(Op::Unary(op, ty), (ty, Pool::Edges), ty, true);
            }
        }
        for ty in [FLOATS[0], FLOATS[1]] {
            for op in [CopySign, Minimum(AnyNan), Maximum(AnyNan)] {
                self.each_two(
                    Op::Binary(op, ty),
                    (ty, Pool::Edges),
                    (ty, Pool::Edges),
                    ty,
                    true,
                );
            }
        }
    }
}
