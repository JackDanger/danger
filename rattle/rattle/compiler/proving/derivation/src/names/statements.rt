// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each statement is called, before repeats are told apart.

ghost { from Rattle.body.specs.Ranges use HasPlace, HasPoint, HasVariable, OperandIn, RvalueIn };
ghost { from Rattle.derivation.specs.Handles.Lookups use HasCall };
ghost { from Rattle.derivation.specs.Handles.Names use AreFlows };
ghost { from Rattle.derivation.specs.Handles.Reader use body_in };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::lookups::Call;
use crate::names::loops::variable_in;
use crate::names::subjects::{Subjects, or};
use crate::names::{joined, push_number, push_word};
use crate::operators::{is_checked_operator, result_of};
use crate::source::{Reader, first_operand};
use body::{BinaryOp, Operand, Place, Point, Rvalue, Statement, UnaryOp, Variable};
use types::{Head, Scalar};

impl Subjects {
    pub(crate) fn statement_name(&self, source: &Reader<'_>, point: Point) -> String
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires point { HasPoint (body_in source.now) point }
    {
        let function = source.function();
        match source.statement(point) {
            Statement::Assign(variable, value) => self.value_name(source, variable, value),
            Statement::Call(variable, callee, operands) => {
                self.call_name(source, variable, source.call(callee, operands))
            }
            Statement::Write(place, _) => joined("write", self.of_place(source, place)),
            Statement::Replace(place, ..) => joined("replace", self.of_place(source, place)),
            Statement::Drop(place, _) => {
                let (whole, part) = (
                    self.of_place(source, source.whole(function.places().root(place))),
                    self.of_place(source, place),
                );
                joined(
                    &joined("drop", whole),
                    if part == whole { "" } else { part },
                )
            }
            Statement::Unpack(place, _) => joined("unpack", self.of_place(source, place)),
            Statement::Scope(..) => self.scope_name(source, point),

            Statement::Branch(condition, ..) => self.branch_name(source, point, condition),
            Statement::Switch(place, ..) => self.switch_name(source, point, place),
            Statement::Block(_) => self.block_name(source, point),
            Statement::Loop(_) => self.loop_name(source, point),
            Statement::Await(it, _) => joined(
                "await",
                or(
                    self.holder(source, it.destination),
                    self.of_place(source, source.whole(it.future)),
                ),
            ),

            Statement::Exit(_) => String::from("exit"),
            Statement::Return(_) => String::from("returns"),
            Statement::Unreachable => String::from("unreachable"),
            Statement::Note(_) => String::from("prove"),
        }
    }

    fn scope_name(&self, source: &Reader<'_>, point: Point) -> String
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires point { HasPoint (body_in source.now) point }
    {
        if is_checked_operator(source.function(), point)
            && let Some(variable) = result_of(source.function(), point)
        {
            return joined(source.site_name(point), self.holder(source, variable));
        }
        String::from("scope")
    }

    fn branch_name(&self, source: &Reader<'_>, point: Point, condition: Operand) -> String
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires point { HasPoint (body_in source.now) point }
        requires condition { OperandIn (body_in source.now) condition }
    {
        joined("if", &self.test_name(source, point, condition))
    }

    fn switch_name(&self, source: &Reader<'_>, point: Point, place: Place) -> String
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires point { HasPoint (body_in source.now) point }
        requires place { HasPlace (body_in source.now) place }
    {
        if source.site_name(point) == "?" {
            joined("try", self.of_question(source, place))
        } else {
            joined("match", self.of_place(source, place))
        }
    }

    /// The call behind `*boxed` or `list[i]` goes by its receiver.
    fn call_name<'a>(&self, source: &Reader<'a>, variable: Variable, call: Call<'a>) -> String
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires variable { HasVariable (body_in source.now) variable }
        requires call { HasCall (body_in source.now) call }
    {
        let subject = match call.lender {
            Some(operand) => self.of_operand(source, operand),
            None => self.holder(source, variable),
        };
        joined(self.of_callee(source, call), subject)
    }

    fn value_name(&self, source: &Reader<'_>, variable: Variable, value: Rvalue) -> String
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires variable { HasVariable (body_in source.now) variable }
        requires value { RvalueIn (body_in source.now) value }
    {
        let operand = match first_operand(value) {
            Some(first) => self.of_operand(source, first),
            None => "",
        };
        let goes_to = or(self.destination(source, variable), operand);

        match value {
            Rvalue::Read(place) => joined("read", self.of_place(source, place)),
            Rvalue::VariantOf(place) => joined("match", self.of_place(source, place)),
            Rvalue::Take(place) => joined("take", self.of_place(source, place)),
            Rvalue::Address(place) => joined("address_of", self.of_place(source, place)),
            Rvalue::Borrow(_, place) | Rvalue::Reborrow(place) => {
                joined(
                    "borrow",
                    or(
                        or(
                            self.holder(source, variable),
                            self.receiving_call(source, variable),
                        ),
                        self.of_place(source, place),
                    ),
                )
            }
            Rvalue::Unary(UnaryOp::Neg, first) if is_integer(source, first) => joined(
                "overflow_neg",
                goes_to,
            ),
            Rvalue::Unary(UnaryOp::Neg, _) => joined("neg", goes_to),
            Rvalue::Binary(op, left, _) => joined(&operator_goal(source, op, left), goes_to),
            Rvalue::Cast(_) => joined("cast", goes_to),
            Rvalue::Construct(..) => joined("invariant_of", goes_to),
            Rvalue::ToTable(..) => joined("as_dyn", goes_to),
            Rvalue::ToPointer(_) => joined("as_pointer", goes_to),
            _ => joined("set", goes_to),
        }
    }

    /// Whether it turns a tag into a discriminant, by a cast and then by adding the first.
    pub(crate) fn converts_tag(&self, source: &Reader<'_>, value: Rvalue) -> bool
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires value { RvalueIn (body_in source.now) value }
    {
        let cast = match value {
            Rvalue::Binary(BinaryOp::Add, left, _) => self.assigned_to(source, left),
            _ => Some(value),
        };
        let Some(Rvalue::Cast(tag)) = cast else {
            return false;
        };
        matches!(self.assigned_to(source, tag), Some(Rvalue::VariantOf(_)))
    }

    fn assigned_to(&self, source: &Reader<'_>, operand: Operand) -> Option<Rvalue>
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires operand { OperandIn (body_in source.now) operand }
        ensures { IfSome result (RvalueIn (body_in source.now)) }
    {
        let (Operand::Copy(variable) | Operand::Move(variable)) = operand else {
            return None;
        };
        match self.definition(source, variable)? {
            Statement::Assign(_, value) => Some(value),
            _ => None,
        }
    }

    /// As `a-b` for `a < b`, `x-lt5` for `x < 5`, `not-c` for `!c`, and `matches` for `matches!(..)`.
    pub(crate) fn test_name(&self, source: &Reader<'_>, branch: Point, condition: Operand) -> String
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires branch { HasPoint (body_in source.now) branch }
        requires condition { OperandIn (body_in source.now) condition }
    {
        let (mut negations, mut tested) = (String::new(), condition);
        loop {
            if let Some(called) = macro_giving(source, tested)
                && source.macro_at(branch) != Some(called)
            {
                return joined(&negations, called);
            }

            let definition = match tested {
                Operand::Copy(variable) | Operand::Move(variable) => self.definition(
                    source, variable,
                ),
                Operand::Constant(..) => None,
            };
            match definition {
                Some(Statement::Assign(_, Rvalue::Unary(UnaryOp::Not, inner))) => {
                    push_word(&mut negations, "not");
                    tested = inner;
                }
                Some(Statement::Assign(_, Rvalue::Binary(op, left, right))) => {
                    return joined(&negations, &self.comparison_name(source, op, left, right));
                }
                _ => return joined(&negations, self.of_operand(source, tested)),
            }
        }
    }

    fn comparison_name(
        &self,
        source: &Reader<'_>,
        op: BinaryOp,
        left: Operand,
        right: Operand,
    ) -> String
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires left { OperandIn (body_in source.now) left }
        requires right { OperandIn (body_in source.now) right }
    {
        let subject = self.of_operand(source, left);
        let Operand::Constant(_, bits) = right else {
            return joined(subject, self.of_operand(source, right));
        };

        let mut name = joined(subject, operator_name(op));
        if is_natural(source, right, bits) {
            push_number(&mut name, bits);
        }
        name
    }

    /// The variable that a `?` gives its value to, or else the call that it follows.
    pub(crate) fn of_question<'a>(&self, source: &Reader<'a>, place: Place) -> &'a str
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires place { HasPlace (body_in source.now) place }
    {
        or(
            self.holder(source, source.function().places().root(place)),
            self.of_place(source, place),
        )
    }

    /// One that the source doesn't label goes by its first test.
    fn block_name(&self, source: &Reader<'_>, block: Point) -> String
        requires fits { AreFlows (body_in source.now) self.now.flows }
        requires block { HasPoint (body_in source.now) block }
    {
        if let Some(label) = source.label_at(block) {
            return String::from(label);
        }
        for index in block.index()..source.function().end_of(block).index() {
            let point = Point::from_index(index);
            if source.is_inside_operator(point) {
                continue;
            }
            let test = match *source.function().statement(point) {
                Statement::Branch(condition, ..) => self.branch_name(source, point, condition),
                Statement::Switch(place, ..) => self.switch_name(source, point, place),
                _ => continue,
            };
            return joined("after", &test);
        }
        String::from("block")
    }

    /// The first that a statement mentions and doesn't declare, or else the first that it declares.
    pub(crate) fn first_variable<'a>(&self, source: &Reader<'a>, outer: Point) -> &'a str
        requires { HasPoint (body_in source.now) outer }
    {
        let function = source.function();
        let mut declared = Vec::new();
        for index in outer.index()..function.end_of(outer).index() {
            let point = Point::from_index(index);
            if source.is_inside_operator(point) {
                continue;
            }
            let name = match *function.statement(point) {
                Statement::Scope(variables, _) => {
                    declared.extend_from_slice(function.variables(variables));
                    ""
                }
                Statement::Assign(variable, value) => {
                    or(
                        outer_name(source, &declared, Some(variable)),
                        outer_name(source, &declared, variable_in(source, value)),
                    )
                }
                Statement::Write(place, _) | Statement::Switch(place, ..) => {
                    outer_name(source, &declared, Some(function.places().root(place)))
                }
                Statement::Branch(condition, ..) => {
                    outer_name(
                        source,
                        &declared,
                        variable_in(source, Rvalue::Operand(condition)),
                    )
                }
                _ => "",
            };
            if !name.is_empty() {
                return name;
            }
        }
        first_named(source, &declared)
    }
}

fn macro_giving<'a>(source: &Reader<'a>, operand: Operand) -> Option<&'a str>
    requires { OperandIn (body_in source.now) operand }
{
    match operand {
        Operand::Copy(variable) | Operand::Move(variable) if source.name_of(variable).is_empty() =>
            source.macro_of(variable),
        _ => None,
    }
}

fn first_named<'a>(source: &Reader<'a>, variables: &[Variable]) -> &'a str
    requires { All (HasVariable (body_in source.now)) variables.now }
{
    for variable in variables {
        if !source.name_of(*variable).is_empty() {
            return source.name_of(*variable);
        }
    }
    ""
}

fn outer_name<'a>(
    source: &Reader<'a>,
    declared: &[Variable],
    mentioned: Option<Variable>,
) -> &'a str
    requires { IfSome mentioned (HasVariable (body_in source.now)) }
{
    match mentioned {
        Some(variable) if !declared.contains(&variable) => source.name_of(variable),
        _ => "",
    }
}

fn head_of(source: &Reader<'_>, operand: Operand) -> Head
    requires { OperandIn (body_in source.now) operand }
{
    source
        .function()
        .table()
        .head_at(source.function().operand_type(operand))
}

fn is_integer(source: &Reader<'_>, operand: Operand) -> bool
    requires { OperandIn (body_in source.now) operand }
{
    matches!(head_of(source, operand), Head::Scalar(Scalar::Int(_)))
}

/// Whether a constant's bits are surely its value.
fn is_natural(source: &Reader<'_>, constant: Operand, bits: u64) -> bool
    requires { OperandIn (body_in source.now) constant }
{
    match head_of(source, constant) {
        Head::Scalar(Scalar::Int(int)) => !int.is_signed() || bits < 128,
        Head::Scalar(Scalar::Char) => true,
        _ => bits == 0,
    }
}

fn operator_goal(source: &Reader<'_>, op: BinaryOp, left: Operand) -> String
    requires { OperandIn (body_in source.now) left }
{
    let mut goal = String::from(match head_of(source, left) {
        Head::Scalar(Scalar::Float(_)) => "not_nan_",
        Head::Scalar(Scalar::Int(_)) if matches!(op, BinaryOp::Div | BinaryOp::Rem) => "nonzero_",
        Head::Scalar(Scalar::Int(_)) => "overflow_",
        _ => "",
    });
    goal.push_str(operator_name(op));
    goal
}

fn operator_name(op: BinaryOp) -> &'static str {
    match op {
        BinaryOp::Add => "add",
        BinaryOp::Sub => "sub",
        BinaryOp::Mul => "mul",
        BinaryOp::Div => "div",
        BinaryOp::Rem => "rem",
        BinaryOp::BitAnd => "and",
        BinaryOp::BitOr => "or",
        BinaryOp::BitXor => "xor",
        BinaryOp::Shl => "shl",
        BinaryOp::Shr => "shr",
        BinaryOp::Eq => "eq",
        BinaryOp::Ne => "ne",
        BinaryOp::Lt => "lt",
        BinaryOp::Le => "le",
        BinaryOp::Gt => "gt",
        BinaryOp::Ge => "ge",
    }
}
