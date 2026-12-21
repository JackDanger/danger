// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Constants that are defined in terms of themselves.

use crate::{BodyScope, Definitions, Value};
use base::{ItemId, SmallVec};
use std::collections::HashMap;
use syntax::{Block, Expr, ExprKind, List, Path, StatementKind};
use types::Owner;
use types::proved::Inference;
use walk::Preorder;

/// The constants that a constant's value names, outside its closures.
pub(crate) fn named_constants<'a>(
    definitions: &'a Definitions,
    id: ItemId,
    value: Expr<'a>,
) -> Vec<ItemId> {
    let (mut walk, mut found) = (Preorder::new(value), Vec::new());
    while let Some(expr) = walk.next() {
        match expr.kind() {
            ExprKind::Path(path) => found.extend(constant_at(definitions, id, path)),
            _ => walk.enter(inside(expr).as_slice()),
        }
    }
    found
}

/// Returns one constant of each cycle.
pub(crate) fn find_cycles(
    constants: &[ItemId],
    named: &HashMap<ItemId, Vec<ItemId>>,
) -> Vec<ItemId> {
    let mut is_open: HashMap<ItemId, bool> = HashMap::new();
    let mut stack: Vec<(ItemId, usize)> = Vec::new();
    let mut cyclic = Vec::new();

    for &root in constants {
        if !is_open.contains_key(&root) {
            is_open.insert(root, true);
            stack.push((root, 0));
        }

        while let Some((id, position)) = stack.pop() {
            let Some(next) = nth_named(named, id, position) else {
                is_open.insert(id, false);
                continue;
            };

            stack.push((id, position.saturating_add(1)));
            match is_open.get(&next).copied() {
                Some(true) => cyclic.push(next),
                Some(false) => {}
                None => {
                    is_open.insert(next, true);
                    stack.push((next, 0));
                }
            }
        }
    }
    cyclic
}

fn nth_named(named: &HashMap<ItemId, Vec<ItemId>>, id: ItemId, position: usize) -> Option<ItemId> {
    named.get(&id)?.get(position).copied()
}

/// No variable can have a constant's name, so this ignores them.
fn constant_at<'a>(definitions: &'a Definitions, id: ItemId, path: Path<'a>) -> Option<ItemId> {
    // Type checking meets any flaw here again, and reports it.
    let mut types = Inference::new();
    let mut scope = BodyScope::new(definitions, id, &mut types)?;
    let Ok(Value::Item(named, _arguments)) = scope.resolve_value(&mut types, &mut Vec::new(), path)
    else {
        return None;
    };
    // Only type checking knows which impl gives a trait's constant.
    if let Some((Owner::Module | Owner::Impl(_), _)) = scope.items().known(named).constant() {
        Some(named)
    } else {
        None
    }
}

/// The expressions directly inside one, in order, less those of closures and items.
type Inner<'a> = SmallVec<Expr<'a>>;

fn inside<'a>(expr: Expr<'a>) -> Inner<'a> {
    let mut inner = SmallVec::new();
    match expr.kind() {
        ExprKind::Deref(operand) => inner.push(operand),
        ExprKind::Unary { operand, .. } => inner.push(operand),
        ExprKind::Cast { operand, .. } => inner.push(operand),
        ExprKind::Field { operand, .. } => inner.push(operand),
        ExprKind::Borrow { place, .. } => inner.push(place),
        ExprKind::Repeat { value, .. } => inner.push(value),
        ExprKind::Let { value, .. } => inner.push(value),
        ExprKind::Assign { value, .. } => inner.push(value),
        ExprKind::Break { value, .. } => push_optional(value, &mut inner),

        ExprKind::Binary { left, right, .. } => inner.extend_from_slice(&[left, right]),
        ExprKind::Index { operand, index } => inner.extend_from_slice(&[operand, index]),

        ExprKind::Tuple(fields) => push_all(fields, &mut inner),
        ExprKind::Array(elements) => push_all(elements, &mut inner),
        ExprKind::Call { arguments, .. } => push_all(arguments, &mut inner),
        ExprKind::MethodCall {
            receiver,
            arguments,
            ..
        } => {
            inner.push(receiver);
            push_all(arguments, &mut inner);
        }
        ExprKind::Struct { fields, .. } => {
            for index in 0..fields.len() {
                inner.push(fields.element(index).value());
            }
        }
        _ => push_inside_control(expr, &mut inner),
    }
    inner
}

fn push_inside_control<'a>(expr: Expr<'a>, inner: &mut Inner<'a>) {
    match expr.kind() {
        ExprKind::Block { block, .. } => push_block(block, inner),
        ExprKind::Unsafe(block) | ExprKind::Const(block) => push_block(block, inner),
        ExprKind::Loop { body, .. } => push_block(body, inner),
        ExprKind::While {
            condition,
            body,
            ..
        } => {
            inner.push(condition);
            push_block(body, inner);
        }
        ExprKind::If {
            condition,
            body,
            otherwise,
        } => {
            inner.push(condition);
            push_block(body, inner);
            push_optional(otherwise, inner);
        }
        ExprKind::Match { scrutinee, arms } => {
            inner.push(scrutinee);
            for index in 0..arms.len() {
                push_optional(arms.element(index).guard(), inner);
                inner.push(arms.element(index).body());
            }
        }
        _ => {}
    }
}

/// A block's items may hide a constant, so evaluation finds any cycle through such a block.
fn push_block<'a>(block: Block<'a>, inner: &mut Inner<'a>) {
    if block.has_items() {
        return;
    }

    let statements = block.statements();
    for index in 0..statements.len() {
        match statements.element(index).kind() {
            StatementKind::Let { value, .. } => push_optional(value, inner),
            StatementKind::Item(_) => {}
            StatementKind::Expr { value, .. } => inner.push(value),
        }
    }
}

fn push_all<'a>(exprs: List<'a, Expr<'a>>, inner: &mut Inner<'a>) {
    for index in 0..exprs.len() {
        inner.push(exprs.element(index));
    }
}

fn push_optional<'a>(expr: Option<Expr<'a>>, inner: &mut Inner<'a>) {
    if let Some(present) = expr {
        inner.push(present);
    }
}
