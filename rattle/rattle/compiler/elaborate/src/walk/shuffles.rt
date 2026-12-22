// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Expands a call of `Simd::swizzle` or `Simd::shuffle` to MIR's operation, if all that it needs is known.

ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    HasCallee, HasExpr, HasOperands, HasTy, HasValues, IsReady, Keeps
};
ghost { from RattleLemmas.Options use IfSome };

use crate::op::{Callee, List, Value};
use crate::walk::Walk;
use typeck::{Expr, ExprKind};
use types::{Head, IntTy, LangItem, Scalar, Ty};

/// The intrinsic takes a byte for each index.
#[derive(Clone, Copy)]
pub(crate) struct Indices {
    count: u64,
    words: [u64; 8],
}

impl Walk<'_> {
    pub(crate) fn shuffle_callee(&mut self, call: Expr, first: Expr) -> Option<Callee>
        requires known { IsReady self.old × HasExpr self.old call × HasExpr self.old first }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (HasCallee self.new) }
    {
        let types = [self.tree.ty(first), self.tree.ty(call)];
        self.core_function(self.tree.span(call), &["patterns"], "simd_shuffle", &types)
    }

    /// A swizzle's one vector is both operands.
    pub(crate) fn use_shuffled(&mut self, vectors: &[Value], indices: Indices) -> List
        requires values { HasValues self.old vectors.now }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasOperands self.new result }
    {
        let (first, second) = match vectors {
            &[first, second] => (first, second),
            &[only @ (Value::Copy(place) | Value::Move(place))] => {
                self.used(only);
                (Value::Copy(place), Value::Copy(place))
            }
            _ => return self.use_all(vectors),
        };
        let word = self.cx.types.leaf(Head::Scalar(Scalar::Int(IntTy::U64)));
        let [a, b, c, d, e, f, g, h] = indices.words;
        self.use_all(&[
            first,
            second,
            Value::Constant(word, indices.count),
            Value::Constant(word, a),
            Value::Constant(word, b),
            Value::Constant(word, c),
            Value::Constant(word, d),
            Value::Constant(word, e),
            Value::Constant(word, f),
            Value::Constant(word, g),
            Value::Constant(word, h),
        ])
    }

    /// If this is such a call, on known types, and each index is a literal that is in range.
    pub(crate) fn known_indices(&self, call: Expr) -> Option<Indices>
        requires known { IsReady self.now × HasExpr self.now call }
    {
        let ExprKind::Call(typeck::Callee::Item(id, _), run) = self.tree.kind(call) else {
            return None;
        };
        let (first, vectors, list) = match self.tree.exprs(run) {
            &[first, list] => (first, 1, list),
            &[first, _, list] => (first, 2, list),
            _ => return None,
        };
        let ExprKind::Construct(_, fields) = self.tree.kind(list) else {
            return None;
        };
        let lanes = self.known_lanes(self.tree.ty(first))?;
        let count = self.known_lanes(self.tree.ty(call))?;
        let item = self.cx.types.find(id)?;
        let name = if vectors == 1 { "swizzle" } else { "shuffle" };
        if item.name() != name || Some(item.krate()) != self.cx.crate_of(LangItem::Simd) {
            return None;
        }

        let (fields, mut words) = (self.tree.fields(fields), [0; 8]);
        for at in 0..fields.len() {
            let (position, field) = fields[at];
            let ExprKind::Constant(index) = self.tree.kind(field) else {
                return None;
            };
            if index >= vectors * lanes || position as u64 >= count {
                return None;
            }
            words[position as usize / 8] |= index << (position % 8 * 8);
        }
        Some(Indices { count, words })
    }

    fn known_lanes(&self, ty: Ty) -> Option<u64>
        requires known { IsReady self.now × HasTy self.now ty }
        ensures { IfSome result λ it. it ≤ 64 }
    {
        let types = &self.cx.types;
        let Head::Named(id) = types.head(ty) else {
            return None;
        };
        if Some(id) != types.lang(LangItem::Simd) {
            return None;
        }
        match (
            types.head(types.child(ty, 0)),
            types.head(types.child(ty, 1)),
        ) {
            (Head::Scalar(_), Head::Number(count)) if count <= 64 => Some(count),
            _ => None,
        }
    }
}
