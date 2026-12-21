// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The language.

ghost { from Rattle.exprc.specs.Machine use slot as word };
ghost { use Rattle.exprc.specs.Twins as twin };

#[derive(Clone, Copy)]
pub enum UnOp {
    Neg,
    Not,
}

#[derive(Clone, Copy)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    And,
    Or,
    Xor,
}

/// It has no `Drop`, since a derived one would recurse. Use it up, or give it to `free`.
pub enum Expr {
    Const(i64),
    Un(UnOp, Box<Expr>),
    Bin(BinOp, Box<Expr>, Box<Expr>),
}

// ---- What an expression means. Values are 64-bit words, so arithmetic wraps.

impl UnOp {
    fn eval(self, x: u64) -> u64
        ensures { word result ≡ twin.UnOp-eval self (word x) }
    {
        match self {
            UnOp::Neg => x.wrapping_neg(),
            UnOp::Not => !x,
        }
    }
}

impl BinOp {
    fn eval(self, x: u64, y: u64) -> u64
        ensures { word result ≡ twin.BinOp-eval self (word x) (word y) }
    {
        match self {
            BinOp::Add => x.wrapping_add(y),
            BinOp::Sub => x.wrapping_sub(y),
            BinOp::Mul => x.wrapping_mul(y),
            BinOp::And => x & y,
            BinOp::Or => x | y,
            BinOp::Xor => x ^ y,
        }
    }
}

impl Expr {
    /// It recurses, so the compiler never calls it.
    pub fn eval(&self) -> u64
        ensures { word result ≡ twin.eval self.now }
    {
        match self {
            Expr::Const(n) => n.cast_unsigned(),
            Expr::Un(op, operand) => op.eval(operand.eval()),
            Expr::Bin(op, left, right) => op.eval(left.eval(), right.eval()),
        }
    }
}

// ---- Freeing

pub fn free(mut exprs: Vec<Expr>) {
    while let Some(expr) = exprs.pop() {
        match expr {
            Expr::Const(_) => {}
            Expr::Un(_, operand) => exprs.push(*operand),
            Expr::Bin(_, left, right) => {
                exprs.push(*left);
                exprs.push(*right);
            }
        }
    }
    exprs.destroy_empty();
}
