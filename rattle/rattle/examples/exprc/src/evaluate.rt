// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code that leaves an expression's value in `rax`.

use crate::assembler::Instr::{Alu, Imul, MovImm, Neg, Not, Pop, Push};
use crate::assembler::Reg::{Rax, Rcx};
use crate::assembler::{AluOp, Instr, encode};
use crate::expr::{BinOp, Expr, UnOp};

ghost { from Rattle.exprc.specs.Assembler use Encodes };
ghost { from Rattle.exprc.specs.Evaluate use DoesAll, nodes, turns };
ghost { from Rattle.exprc.specs.Machine use Computes, SetsRax, rax, rcx };
ghost { use Rattle.exprc.specs.Twins as twin };

pub fn evaluate(expr: Expr) -> Vec<u8>
    ensures { Computes result (twin.eval expr) }
{
    let mut code = Vec::new();
    let mut tasks = vec![Task::Visit(expr)];
    while let Some(task) = tasks.pop() {
        match task {
            Task::Visit(part) => visit(&mut tasks, part),
            Task::Emit(instr) => encode(&mut code, instr),
        }
    }
    tasks.destroy_empty();
    code
}

enum Task {
    Visit(Expr),
    Emit(Instr),
}

/// The last task runs first. A right operand waits on the stack while the left one is computed.
fn visit(tasks: &mut Vec<Task>, expr: Expr)
    ensures suffices {
        (code : List ℕ)
        → DoesAll code tasks.new
        → DoesAll code (tasks.old ++ [ types.Visit expr ])
    }
    ensures shrinks { turns tasks.new < turns tasks.old + 4 * nodes expr }
{
    match expr {
        Expr::Const(n) => tasks.push(Task::Emit(MovImm(Rax, n.cast_unsigned()))),
        Expr::Un(op, operand) => {
            tasks.push(Task::Emit(unary(op)));
            tasks.push(Task::Visit(*operand));
        }
        Expr::Bin(op, left, right) => {
            tasks.push(Task::Emit(binary(op)));
            tasks.push(Task::Emit(Pop(Rcx)));
            tasks.push(Task::Visit(*left));
            tasks.push(Task::Emit(Push(Rax)));
            tasks.push(Task::Visit(*right));
        }
    }
}

fn unary(op: UnOp) -> Instr
    ensures {
        (code : List ℕ)
        → Encodes code result
        → SetsRax code 0 λ before. twin.UnOp-eval op (rax before)
    }
{
    match op {
        UnOp::Neg => Neg(Rax),
        UnOp::Not => Not(Rax),
    }
}

fn binary(op: BinOp) -> Instr
    ensures {
        (code : List ℕ)
        → Encodes code result
        → SetsRax code 0 λ before. twin.BinOp-eval op (rax before) (rcx before)
    }
{
    match op {
        BinOp::Add => Alu(AluOp::Add, Rax, Rcx),
        BinOp::Sub => Alu(AluOp::Sub, Rax, Rcx),
        BinOp::Mul => Imul(Rax, Rcx),
        BinOp::And => Alu(AluOp::And, Rax, Rcx),
        BinOp::Or => Alu(AluOp::Or, Rax, Rcx),
        BinOp::Xor => Alu(AluOp::Xor, Rax, Rcx),
    }
}
