// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What other functions left in the tables changes no code. Each random function follows its twins,
//! which differ in one operation, so that the rows they leave read well.

use ids::{At, Class, Label};
use machine::{Size, Width};
use mid::BinOp::{Add, And, Mul, Sub};
use mid::Cond::{Eq, Slt, Uge, Ugt, Ult};
use mid::{Addr, Base, BinOp, Block, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, Graph, Target, between};
use o3_pipeline::{Options, Tables, optimize};

#[derive(Drop)]
struct Random {
    state: u64,
    /// Which operation differs.
    twist: u32,
    registers: u32,
}

impl Random {
    fn below(&mut self, end: u32) -> u32 {
        self.state = (self.state.rotate_left(29) ^ 77).wrapping_mul(40_503);
        (self.state >> 16 & 0xFFFF_FFFF) as u32 % end
    }

    fn pick<T: Copy>(&mut self, from: &[T]) -> T {
        from[self.below(from.len() as u32) as usize]
    }

    fn op(&mut self) -> BinOp {
        self.twist = self.twist.wrapping_sub(1);
        let op = self.pick(&[Add, Sub, And, Mul, Mul]);
        if self.twist == 0 { Add } else { op }
    }

    fn word(&mut self) -> u32 {
        1 + self.below(self.registers - 1)
    }

    fn operand(&mut self) -> Operand {
        if self.below(2) > 0 {
            return word(self.word());
        }
        let bits = self.pick(&[1, 3, u64::MAX - 1, u64::MAX - 2]);
        Operand::Imm { bits }
    }

    fn line(&mut self) -> Inst {
        let (w, dst, src) = (Width::W64, Reg { id: self.word() }, word(self.word()));
        let base = Base::Reg { reg: Reg { id: 0 } };
        let (index, disp) = (Index::None, self.pick(&[0, 8, 16]));
        let addr = Addr { base, index, disp };
        match self.below(12) {
            0 => Inst::Load { w, dst, addr },
            1 => Inst::Store { w, addr, src },
            _ => line(self.op(), dst.id, src, self.operand()),
        }
    }

    /// Most tests leave for the last block, as checks do. The others skip a block or go back.
    fn end(&mut self, block: u32, last: u32) -> Term {
        let (skip, back) = ((block + 2).min(last), 1 + self.below(block + 1));
        let id = self.pick(&[skip, skip, back, last, last, last]);
        let test = Test::Int {
            cond: self.pick(&[Ult, Uge, Uge, Uge, Ugt, Ugt, Eq, Slt]),
            w: Width::W64,
            lhs: word(self.word()),
            rhs: self.operand(),
        };
        let (yes, no) = (Label { id }, Label { id: block + 1 });
        Term::Branch { test, yes, no }
    }
}

fn word(id: u32) -> Operand {
    Operand::Reg { reg: Reg { id } }
}

fn line(op: BinOp, dst: u32, lhs: Operand, rhs: Operand) -> Inst {
    let (s, dst) = (Size::S64, Reg { id: dst });
    Inst::Bin {
        op,
        s,
        dst,
        lhs,
        rhs,
    }
}

/// It has four parameters, and the first holds an address.
fn function(state: u64, twist: u32) -> Graph {
    let registers = [4, 4, 18][state as usize % 3];
    let random = &mut Random {
        state,
        twist,
        registers,
    };
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; registers as usize];
    graph.results = (0..4).map(|id| Reg { id }).collect();
    graph.parameters = between(0, 4);
    graph.locations = [7, 6, 2, 1, 0].map(|n| At::Gpr { n }).to_vec();
    graph.operands = vec![word(1)];
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 4),
        results: between(4, 5),
    });
    let made = (4..registers).map(|id| line(Mul, id, word(id - 1), word(id - 2)));
    graph.instructions = made.collect();
    let (last, mut first) = (3 + random.below(8), 0);
    for block in 0..last {
        for _ in 0..random.below(2) {
            graph.instructions.push(random.line());
        }
        let insts = between(first, graph.instructions.len());
        let term = random.end(block, last);
        graph.blocks.push(Block { insts, term });
        first = graph.instructions.len();
    }
    let sums = (2..registers).map(|id| line(Add, 1, word(1), word(id)));
    graph.instructions.extend(sums);
    let (insts, values) = (between(first, graph.instructions.len()), between(0, 1));
    let term = Term::Return { values };
    graph.blocks.push(Block { insts, term });
    graph
}

fn compile(graph: &Graph, tables: &mut Tables) -> Vec<u8> {
    let code = optimize(graph, Options::usual(), tables);
    code.map_or(Vec::new(), |it| it.bytes().to_vec())
}

fn main() {
    let mut alone = o3_worker::zeroed::tables().expect("room for the tables");
    let mut after_twins = o3_worker::zeroed::tables().expect("room for the tables");
    let (mut differ, mut refused) = (0, 0);
    for seed in 0..6000 {
        let code = compile(&function(seed, 0), &mut alone);
        refused += code.is_empty() as u32;
        for twin in 1..=3 {
            compile(&function(seed, twin), &mut after_twins);
            differ += (compile(&function(seed, 0), &mut after_twins) != code) as u32;
        }
    }
    println!("{} differ, {} are refused", differ, refused);
}
