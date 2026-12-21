// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Saves by push and restores by pop.

use base::ItemId;
use ids::{At, FnId, Label, Run, Signature, Signatures};
use low_func::build;
use machine::Reg;
use o3_emit::{Tables, emit};
use o3_graph::{Callee, Graph, Target};
use object::Symbol;
use wide_low::Loc;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst, Term};
use x64::{R12, R13, RAX, RBX, RDI};
use x64_layout::saves;
use x64_machine::X64;

const SAVED: [Reg; 3] = [RBX, R12, R13];

/// Each function takes rdi and returns in rax.
fn tables() -> (Graph, &'static Signatures) {
    let targets = [
        Symbol::Function(ItemId::from_bits(1)),
        Symbol::Function(ItemId::from_bits(2)),
    ];
    let mut graph = Graph::new();
    let sigs: &mut Signatures = zeroed();
    graph.locations = vec![At::Gpr { n: 7 }, At::Gpr { n: 0 }];
    sigs.nats = 2;
    sigs.ats[0] = graph.locations[0];
    sigs.ats[1] = graph.locations[1];
    for k in 0..targets.len() {
        let (params, results) = (Run { first: 0, len: 1 }, Run { first: 1, len: 1 });
        graph.callees.push(Callee {
            target: Target::Symbol(targets[k]),
            parameters: params,
            results,
            leaves: false,
        });
        sigs.of[k] = Signature {
            params,
            results,
            in_line: false,
            step: ids::Atomic::None,
        };
    }
    (graph, sigs)
}

fn mov(f: &mut Func, dst: Reg, src: Reg) {
    let (dst, src) = (Loc::Gpr { reg: dst }, Loc::Gpr { reg: src });
    build::push(f, Inst::Move { dst, src });
}

fn slot(nth: usize) -> Reg {
    Reg {
        n: FIRST_VIRTUAL + nth as u32,
    }
}

/// It keeps its word in `saves` registers and in `others` slots across two calls. Each save and
/// restore stands beside the register's use.
fn write(f: &mut Func, saves: usize, others: usize) {
    let entry = Label { id: 0 };
    build::clear::<X64>(f, FnId { id: 0 }, 1);
    f.nregs = slot(saves + others).n;
    f.nxmms = FIRST_VIRTUAL;

    build::start(f, entry);
    for k in 0..saves {
        mov(f, slot(k), SAVED[k]);
        mov(f, SAVED[k], RDI);
    }
    for k in 0..others {
        mov(f, slot(saves + k), RDI);
    }
    for _ in 0..2 {
        let callee = FnId { id: 1 };
        build::push(f, Inst::Call { callee });
        mov(f, RDI, RAX);
    }
    for k in 0..saves {
        mov(f, RAX, SAVED[k]);
        mov(f, SAVED[k], slot(k));
    }
    build::end(f, entry, Term::Ret, 1);
}

fn show(bytes: &[u8]) -> String {
    let mut text = String::new();
    for byte in bytes {
        text.push_str(&format!(" {:02x}", byte));
    }
    text
}

fn main() {
    let (graph, sigs) = tables();
    let (f, scratch): (&mut Func, &mut Tables) = (zeroed(), zeroed());
    for (saves, others) in [(3, 0), (3, 1), (1, 2), (2, 20)] {
        write(f, saves, others);
        saves::raise(f, sigs).gather(f);
        let code = emit(&graph, f, sigs, &[], scratch).unwrap();
        let bytes = code.bytes();
        let (start, end) = (&bytes[..24], &bytes[bytes.len() - 14..]);
        println!("{} and {}:{} ..{}", saves, others, show(start), show(end));
    }
}

fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}
