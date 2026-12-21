// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where the frame is made and the stack is checked.

use base::ItemId;
use ids::{At, FnId, Label, Run, Signature, Signatures};
use low_func::build;
use machine::{Reg, Width};
use o3_emit::{Tables, emit};
use o3_graph::{Callee, Graph, Target};
use object::{Runtime, Symbol};
use wide_low::Loc;
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst, Term};
use x64::{Cond, Op, RAX, RDI, Rm};
use x64_machine::X64;

const FUNCTION: u32 = 1;

const ROUTINE: u32 = 2;

const PANIC: u32 = 3;

const SUB_RSP: [u8; 2] = [0x48, 0x83];

const SUB_RSP_FAR: [u8; 2] = [0x48, 0x81];

const CMP_RSP_R15: [u8; 3] = [0x49, 0x3b, 0xe7];

const CMP_RAX_R15: [u8; 3] = [0x49, 0x3b, 0xc7];

/// Each callee takes rdi and returns in rax, but for the trap.
fn tables() -> (Graph, &'static Signatures) {
    let targets = [
        Symbol::Function(ItemId::from_bits(1)),
        Symbol::Function(ItemId::from_bits(2)),
        Symbol::Runtime(Runtime::MapPages),
        Symbol::Runtime(Runtime::Panic),
    ];
    let mut graph = Graph::new();
    let sigs: &mut Signatures = zeroed();
    graph.locations = vec![At::Gpr { n: 7 }, At::Gpr { n: 0 }];
    sigs.nats = 2;
    sigs.ats[0] = graph.locations[0];
    sigs.ats[1] = graph.locations[1];
    for k in 0..targets.len() {
        let len = (k as u32 != PANIC) as u32;
        let (params, results) = (Run { first: 0, len }, Run { first: 1, len });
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

/// It returns its word at once if that is 0, and else keeps it in slots across a call. If `saves`,
/// the first of the slots is written at the entry.
fn write(f: &mut Func, callee: u32, slots: u32, saves: bool) {
    let slot = Reg { n: FIRST_VIRTUAL };
    let block = |id| Label { id };
    build::clear::<X64>(f, FnId { id: 0 }, 3);
    f.nregs = FIRST_VIRTUAL + slots;
    f.nxmms = FIRST_VIRTUAL;

    build::start(f, block(0));
    if saves {
        mov(f, slot, RDI);
    }
    let (w, a, b) = (Width::W64, Rm::Reg { reg: RDI }, RDI);
    build::push_op(f, Op::Test { w, a, b });
    let (cond, yes, no) = (Cond::Ne, block(1), block(2));
    build::end(f, block(0), Term::Jcc { cond, yes, no }, 1);

    build::start(f, block(1));
    for k in 0..slots {
        mov(f, Reg { n: slot.n + k }, RDI);
    }
    let callee = FnId { id: callee };
    build::push(f, Inst::Call { callee });
    if callee.id == PANIC {
        build::end(f, block(1), Term::Trap, 0);
    } else {
        mov(f, RAX, slot);
        build::end(f, block(1), Term::Ret, 0);
    }

    build::start(f, block(2));
    mov(f, RAX, RDI);
    build::end(f, block(2), Term::Ret, 1);
}

fn checks(code: &[u8]) -> usize {
    let is_check = |bytes: &[u8]| bytes == CMP_RSP_R15 || bytes == CMP_RAX_R15;
    code.windows(3).filter(|bytes| is_check(bytes)).count()
}

fn opens(code: &[u8]) -> bool {
    (code[..2] == SUB_RSP || code[..2] == SUB_RSP_FAR) && code[2] == 0xec
}

fn main() {
    let (graph, sigs) = tables();
    let (f, scratch): (&mut Func, &mut Tables) = (zeroed(), zeroed());
    let cases = [
        ("a rare call of a function", FUNCTION, 1, false),
        ("the same, with a save at the entry", FUNCTION, 1, true),
        ("the same, below the red zone", FUNCTION, 40, true),
        ("a rare call of a routine", ROUTINE, 1, false),
        ("a trap", PANIC, 1, true),
        ("a trap below the red zone", PANIC, 40, false),
    ];
    for (name, callee, slots, saves) in cases {
        write(f, callee, slots, saves);
        let code = emit(&graph, f, sigs, &[], scratch).unwrap();
        let (opens, checks) = (opens(code.bytes()), checks(code.bytes()));
        println!("{}: framed at the entry {}, checks {}", name, opens, checks);
    }

    write(f, PANIC, 500, false);
    let code = emit(&graph, f, sigs, &[], scratch).unwrap();
    println!("a trap from a large frame: checks {}", checks(code.bytes()));
}

fn zeroed<T: Drop + 'static>() -> &'static mut T {
    (unsafe { fresh_pages::zeroed(size_of::<T>()) }).expect("room for a table")
}
