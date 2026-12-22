// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes a function back as MIR.

ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.specializer.specs.Internal.Core use KeepsCode, core_of };
ghost { from Rattle.specializer.specs.Internal.Graph use Changes };
ghost { from Rattle.specializer.specs.Internal.Homes use AreHoused, AreListedHoused, HasFewLocals };
ghost {
  from Rattle.specializer.specs.Internal.Packing use
    CanPack, CanWriteAt, CanWriteHeader, CanWriteIn, CanWriteRow, IsBodyTo, IsDepthOf, IsPast,
    PacksFunction, Stays, WritesBody, WritesCall, WritesLocals, WritesRow, is_listed, is_plain
};
ghost { from Rattle.specializer.specs.Internal.Ready use HasMeaning, IsReady };
ghost { from Rattle.specializer.specs.Internal.Tables use op_of };
ghost { use Rattle.specializer.specs.Internal.View };
ghost {
  from Rattle.specializer.specs.Internal.View use
    OwesCalls, OwesNoOther, code_of, reading_of, store_of
};
ghost { from Rattle.specializer_rules.specs.Source use closes, opens };
ghost { from RattleDenotation.Program use Program };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { use RattleSpecializer.Code as Theory };
ghost { from RattleSpecializer.Meaning use IsCodeOf, Rewrites };
ghost { from RattleTables.Table use IsIn };
ghost { from std.List use reverse };

pub(crate) mod describe;
pub(crate) mod homes;
mod loops;
mod nesting;
mod operands;
mod places;
mod spares;
pub(crate) mod writer;

use crate::code::{CLOSES, CONSTANT, Code, Instruction, NO_CODE, OPENS, Op, Store};
use crate::graph::Graph;
use crate::mapping::{Replay, mentions_terms, replay_leaf};
use crate::table::{Span, Table};
use crate::terms::{Terms, output};
use crate::{Specializer, instances};
use homes::{Homes, instruction_at};
use mir::{
    BodyBuf, Entry, Function, FunctionRef, Intrinsic, List, Local, Operand, PackedFunction, Rvalue,
    Statement, Ty,
};
use nesting::{after_body, open_compound};
use operands::{add_operands, local_for, operand_of, stack_operands, stack_terms, write_arguments};
use places::write_access;
use stack::Stack;
use writer::Writer;

#[derive(Drop)]
pub struct Packer {
    homes: Homes,
    packing: Code,
    locals: Table<Ty>,
    /// The positions of the blocks and loops that are open.
    scopes: Table<u32>,
    calls_shared: bool,
    replay: Replay,
    pub writer: Writer,
}

impl Packer {
    #[never_panics]
    pub fn new() -> Self {
        Packer {
            homes: Homes::new(),
            packing: NO_CODE,
            locals: Table::new(),
            scopes: Table::new(),
            calls_shared: false,
            replay: Replay {
                operands: Table::new(),
                terms: Table::new(),
                target: 0,
            },
            writer: Writer::new(),
        }
    }
}

impl<'a> Specializer<'a> {
    #[never_panics]
    pub(crate) fn pack<level l>(&mut self, code: &Code) -> PackedFunction
    where
        l >= 1,
        logic l
        requires {
            (program : Program) × IsReady self.old program
            × HasMeaning (core_of self.old) program.declarations code.now
        }
        ensures ready { (program : Program) → IsReady self.old program → IsReady self.new program }
        ensures keeps {
            (program : Program)
            → IsReady self.old program
            → View.Keeps self.old self.new × OwesNoOther self.old self.new
        }
        ensures rewrites {
            (program : Program) (f : Mir.Function)
            → IsReady self.old program
            → IsCodeOf
                (store_of self.old)
                (reading_of self.old)
                (code_of code.now)
                program.declarations f
            → Rewrites program f (function_of result) × OwesCalls self.new (code_of code.now)
        }
        ensures same_store { self.new.b.store ≡ self.old.b.store }
    {
        pack_function(
            &self.b.store,
            &mut self.b.terms,
            &mut self.graph,
            &mut self.packer,
            code,
        )
    }

    #[never_panics]
    pub(crate) fn header<level l>(&mut self, code: &Code) -> PackedFunction
    where
        l >= 1,
        logic l
        requires {
            (program : Program) × IsReady self.old program
            × HasMeaning (core_of self.old) program.declarations code.now
        }
        ensures ready { (program : Program) → IsReady self.old program → IsReady self.new program }
        ensures keeps {
            (program : Program)
            → IsReady self.old program
            → View.Keeps self.old self.new × OwesNoOther self.old self.new
        }
        ensures same_store { self.new.b.store ≡ self.old.b.store }
    {
        let mut header = *code;
        header.instructions.len = code.parameter_count;
        header.variables.len = 0;
        pack_function(
            &self.b.store,
            &mut self.b.terms,
            &mut self.graph,
            &mut self.packer,
            &header,
        )
    }

    /// Whether the latest function may refer to a generic one.
    #[never_panics]
    pub(crate) fn calls_shared(&self) -> bool {
        self.packer.calls_shared
    }
}

#[never_panics]
fn pack_function<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    g: &mut Graph<'_>,
    p: &mut Packer,
    code: &Code,
) -> PackedFunction
where
    l >= 1,
    logic l
    requires { CanPack store.now terms.old g.old code.now }
    ensures keeps { Changes terms.old terms.new g.old g.new KeepsCode }
    ensures packs {
        PacksFunction store.now terms.old terms.new g.old g.new code.now (function_of result)
    }
{
    homes::show_sizes(store);
    output::clear_output(terms);
    write_locals(store, terms, &mut p.locals, code);
    homes::find_homes(store, &mut p.homes, code);
    homes::house_parameters(&mut p.homes, code.parameter_count);
    p.packing = *code;
    p.calls_shared = false;
    p.scopes.clear();
    let returned = output::write_type(terms, code.result);

    let mut position = code.parameter_count;
    let body = write_body(store, terms, g, p, &mut position);
    let holds = position == code.instructions.len;
    prove! { holds ≡ true };
    let function = PackedFunction::new(&Function {
        generics: output::generics(terms),
        parameters: List::new(
            p.locals.slice(Span {
                start: 0,
                len: code.parameter_count,
            }),
        ),
        result: returned,
        variables: List::new(p.locals.slice(p.locals.since(code.parameter_count))),
        entry: Entry::Start,
        body: body.as_body(),
    });
    p.writer.recycle(body);
    function
}

#[never_panics]
fn write_locals<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    locals: &mut Table<Ty>,
    code: &Code,
)
where
    l >= 1,
    logic l
    requires { CanWriteHeader store.now code.now terms.old }
    ensures few { HasFewLocals code.now }
    ensures writes { WritesLocals store.now code.now terms.old terms.new locals.old locals.new }
{
    locals.clear();
    'parameters: for index in 0..code.parameter_count {
        let ty = output::write_type(terms, instruction_at(store, code, index).ty);
        locals.push(ty);
    }
    'variables: for number in 0..code.variables.len {
        let ty = output::write_type(terms, store.lists.item(code.variables.at(number)));
        locals.push(ty);
    }
}

/// Moves the position past the body's end. Only a nested body has a row that closes it.
#[never_panics]
fn write_body<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    g: &mut Graph<'_>,
    p: &mut Packer,
    position: &mut u32,
) -> BodyBuf
where
    l >= 1,
    logic l
    requires set {
        CanWriteIn store.now terms.old p.old g.old λ it. it.parameter_count ≤ position.old
    }
    requires nests { (end : ℕ) × IsBodyTo store.now p.old position.old end }
    requires housed { AreHoused store.now p.old.packing p.old.homes.values position.old }
    ensures housed { AreHoused store.now p.new.packing p.new.homes.values position.new }
    ensures ends {
        (end : ℕ)
        → IsBodyTo store.now p.old position.old end
        → IsPast store.now p.old end position.new
    }
    ensures stays { Stays p.old p.new }
    ensures outer { p.new.writer.body ≡ p.old.writer.body }
    ensures writes {
        WritesBody store.now terms.old terms.new g.old g.new p.old p.new position.old position.new
          result
    }
{
    let outer = p.writer.open();
    // The statements that are open, each with the body around it.
    let mut opened = Stack::new();
    'rows: while *position < p.packing.instructions.len {
        let own = *position;
        let it = instruction_at(store, &p.packing, own);
        *position = own + 1;
        if it.has(CLOSES) {
            let Some((around, statement)) = opened.pop() else {
                break;
            };
            let body = p.writer.close(around);
            if let Some(more) = after_body(store, p, statement, body) {
                opened.push((p.writer.open(), more));
            }
        } else if it.has(OPENS) {
            let statement = open_compound(store, terms, p, it, own, position);
            opened.push((p.writer.open(), statement));
        } else {
            write_leaf(store, terms, g, p, it, own);
        }
    }
    p.writer.close(outer)
}

#[inline]
#[never_panics]
fn write_leaf<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    g: &mut Graph<'_>,
    p: &mut Packer,
    it: Instruction,
    own: u32,
)
where
    l >= 1,
    logic l
    requires set { CanWriteAt store.now terms.old p.old g.old it own }
    requires kind { (opens (op_of it.op) ≡ false) × (closes (op_of it.op) ≡ false) }
    requires target { op_of it.op ≡ Theory.exit → IsIn it.c (reverse p.old.scopes) }
    requires housed { AreHoused store.now p.old.packing p.old.homes.values own }
    ensures housed { AreHoused store.now p.new.packing p.new.homes.values (own + 1) }
    ensures stays { Stays p.old p.new }
    ensures writes {
        WritesRow store.now terms.old terms.new g.old g.new p.old p.new it own
          λ _ op. (opens op ≡ false) × (closes op ≡ false)
    }
{
    match it.op {
        Op::Nothing => {}
        Op::Get => {
            let (variable, target) = (
                p.packing.parameter_count + it.c,
                local_for(terms, &mut p.homes, &mut p.locals, own, it.ty),
            );
            if target != variable {
                p.writer
                    .assign(target, Rvalue::Operand(Operand::Copy(variable)));
            }
        }
        Op::Set => {
            let (variable, source) = (
                p.packing.parameter_count + it.c,
                operand_of(store, &p.homes, it.a),
            );
            if !is_copy_of(source, variable) {
                p.writer.assign(variable, Rvalue::Operand(source));
            }
        }
        Op::Field | Op::Element | Op::Further | Op::Load | Op::VariantAt | Op::Store => {
            if !p.homes.usage(own).is_folded {
                write_access(store, terms, p, it, own);
            }
        }
        Op::Construct | Op::Call | Op::Addr | Op::WithAddr => {
            write_listed(store, terms, g, p, it, own)
        }
        Op::Other => write_other(store, terms, p, it, own),
        Op::Exit => {
            let depth = depth_of(&p.scopes, it.c);
            p.writer.push(&Statement::Exit(depth));
        }
        Op::Return => {
            let value = operand_of(store, &p.homes, it.a);
            p.writer.push(&Statement::Return(value));
        }
        Op::Abort(kind) => p.writer.push(&Statement::Abort(kind)),
        Op::Unreachable => p.writer.push(&Statement::Unreachable),
        _ => write_plain(store, terms, p, it, own),
    }
}

#[inline(always)]
#[never_panics]
fn is_copy_of(operand: Operand, variable: Local) -> bool
    ensures { IsTrue result ↔ (operand_of operand ≡ Mir.copy variable) }
{
    match operand {
        Operand::Copy(local) => local == variable,
        _ => false,
    }
}

#[never_panics]
fn depth_of(scopes: &Table<u32>, target: u32) -> u32
    requires { IsIn target (reverse scopes.now) }
    ensures { IsDepthOf scopes.now target result }
{
    let count = scopes.len();
    for depth in 0..count {
        if scopes.item(scopes.from_end(depth)) == target {
            return depth;
        }
    }
    unreachable!()
}

#[inline]
#[never_panics]
fn write_plain<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    p: &mut Packer,
    it: Instruction,
    own: u32,
)
where
    l >= 1,
    logic l
    requires set { CanWriteRow store.now terms.old p.old it own }
    requires kind { is_plain (op_of it.op) ≡ true }
    requires housed { AreHoused store.now p.old.packing p.old.homes.values own }
    ensures housed { AreHoused store.now p.new.packing p.new.homes.values (own + 1) }
    ensures stays { Stays p.old p.new }
    ensures writes {
        (graph : _)
        → WritesRow store.now terms.old terms.new graph graph p.old p.new it own λ _ _. Unit
    }
{
    let target = local_for(terms, &mut p.homes, &mut p.locals, own, it.ty);
    let rvalue = match it.op {
        Op::Binary(op) => Rvalue::Binary(
            op,
            output::write_type(terms, it.c),
            operand_of(store, &p.homes, it.a),
            operand_of(store, &p.homes, it.b),
        ),
        Op::Unary(op) => Rvalue::Unary(
            op,
            output::write_type(terms, it.c),
            operand_of(store, &p.homes, it.a),
        ),
        Op::Cast => Rvalue::Cast(
            output::write_type(terms, it.c),
            output::write_type(terms, it.ty),
            operand_of(store, &p.homes, it.a),
        ),
        Op::TruncatingCast => Rvalue::TruncatingCast(
            output::write_type(terms, it.c),
            output::write_type(terms, it.ty),
            operand_of(store, &p.homes, it.a),
        ),
        Op::Extract => Rvalue::Extract(
            operand_of(store, &p.homes, it.a),
            it.b >> 16,
            it.b & 0xffff,
        ),
        Op::VariantOf => Rvalue::VariantOf(operand_of(store, &p.homes, it.a)),
        Op::SizeOf => Rvalue::SizeOf(output::write_type(terms, it.c)),
        Op::AlignOf => Rvalue::AlignOf(output::write_type(terms, it.c)),
        Op::ConstValue => Rvalue::ConstValue(output::write(terms, it.c)),
        _ => {
            let low = store.constants.item(it.a - CONSTANT).bits;
            let high = store.constants.item(it.b - CONSTANT).bits;
            Rvalue::Operand(Operand::constant(
                output::write_type(terms, it.ty),
                (high as u128) << 64 | low as u128,
            ))
        }
    };
    p.writer.assign(target, rvalue);
}

#[never_panics]
fn write_listed<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    g: &mut Graph<'_>,
    p: &mut Packer,
    it: Instruction,
    own: u32,
)
where
    l >= 1,
    logic l
    requires set { CanWriteAt store.now terms.old p.old g.old it own }
    requires kind { is_listed (op_of it.op) ≡ true }
    requires housed { AreHoused store.now p.old.packing p.old.homes.values own }
    ensures housed { AreHoused store.now p.new.packing p.new.homes.values (own + 1) }
    ensures stays { Stays p.old p.new }
    ensures writes {
        WritesRow store.now terms.old terms.new g.old g.new p.old p.new it own λ _ _. Unit
    }
{
    let target = local_for(terms, &mut p.homes, &mut p.locals, own, it.ty);
    match it.op {
        Op::Call => write_call(store, terms, g, p, it, target),
        Op::Construct => {
            let ty = output::write_type(terms, it.ty);
            add_operands(store, &p.homes, it.list(), &mut p.writer.operands);
            p.writer.body.push(&Statement::Assign(
                target,
                Rvalue::Construct(ty, it.c, List::new(&p.writer.operands)),
            ));
        }
        Op::Addr => {
            let operands = [operand_of(store, &p.homes, it.a)];
            p.writer.assign(
                target,
                Rvalue::Intrinsic(Intrinsic::Addr, List::new(&operands)),
            );
        }
        _ => {
            let operands = [
                operand_of(store, &p.homes, it.a),
                operand_of(store, &p.homes, it.b),
            ];
            p.writer.assign(
                target,
                Rvalue::Intrinsic(Intrinsic::WithAddr, List::new(&operands)),
            );
        }
    }
}

#[never_panics]
fn write_call<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    g: &mut Graph<'_>,
    p: &mut Packer,
    it: Instruction,
    target: Local,
)
where
    l >= 1,
    logic l
    requires set { (own : ℕ) × CanWriteAt store.now terms.old p.old g.old it own }
    requires kind { op_of it.op ≡ Theory.call }
    requires housed { AreListedHoused store.now p.old.homes.values it.a it.b }
    ensures housed { p.new.homes ≡ p.old.homes }
    ensures stays { Stays p.old p.new }
    ensures writes { WritesCall store.now terms.old terms.new g.old g.new p.old p.new it target }
{
    let (id, arguments) = instances::name_of(terms, g, it.c);
    p.calls_shared |= arguments.len > 0;
    write_arguments(terms, arguments, &mut p.writer.arguments);
    add_operands(store, &p.homes, it.list(), &mut p.writer.operands);

    let callee = FunctionRef::Function(id, List::new(&p.writer.arguments));
    p.writer.body.push(&Statement::Call(target, callee, List::new(&p.writer.operands)));
}

#[never_panics]
fn write_other<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    p: &mut Packer,
    it: Instruction,
    own: u32,
)
where
    l >= 1,
    logic l
    requires set { CanWriteRow store.now terms.old p.old it own }
    requires kind { op_of it.op ≡ Theory.other }
    requires housed { AreHoused store.now p.old.packing p.old.homes.values own }
    ensures housed { AreHoused store.now p.new.packing p.new.homes.values (own + 1) }
    ensures stays { Stays p.old p.new }
    ensures writes {
        (g : _) → WritesRow store.now terms.old terms.new g g p.old p.new it own λ _ _. Unit
    }
{
    let other = homes::leaf_of(store, it);
    let (mut statement, term_count) = (other.statement.clone(), other.term_count);
    p.calls_shared |= term_count > 0;
    let Some(leaf) = statement.next() else {
        unreachable!()
    };
    let mentions = Span {
        start: it.list().end(),
        len: term_count,
    };
    stack_operands(store, &p.homes, it.list(), &mut p.replay.operands);
    stack_terms(
        store,
        terms,
        mentions,
        mentions_terms(&leaf),
        &mut p.replay.terms,
    );
    p.replay.target = local_for(terms, &mut p.homes, &mut p.locals, own, it.ty);
    replay_leaf(leaf, &mut p.replay, &mut p.writer);
}
