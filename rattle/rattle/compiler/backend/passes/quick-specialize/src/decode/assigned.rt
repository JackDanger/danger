// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds out whether each local has a value wherever a late statement reads it.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, generic_arg_of, operand_of };
ghost { from Rattle.specializer.specs.Internal.Decoding use IsSafe };
ghost { from Rattle.specializer.specs.Internal.Nested.Sure use IsInside, Notes, is_flagged };
ghost {
  from Rattle.specializer.specs.Internal.Nested.Watching use
    HasEnded, IsAlive, IsBefore, IsReady, Leads, ReadsLate, Walks, Watches, WatchesIn, everything,
    watching
};
ghost { use Rattle.specializer_rules.specs.Decoding };
ghost {
  from Rattle.specializer_rules.specs.Decoding use
    AssignsIn, after_leaf, is_assigned, is_known, is_nested
};
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from RattleLanguage.Options use all };
ghost { from RattleLanguage.Syntax use exit };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

mod sure;

use crate::mapping::{Mentions, list_leaf};
use crate::table::Table;
use mir::{Arm, Body, FunctionRef, GenericArg, List, Local, Operand, Rvalue, Statement};
use stack::{Machine, Step};
use sure::{Join, Sure};

#[derive(Drop)]
pub struct Watch {
    sure: Sure,
    /// Where the exits from each enclosing block or loop meet.
    targets: Vec<Join>,
    is_safe: bool,
    mentions: Mentions,
}

impl Watch {
    #[never_panics]
    pub fn new() -> Self {
        Watch {
            sure: Sure::new(),
            targets: Vec::new(),
            is_safe: true,
            mentions: Mentions {
                operands: Table::new(),
                types: Table::new(),
            },
        }
    }
}

/// The first walk learns where each local is last read, and forgets at a join what was assigned on
/// the ways to it. That is usually enough. The second keeps what is still to be read.
#[never_panics]
pub(crate) fn are_read_safely(
    w: &mut Watch,
    is_read_late: &Table<bool>,
    parameter_count: u32,
    body: &Body<'_>,
) -> bool
    ensures { IsTrue result → IsSafe is_read_late.now parameter_count (body_of body.now) }
{
    w.targets.clear();
    !w.sure.watch(is_read_late, parameter_count) || walk(w, body.clone()) || walk(w, body.clone())
}

#[never_panics]
fn walk(w: &mut Watch, body: Body<'_>) -> bool
    requires { IsInside w.old.sure × (w.old.targets ≡ []) }
    ensures { Walks w.old w.new (body_of body) result }
{
    w.sure.restart();
    w.is_safe = true;
    stack::run(w, body);
    w.is_safe
}

/// It may abort before it has read all of its operands.
#[never_panics]
pub(crate) fn is_late(leaf: &Statement<'_>) -> bool
    ensures { result ≡ Decoding.is_late (statement_of leaf.now) }
{
    match leaf {
        Statement::Call(_, name, _) | Statement::Assign(_, Rvalue::FunctionPointer(name)) => {
            uses_tables(name)
        }
        Statement::Assign(_, Rvalue::IsSame(GenericArg::TablePart(..), _)) => true,
        _ => false,
    }
}

#[never_panics]
fn uses_tables(name: &FunctionRef<'_>) -> bool
    ensures { result ≡ Decoding.uses_tables (function_ref_of name.now) }
{
    let FunctionRef::Method(witness, _, _, arguments) = name else {
        return false;
    };
    !(matches!(witness, GenericArg::Known(_)) && are_known(arguments.clone()))
}

#[never_panics]
fn are_known(mut arguments: List<'_, GenericArg>) -> bool
    ensures { result ≡ all is_known (map generic_arg_of arguments) }
{
    while let Some(argument) = arguments.next() {
        if !matches!(argument, GenericArg::Known(_)) {
            return false;
        }
    }
    true
}

/// A body that has come to a statement with bodies inside.
#[derive(Drop)]
pub struct Frame<'a> {
    awaited: Awaited<'a>,
    rest: Body<'a>,
}

#[derive(Drop)]
enum Awaited<'a> {
    Storage,
    Block,
    Loop,
    Arm(Arms<'a>),
    LastArm(Join),
}

/// The arms to come.
#[derive(Drop)]
struct Arms<'a> {
    keyed: List<'a, Arm<'a>>,
    last: Body<'a>,
    join: Join,
}

/// The body that a statement has to watch before it goes on.
type Inside<'a> = Option<(Body<'a>, Awaited<'a>)>;

impl<'a> Machine<Body<'a>> for Watch {
    type Frame = Frame<'a>;

    type Value = ();

    ghost contract = { lifted watching };

    #[inline(always)]
    #[never_panics]
    fn start(&mut self, mut rest: Body<'a>) -> Step<Body<'a>, Frame<'a>, ()> {
        while let Some(statement) = rest.next() {
            if self.sure.is_dead {
                return Step::Done(());
            }
            if let Some((inner, awaited)) = open_statement(self, statement) {
                return Step::Call(inner, Frame { awaited, rest });
            }
        }
        Step::Done(())
    }

    #[inline(always)]
    #[never_panics]
    fn resume(&mut self, frame: Frame<'a>, _: ()) -> Step<Body<'a>, Frame<'a>, ()> {
        match close_inner(self, frame.awaited) {
            Some((inner, awaited)) => Step::Call(inner, Frame { awaited, ..frame }),
            None => Step::Tail(frame.rest),
        }
    }
}

#[inline(always)]
#[never_panics]
fn open_statement<'a>(w: &mut Watch, statement: Statement<'a>) -> Inside<'a>
    requires { IsReady w.old × IsAlive w.old }
    ensures { Leads w.old (statement_of statement) w.new result }
{
    match statement {
        Statement::WithStorage(pointer, _, body) => {
            w.sure.assign(pointer);
            return Some((body, Awaited::Storage));
        }
        Statement::Cond(_, on_true, last) => {
            let (keyed, join) = (List::empty(), w.sure.parting());
            return Some((on_true, Awaited::Arm(Arms { keyed, last, join })));
        }
        Statement::Switch(_, keyed, last) => {
            let join = w.sure.parting();
            return open_arm(Arms { keyed, last, join });
        }
        Statement::Block(body) => {
            w.targets.push(w.sure.parting());
            return Some((body, Awaited::Block));
        }
        Statement::Loop(body) => {
            w.targets.push(w.sure.head());
            return Some((body, Awaited::Loop));
        }
        Statement::Exit(depth) => watch_exit(w, depth),
        Statement::Return(_) | Statement::Abort(_) | Statement::Unreachable => {
            w.sure.is_dead = true;
        }
        leaf => watch_leaf(w, leaf),
    }
    None
}

#[inline(always)]
#[never_panics]
fn open_arm(mut arms: Arms<'_>) -> Inside<'_>
    ensures { (old s now : _) → IsBefore old s now arms → Leads old s now result }
{
    match arms.keyed.next() {
        Some(arm) => Some((arm.body, Awaited::Arm(arms))),
        None => Some((arms.last, Awaited::LastArm(arms.join))),
    }
}

#[inline(always)]
#[never_panics]
fn close_inner<'a>(w: &mut Watch, awaited: Awaited<'a>) -> Inside<'a>
    requires { HasEnded awaited w.old }
    ensures { (it : HasEnded awaited w.old) → Leads it.old it.statement w.new result }
{
    match awaited {
        Awaited::Storage => {}
        Awaited::Block => w.sure.land(close(&mut w.targets)),
        Awaited::Loop => {
            close(&mut w.targets);
            w.sure.is_dead = true;
        }
        Awaited::Arm(mut arms) => {
            w.sure.meet(&mut arms.join);
            w.sure.leave(&arms.join);
            return open_arm(arms);
        }
        Awaited::LastArm(join) => w.sure.land(join),
    }
    None
}

#[never_panics]
fn close(targets: &mut Vec<Join>) -> Join
    requires { ¬ (targets.old ≡ []) }
    ensures { targets.old ≡ targets.new ++ [ result ] }
{
    targets.pop().unwrap()
}

#[inline(always)]
#[never_panics]
fn watch_exit(w: &mut Watch, depth: u32)
    requires { IsReady w.old × IsAlive w.old }
    ensures { WatchesIn w.old w.new (exit depth) }
{
    // An exit that has no target is declined, unless a constant test skips it.
    if (depth as usize) < w.targets.len() {
        let index = w.targets.len() - depth as usize - 1;
        w.sure.meet(&mut w.targets[index]);
    }
    w.sure.is_dead = true;
}

#[inline(always)]
#[never_panics]
fn watch_leaf(w: &mut Watch, leaf: Statement<'_>)
    requires { IsReady w.old × IsAlive w.old }
    ensures {
        Watches w.old w.new λ around before after.
          is_nested (statement_of leaf) ≡ false
          → AssignsIn everything around before (statement_of leaf) after
    }
{
    let target = target_of(&leaf);
    read_late(w, leaf);
    if let Some(target) = target {
        w.sure.assign(target);
    }
}

#[never_panics]
fn target_of(leaf: &Statement<'_>) -> Option<Local>
    ensures {
        IfSome result λ target. (sure : _) → after_leaf (statement_of leaf.now) sure target ≡ true
    }
{
    match leaf {
        Statement::Assign(target, _)
        | Statement::Bulk(target, ..)
        | Statement::Vector(target, _)
        | Statement::Call(target, ..) => Some(*target),
        _ => None,
    }
}

#[inline(always)]
#[never_panics]
fn read_late(w: &mut Watch, leaf: Statement<'_>)
    ensures { ReadsLate w.old w.new (statement_of leaf) }
{
    if !is_late(&leaf) {
        return;
    }
    w.mentions.operands.clear();
    w.mentions.types.clear();
    list_leaf(leaf, &mut w.mentions);
    w.sure.count_late();
    w.is_safe &= have_values(&mut w.sure, &w.mentions.operands);
}

#[never_panics]
fn have_values(sure: &mut Sure, operands: &Table<Operand>) -> bool
    ensures same { Notes sure.old sure.new }
    ensures found {
        IsTrue result
        → all (is_assigned (is_flagged sure.old.marks)) (map operand_of operands.now) ≡ true
    }
{
    let mut have = true;
    for index in 0..operands.len() {
        if let Operand::Copy(local) = operands.item(index) {
            have &= sure.read(local);
        }
    }
    have
}
