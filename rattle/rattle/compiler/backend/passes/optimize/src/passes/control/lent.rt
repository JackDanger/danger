// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a statement that lends a place on one of its ways out, to code that follows at once. With
//! that code on each way, propagation reads the place itself, and its storage may be promoted.

use super::shapes::Shape;
use crate::reads::add_reads;
use crate::table::Table;
use crate::uses::target_of;
use mir::{Body, Local, Operand, Place, Preorder, Rvalue, Statement, Ty};
use std::mem::replace;

/// The most ways out.
const MAX_EDGES: u32 = 4;

/// The most statements in the one that lends, and in what follows it.
const MAX_STATEMENTS: u32 = 40;

/// The most bodies and arms in the one that lends.
const MAX_SHAPES: u32 = 16;

/// A function with more is not worth more rounds.
pub const MAX_SHAPES_FOR_ROUNDS: u32 = 200;

/// The most addresses that the function takes in a variable that may yet leave memory.
const MAX_LOANS: u32 = 2;

/// How many ways out may get a copy in one run of the pass, since a copy may lend again.
const MAX_COPIES: u32 = 32;

/// A larger function has one more for this many locals.
const LOCALS_PER_COPY: u32 = 16;

/// `pointer` holds the address of a place behind `owner`.
#[derive(Clone, Copy)]
struct Loan {
    owner: Operand,
    pointer: Local,
}

/// The local that last took the address of a place inside the statement, or a copy of it.
fn lent_in(compound: &Statement<'_>) -> Option<Loan> {
    let (mut owner, mut found, mut count) = (Operand::Constant(Ty::Unit, 0), None, 0);
    let mut walk = Preorder::new(Body::empty(), ());
    walk.enter(compound, ());
    while let Some(statement) = &walk.next_untagged() {
        if count >= MAX_STATEMENTS {
            return None;
        }
        count += 1;
        walk.enter(statement, ());
        match statement {
            Statement::Assign(target, Rvalue::AddressOf(place)) => {
                owner = place.pointer;
                found = Some(*target);
            }
            Statement::Assign(target, Rvalue::Operand(Operand::Copy(source)))
                if found == Some(*source) => {
                found = Some(*target);
            }
            _ => {}
        }
    }
    let pointer = found?;
    Some(Loan { owner, pointer })
}

/// The local is the address of a variable.
const VARIABLE: u32 = 1;

/// Something other than a load, a store or a loan reads the local.
const HANDED: u32 = 2;

/// One loan, in the count above those marks.
const LOAN: u32 = 4;

/// What the whole function does with each local, found in one walk when it is first asked.
#[derive(Drop)]
pub struct Survey<'b> {
    /// What is left to read.
    unread: Body<'b>,
    local_count: u32,
    marks: Table<u32>,
    copies_left: u32,
}

impl<'b> Survey<'b> {
    pub fn new(whole: Body<'b>, local_count: u32) -> Self {
        Survey {
            unread: whole,
            local_count,
            marks: Table::new(),
            copies_left: MAX_COPIES.saturating_add(local_count / LOCALS_PER_COPY),
        }
    }

    fn marks_of(&mut self, local: Local) -> u32
        ensures { local < length self.new.marks }
    {
        self.marks.reach(local);
        self.marks.item(local)
    }

    fn mark(&mut self, local: Local, mark: u32) {
        let marks = self.marks_of(local);
        self.marks.put(local, marks | mark);
    }

    fn lend(&mut self, owner: Operand) {
        if let Operand::Copy(local) = owner {
            let marks = self.marks_of(local);
            self.marks.put(local, marks.saturating_add(LOAN));
        }
    }

    /// Marks what the statement reads, but for the pointer that it goes through.
    fn hand_on(
        &mut self,
        statement: &Statement<'_>,
        through: Option<Operand>,
        all: &mut Table<Local>,
    ) {
        add_reads(statement, all);
        while let Some(read) = all.pop() {
            if !matches!(through, Some(Operand::Copy(pointer)) if pointer == read) {
                self.mark(read, HANDED);
            }
        }
    }

    fn read(&mut self) {
        self.marks.reach(self.local_count);
        let mut all = Table::new();
        let mut walk = Preorder::new(replace(&mut self.unread, Body::empty()), ());
        while let Some(statement) = &walk.next_untagged() {
            walk.enter(statement, ());
            match statement {
                Statement::WithStorage(pointer, ..) => self.mark(*pointer, VARIABLE),
                Statement::Assign(_, Rvalue::Load(_) | Rvalue::VariantAt(_)) => {}
                Statement::Store(place, _) => {
                    self.hand_on(statement, Some(place.pointer), &mut all);
                }
                Statement::Assign(_, Rvalue::AddressOf(place)) => {
                    self.lend(place.pointer);
                    self.hand_on(statement, Some(place.pointer), &mut all);
                }
                _ => self.hand_on(statement, None, &mut all),
            }
        }
    }

    fn pay_for(&mut self, copies: u32) -> bool {
        let Some(left) = self.copies_left.checked_sub(copies) else {
            return false;
        };
        self.copies_left = left;
        true
    }

    /// Whether `owner` is a variable that the function lends in few places, and hands to nothing.
    fn may_be_freed(&mut self, owner: Operand) -> bool {
        let Operand::Copy(owner) = owner else {
            return false;
        };
        self.read();
        let marks = self.marks_of(owner);
        marks % LOAN == VARIABLE && marks / LOAN <= MAX_LOANS
    }
}

/// Whether one way alone sets the local. Where two do, the choice needs no branch.
fn is_set_once(compound: &Statement<'_>, pointer: Local) -> bool {
    let mut is_set = false;
    let mut walk = Preorder::new(Body::empty(), ());
    walk.enter(compound, ());
    while let Some(statement) = &walk.next_untagged() {
        walk.enter(statement, ());
        if target_of(statement) == Some(pointer) {
            if is_set {
                return false;
            }
            is_set = true;
        }
    }
    true
}

fn is_behind(place: &Place<'_>, pointer: Local) -> bool {
    matches!(place.pointer, Operand::Copy(own) if own == pointer)
}

/// Whether the code is short, and reads or writes there before any loop or call.
fn goes_through(body: Body<'_>, pointer: Local) -> bool {
    let (mut found, mut count) = (false, 0);
    let mut walk = Preorder::new(body, ());
    while let Some(statement) = &walk.next_untagged() {
        if count >= MAX_STATEMENTS {
            return false;
        }
        count += 1;
        walk.enter(statement, ());
        match statement {
            Statement::Assign(_, Rvalue::Load(place) | Rvalue::VariantAt(place))
            | Statement::Store(place, _)
                if is_behind(place, pointer) => {
                found = true;
            }
            Statement::Loop(_) | Statement::Call(..) if !found => return false,
            // What follows a block with one exit is written out there, so each copy would repeat it.
            Statement::Exit(_) => return false,
            _ => {}
        }
    }
    found
}

/// Whether `rest` should follow each way out of the first statement of `from`.
pub fn is_read_after(
    survey: &mut Survey<'_>,
    from: &Body<'_>,
    own: Shape,
    rest: &Body<'_>,
) -> bool {
    if own.edges < 2 || own.edges > MAX_EDGES || own.is_pinned || own.inside > MAX_SHAPES {
        return false;
    }
    let mut first = from.clone();
    let Some(compound) = &first.next() else {
        return false;
    };
    let Some(loan) = lent_in(compound) else {
        return false;
    };
    goes_through(rest.clone(), loan.pointer)
        && is_set_once(compound, loan.pointer)
        && survey.may_be_freed(loan.owner)
        && survey.pay_for(own.edges)
}
