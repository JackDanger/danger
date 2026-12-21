// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a body has in it, so that a pass with nothing to work on isn't run.

ghost { from Rattle.mir.specs.Bodies use statement_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of, rvalue_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use IsAllowed, NamesOnly, PlaceNames, below
};
ghost { from RattleLanguage.Proofs.Options use All };
ghost { from RattleMirOptimizer.Promote.Reads use operands_of };
ghost { from std.List use map };

use mir::{FunctionRef, GenericArg, List, Local, Operand, Place, Projection, Rvalue, Statement};

#[derive(Clone, Copy)]
pub struct Contents {
    /// A load from storage whose address stays here, or a store to it.
    pub uses_storage: bool,
    /// An access to any storage, at an index that is in a local.
    pub has_index: bool,
    /// A value may be both put together and taken apart.
    pub has_parts: bool,
    /// A branch or an exit.
    pub has_control: bool,
    /// A call through a pointer or a table.
    pub has_late_call: bool,
    /// An address inside storage whose variant was read.
    pub lends_tested: bool,
}

impl Contents {
    pub const ANY: Contents = Contents {
        uses_storage: true,
        has_index: true,
        has_parts: true,
        has_control: true,
        has_late_call: true,
        lends_tested: true,
    };
}

/// It sees the statements in order.
#[derive(Drop)]
pub struct Inventory {
    pub found: Contents,
    usages: Vec<Usage>,
    has_storage: bool,
    /// For each local, which of the marks below it has.
    marks: Vec<u8>,
    ghost count: { length marks ≡ length usages },
}

const BUILT: u8 = 1;

const OPENED: u8 = 2;

const COPIED: u8 = 4;

#[derive(Clone, Copy)]
enum Usage {
    Value,
    Unused,
    Accessed,
    /// Its variant was read, so an arm that lends it may never run.
    Tested,
    Lent,
}

impl Inventory {
    pub fn new(local_count: u32) -> Self
        ensures { length result.usages ≡ local_count }
    {
        Inventory {
            found: Contents {
                uses_storage: false,
                has_index: false,
                has_parts: false,
                has_control: false,
                has_late_call: false,
                lends_tested: false,
            },
            usages: vec![Usage::Value; local_count as usize],
            has_storage: false,
            marks: vec![0; local_count as usize],
        }
    }

    pub fn storage(&mut self, pointer: Local)
        requires { pointer < length self.old.usages }
        ensures { length self.new.usages ≡ length self.old.usages }
    {
        self.has_storage = true;
        if let Usage::Value = self.usages[pointer as usize] {
            self.usages[pointer as usize] = Usage::Unused;
        }
    }

    pub fn contents(&self) -> Contents {
        let is_used = |it: &Usage| matches!(it, Usage::Accessed | Usage::Tested);
        Contents {
            uses_storage: self.has_storage && self.usages.iter().any(is_used),
            has_parts: self.has(BUILT | OPENED)
                || (self.has(BUILT | COPIED) && self.has(OPENED | COPIED)),
            ..self.found
        }
    }

    fn has(&self, marks: u8) -> bool {
        self.marks.iter().any(|it| it & marks == marks)
    }

    #[inline]
    fn mark(&mut self, local: Local, mark: u8)
        requires { local < length self.old.usages }
        ensures { length self.new.usages ≡ length self.old.usages }
    {
        self.marks[local as usize] |= mark;
    }

    /// For an assignment that stays.
    #[inline]
    pub fn keep(&mut self, target: Local, rvalue: &Rvalue<'_>)
        requires target { target < length self.old.usages }
        requires names {
            All (IsAllowed (below (length self.old.usages))) (operands_of (rvalue_of rvalue.now))
        }
        ensures { length self.new.usages ≡ length self.old.usages }
    {
        self.mark_parts(target, rvalue);
        if self.has_storage {
            self.lend_to(rvalue);
        }
    }

    #[inline]
    fn mark_parts(&mut self, target: Local, rvalue: &Rvalue<'_>)
        requires target { target < length self.old.usages }
        requires names {
            All (IsAllowed (below (length self.old.usages))) (operands_of (rvalue_of rvalue.now))
        }
        ensures { length self.new.usages ≡ length self.old.usages }
    {
        match rvalue {
            Rvalue::Construct(..) => self.mark(target, BUILT),
            Rvalue::Extract(Operand::Copy(whole), ..) | Rvalue::VariantOf(Operand::Copy(whole)) => {
                self.mark(*whole, OPENED)
            }
            Rvalue::Operand(Operand::Copy(source)) => {
                self.mark(target, COPIED);
                self.mark(*source, COPIED);
            }
            _ => {}
        }
    }

    #[inline]
    fn lend_to(&mut self, rvalue: &Rvalue<'_>)
        requires {
            All (IsAllowed (below (length self.old.usages))) (operands_of (rvalue_of rvalue.now))
        }
        ensures { length self.new.usages ≡ length self.old.usages }
    {
        match rvalue {
            Rvalue::Operand(value) | Rvalue::Cast(_, _, value) => self.lend(*value),
            Rvalue::Construct(_, _, values) => self.lend_each(values.clone()),
            Rvalue::Intrinsic(_, values) => self.lend_each(values.clone()),
            Rvalue::AddressOf(place) if !self.is_tested(place.pointer) => self.lend(place.pointer),
            Rvalue::AddressOf(_) => self.found.lends_tested = true,
            _ => {}
        }
    }

    #[inline]
    pub fn leaf(&mut self, leaf: &Statement<'_>)
        requires { NamesOnly (below (length self.old.usages)) (statement_of leaf.now) }
        ensures { length self.new.usages ≡ length self.old.usages }
    {
        match leaf {
            Statement::Assign(_, Rvalue::Load(place)) => self.access(place, Usage::Accessed),
            Statement::Assign(_, Rvalue::VariantAt(place)) => self.access(place, Usage::Tested),
            Statement::Store(place, value) => {
                self.access(place, Usage::Accessed);
                self.lend(*value);
            }
            Statement::Call(_, callee, arguments) => {
                self.found.has_late_call |= is_late(callee);
                self.lend_each(arguments.clone());
            }
            Statement::Exit(_) => self.found.has_control = true,
            _ => {}
        }
    }

    fn access(&mut self, place: &Place<'_>, usage: Usage)
        requires { PlaceNames (below (length self.old.usages)) (place_of place.now) }
        ensures { length self.new.usages ≡ length self.old.usages }
    {
        let Operand::Copy(pointer) = place.pointer else {
            return;
        };
        match self.usages[pointer as usize] {
            Usage::Value => return,
            Usage::Unused | Usage::Accessed => self.usages[pointer as usize] = usage,
            Usage::Tested | Usage::Lent => {}
        }
        self.found.has_index |= has_index(place);
    }

    fn is_tested(&self, pointer: Operand) -> bool
        requires { IsAllowed (below (length self.now.usages)) (operand_of pointer) }
    {
        let Operand::Copy(local) = pointer else {
            return false;
        };
        matches!(self.usages[local as usize], Usage::Tested)
    }

    fn lend_each(&mut self, mut values: List<'_, Operand>)
        requires { All (IsAllowed (below (length self.old.usages))) (map operand_of values) }
        ensures { length self.new.usages ≡ length self.old.usages }
    {
        if self.has_storage {
            'values: while let Some(value) = values.next() {
                self.lend(value);
            }
        }
    }

    #[inline]
    fn lend(&mut self, value: Operand)
        requires { IsAllowed (below (length self.old.usages)) (operand_of value) }
        ensures { length self.new.usages ≡ length self.old.usages }
    {
        let Operand::Copy(local) = value else {
            return;
        };
        match self.usages[local as usize] {
            Usage::Value => {}
            _ => self.usages[local as usize] = Usage::Lent,
        }
    }
}

fn has_index(place: &Place<'_>) -> bool {
    let mut steps = place.projections.clone();
    while let Some(step) = steps.next() {
        if matches!(step, Projection::Element(Operand::Copy(_))) {
            return true;
        }
    }
    false
}

fn is_late(callee: &FunctionRef<'_>) -> bool {
    !matches!(
        callee,
        FunctionRef::Function(..) | FunctionRef::Method(GenericArg::Known(_), ..)
    )
}
