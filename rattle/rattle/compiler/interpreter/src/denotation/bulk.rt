// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copying, filling and comparing runs of bytes, as plain accesses. See `Bulk.antt`.

ghost { from Rattle.interpreter.specs.Holding use Fits, Gives, IsPlain };
ghost { from RattleLemmas.Results use IfOk };

use crate::denotation::context::Evaluator;
use crate::language::bytes::{self, Byte, Range};
use crate::language::operators::three_way;
use crate::language::value::{Pointer, Value};
use crate::machine::world::World;
use crate::outcome::{Fault, Outcome, require};
use mir::{BulkOp, IntTy};

impl Evaluator<'_> {
    pub(crate) fn bulk<level l>(&mut self, op: BulkOp, operands: &[Value]) -> Result<Value, Outcome>
        logic l
        ensures { (Gives {l}) self.old.types self.new.types (Fits {l}) result }
    {
        if let [Value::Pointer(first), _, size] = operands {
            self.prepare_read(*first, size.as_usize()?)?;
        }
        if let [_, Value::Pointer(second), size] = operands {
            self.prepare_read(*second, size.as_usize()?)?;
        }
        Ok(self.world.bulk(op, operands)?)
    }
}

impl World {
    fn bulk<level l>(&mut self, op: BulkOp, operands: &[Value]) -> Result<Value, Fault>
        logic l
        ensures { IfOk result (IsPlain {l}) }
    {
        let [Value::Pointer(first), second, size] = operands else {
            return Err(Fault::InvalidOperands);
        };
        let size = size.as_usize()?;

        match op {
            BulkOp::CopyBytes => self.copy(*first, second.as_pointer()?, size),
            BulkOp::CopyNonoverlapping => {
                let from = second.as_pointer()?;
                let (target, source) = (
                    Range {
                        start: first.address,
                        size,
                    },
                    Range {
                        start: from.address,
                        size,
                    },
                );
                require(!target.overlaps(source), Fault::OverlappingCopy)?;
                self.copy(*first, from, size)
            }
            BulkOp::FillBytes => self.fill(
                *first,
                (second.as_number(IntTy::U8)? % 256) as u8,
                size,
            ),
            BulkOp::CompareBytes => self.compare(*first, second.as_pointer()?, size),
        }
    }

    fn copy<level l>(&mut self, to: Pointer, from: Pointer, size: u64) -> Result<Value, Fault>
        logic l
        ensures { IfOk result (IsPlain {l}) }
    {
        let bytes = self.load(from, size, 1)?;
        self.store(to, 1, &bytes)?;
        Ok(Value::Unit)
    }

    /// This starts from the old bytes, so a huge size is out of bounds before it can exhaust memory.
    fn fill<level l>(&mut self, to: Pointer, number: u8, size: u64) -> Result<Value, Fault>
        logic l
        ensures { IfOk result (IsPlain {l}) }
    {
        let mut bytes = self.memory.load(to, size, 1)?;
        bytes.fill(Byte::new(number));
        self.store(to, 1, &bytes)?;
        Ok(Value::Unit)
    }

    /// The first byte that differs decides, but every byte has to be initialized.
    fn compare<level l>(&mut self, left: Pointer, right: Pointer, size: u64) -> Result<Value, Fault>
        logic l
        ensures { IfOk result (IsPlain {l}) }
    {
        let left = self.load_numbers(left, size)?;
        let right = self.load_numbers(right, size)?;
        Ok(three_way(left.cmp(&right)))
    }

    fn load_numbers(&mut self, from: Pointer, size: u64) -> Result<Vec<u8>, Fault> {
        let loaded = self.load(from, size, 1)?;
        self.check_numbers(&loaded)?;
        bytes::numbers(&loaded)
    }
}
