// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes nested bodies, and reuses their memory.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use rvalue_of };
ghost { from Rattle.specializer.specs.Internal.Nested.Writing use Appends };
ghost { use RattleLanguage.Syntax };

use mir::{ArmBuf, BodyBuf, GenericArg, Local, Operand, Projection, Rvalue, Statement};

#[derive(Drop)]
pub struct Writer {
    /// The innermost body that is open.
    pub body: BodyBuf,
    spare: Vec<BodyBuf>,
    spare_arms: Vec<ArmBuf>,

    // These hold the lists of the statement that is being put together.
    pub operands: Vec<Operand>,
    pub projections: Vec<Projection>,
    pub arguments: Vec<GenericArg>,
}

impl Writer {
    #[never_panics]
    pub fn new() -> Self
        ensures { body_of result.body ≡ Syntax.skip }
    {
        Writer {
            body: BodyBuf::new(),
            spare: Vec::new(),
            spare_arms: Vec::new(),
            operands: Vec::new(),
            projections: Vec::new(),
            arguments: Vec::new(),
        }
    }

    #[inline]
    #[never_panics]
    pub fn push(&mut self, statement: &Statement<'_>)
        ensures { Appends self.old.body self.new.body (statement_of statement.now) }
    {
        self.body.push(statement);
    }

    #[inline]
    #[never_panics]
    pub fn assign(&mut self, target: Local, rvalue: Rvalue<'_>)
        ensures {
            Appends self.old.body self.new.body (Syntax.assign target (rvalue_of rvalue))
        }
    {
        self.body.push(&Statement::Assign(target, rvalue));
    }

    /// Starts a nested body, and gives the one around it.
    #[never_panics]
    pub fn open(&mut self) -> BodyBuf
        ensures outer { result ≡ self.old.body }
        ensures inner { body_of self.new.body ≡ Syntax.skip }
    {
        let mut inner = match self.spare.pop() {
            Some(buffer) => buffer,
            None => BodyBuf::new(),
        };
        inner.clear();
        std::mem::replace(&mut self.body, inner)
    }

    #[never_panics]
    pub fn close(&mut self, outer: BodyBuf) -> BodyBuf
        ensures inner { result ≡ self.old.body }
        ensures outer { self.new.body ≡ outer }
    {
        std::mem::replace(&mut self.body, outer)
    }

    #[never_panics]
    pub fn recycle(&mut self, buffer: BodyBuf)
        ensures { self.new.body ≡ self.old.body }
    {
        self.spare.push(buffer);
    }

    #[never_panics]
    pub fn open_arms(&mut self) -> ArmBuf
        ensures empty { result ≡ [] }
        ensures same { self.new.body ≡ self.old.body }
    {
        let mut arms = match self.spare_arms.pop() {
            Some(buffer) => buffer,
            None => ArmBuf::new(),
        };
        arms.clear();
        arms
    }

    #[never_panics]
    pub fn recycle_arms(&mut self, buffer: ArmBuf)
        ensures { self.new.body ≡ self.old.body }
    {
        self.spare_arms.push(buffer);
    }
}
