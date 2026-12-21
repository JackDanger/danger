// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lowers the statements that have bodies inside them.

ghost { from Rattle.body.types use statement-Statement as Statement };
ghost { from Rattle.lower.specs.Internal.Scene use tables, typed };

use crate::Error;
use crate::emitter::{Emitter, Open, Part, Switch, flags, frame, places, values};
use body::{Body, Home, Statement, Variable, Walk};
use mir::{ArmBuf, BodyBuf, List, Local, Operand};

impl<'a, 'f, 'e> Emitter<'a, 'f, 'e> {
    ghost { use Rattle.body.specs.Lowering as Lower };
    ghost { from Rattle.body.specs.Lowering use single };
    ghost { from Rattle.body.specs.Meaning use body_at, numbers };
    ghost { from Rattle.body.specs.Ranges use HasVariable };
    ghost { from Rattle.body.specs.Syntax use scope };
    ghost { from Rattle.body.types use statement-Statement as Statement };
    ghost { from Rattle.lower.specs.Internal.Emitting use IsNested, Keeps, Stays, Writes };
    ghost { from Rattle.lower.specs.Internal.Finishing use CanComplete, CanFinish, HasArms };
    ghost { from Rattle.lower.specs.Internal.Placing use CanUse };
    ghost {
      from Rattle.lower.specs.Internal.Ready use
        CanSwitchOn, EndsInside, IsReady, IsStarted, body_in
    };
    ghost { from Rattle.lower.specs.Internal.Scene use lang as lang_in, number, tables, typed };
    ghost {
      from Rattle.lower.specs.Internal.Walking use
        AreNested, Defers, Enters, HasNested, branch_on, completed, later_arms, lowering_one,
        storage_for, switch_with
    };
    ghost { from Rattle.mir.specs.Bodies use arms_with as lowered_arms, body_of };
    ghost { from RattleLemmas.Quantifiers use All };
    ghost { from RattleLemmas.Results use MatchResult, OnOk };
    ghost { from RattleLanguage.Options use bind };
    ghost { use RattleLanguage.Syntax as Mir };
    ghost { from std.Option use some };

    pub(super) fn enter(&mut self, walk: &mut Walk<Open>, body: Body, part: Part)
        requires walk { CanFinish self.old walk.old }
        requires inside { EndsInside self.old body }
        requires part { CanComplete self.old part }
        ensures walk { CanFinish self.new walk.new }
        ensures enters { Enters self.old self.new walk.old walk.new body part }
    {
        let outer = self.open();
        walk.enter(body, Open::Part(part, outer));
    }

    /// Writes the statement, or enters its next body.
    pub(super) fn after_part(&mut self, walk: &mut Walk<Open>, part: Part, inner: BodyBuf)
        requires ready { IsReady self.old }
        requires walk { CanFinish self.old walk.old }
        requires part { CanComplete self.old part }
        ensures walk { CanFinish self.new walk.new }
        ensures keeps { Keeps self.old self.new }
        ensures defers {
            HasNested self.old.function.function.now part
            → Defers self.old self.new walk.old walk.new (λ s. completed s part (body_of inner))
        }
    {
        match part {
            Part::Storage(variable) => self.push_storage(variable, inner),
            Part::Block => self.push_target(inner, false),
            Part::Loop => self.push_target(inner, true),
            Part::OnTrue {
                condition,
                on_false,
            } => self.enter(
                walk,
                on_false,
                Part::OnFalse {
                    condition,
                    on_true: inner,
                },
            ),
            Part::OnFalse { condition, on_true } => self.push_branch(condition, on_true, inner),
            Part::Arm(arm, mut switch) => {
                self.add_arm(&mut switch.lowered, self.function.keys(arm), inner);
                self.next_arm(walk, switch);
            }
            Part::Otherwise(
                Switch {
                    key,
                    mut lowered,
                    ..
                },
            ) => {
                self.push_switch(key, &mut lowered, inner);
                self.work.spare_arms.push(lowered);
            }
        }
    }

    fn push_target(&mut self, mut inner: BodyBuf, repeats: bool)
        ensures {
            Writes self.old self.new
              (λ _. some (single (cond repeats Mir.loop Mir.block (body_of inner))))
        }
    {
        if repeats {
            self.work.out.push_loop(&mut inner);
        } else {
            self.work.out.push_block(&mut inner);
        }
        self.work.spare.push(inner);
    }

    fn push_branch(&mut self, condition: body::Operand, mut on_true: BodyBuf, mut on_false: BodyBuf)
        requires ready { IsReady self.old }
        requires condition { CanUse self.old condition }
        ensures {
            Writes self.old self.new
              (λ s. some (branch_on s condition (body_of on_true) (body_of on_false)))
        }
    {
        let test = values::operand(self, condition);
        self.work.out.push_cond(test, &mut on_true, &mut on_false);
        self.work.spare.push(on_true);
        self.work.spare.push(on_false);
    }

    pub(super) fn switch(
        &mut self,
        walk: &mut Walk<Open>,
        place: body::Place,
        arms: body::Arms,
        otherwise: Body,
    ) -> Result<(), Error>
        requires ready { IsReady self.old }
        requires place { CanSwitchOn self.old place }
        requires arms { HasArms self.old arms otherwise }
        requires walk { CanFinish self.old walk.old }
        ensures walk { OnOk result (CanFinish self.new walk.new) }
        ensures keeps { OnOk result (Keeps self.old self.new) }
        ensures defers {
            MatchResult result
              (λ _.
                AreNested self.old.function.function.now arms otherwise
                → Defers self.old self.new walk.old walk.new
                    (λ s. lowering_one s (Statement.Switch place arms otherwise)))
              (λ _. ⊥)
        }
    {
        let key = places::key_of(self, place)?;
        let mut lowered = match self.work.spare_arms.pop() {
            Some(buffer) => buffer,
            None => ArmBuf::new(),
        };
        lowered.clear();

        self.next_arm(
            walk,
            Switch {
                key,
                arms,
                otherwise,
                entered: 0,
                lowered,
            },
        );
        Ok(())
    }

    pub(super) fn next_arm(&mut self, walk: &mut Walk<Open>, mut switch: Switch)
        requires walk { CanFinish self.old walk.old }
        requires arms { HasArms self.old switch.arms switch.otherwise }
        ensures walk { CanFinish self.new walk.new }
        ensures keeps { Keeps self.old self.new }
        ensures defers {
            AreNested self.old.function.function.now switch.arms switch.otherwise
            → Defers self.old self.new walk.old walk.new
                (λ s. bind (later_arms s switch) λ rest. some (switch_with switch rest))
        }
    {
        match self.function.arms(switch.arms).get(switch.entered) {
            Some(&arm) => {
                switch.entered += 1;
                self.enter(walk, arm.body(), Part::Arm(arm, switch));
            }
            None => self.enter(walk, switch.otherwise, Part::Otherwise(switch)),
        }
    }

    pub(super) fn add_arm(&mut self, arms: &mut ArmBuf, keys: &[u64], mut inner: BodyBuf)
        ensures stays { Stays self.old self.new }
        ensures arms { arms.new ≡ arms.old ++ [ record { keys = keys.now; body = inner } ] }
    {
        self.work.keys.clear();
        for &key in keys {
            self.work.keys.push(key as u128);
        }
        arms.push_arm(List::new(&self.work.keys), &mut inner);
        self.work.spare.push(inner);
    }

    pub(super) fn push_switch(&mut self, key: Local, arms: &mut ArmBuf, mut otherwise: BodyBuf)
        ensures {
            Writes self.old self.new (λ _.
              some (single (Mir.switch (Mir.copy key) (lowered_arms body_of arms.old otherwise))))
        }
    {
        self.work
            .out
            .push_switch(Operand::Copy(key), arms, &mut otherwise);
        self.work.spare.push(otherwise);
    }

    pub(super) fn scope(&mut self, walk: &mut Walk<Open>, variables: &[Variable], body: Body)
        requires ready { IsReady self.old }
        requires variables { All (HasVariable (body_in self.old)) variables.now }
        requires inside { EndsInside self.old body }
        requires walk { CanFinish self.old walk.old }
        ensures walk { CanFinish self.new walk.new }
        ensures keeps { Keeps self.old self.new }
        ensures defers {
            IsNested self.old body
            → Defers self.old self.new walk.old walk.new (λ s.
              Lower.lower_statement
                (lang_in s)
                (typed s)
                s.convention
                (scope (numbers variables.now) (body_at (number s) (tables s) body.field-0)))
        }
    {
        walk.enter(body, Open::Scope);
        for &variable in variables {
            let declaration = *self.function.declaration(variable);
            match declaration.home {
                Home::InLocal => {}
                Home::OnStack => {
                    // The storage holds the whole body, so nothing is left outside it.
                    walk.go_to(body.end());
                    self.enter(walk, body, Part::Storage(variable));
                }
                Home::InFrame => frame::point_into_frame(self, self.local(variable), variable),
            }
        }
        flags::clear_flags(self, variables);
    }

    fn push_storage(&mut self, variable: Variable, mut inner: BodyBuf)
        requires started { IsStarted self.old }
        requires has { HasVariable (body_in self.old) variable }
        ensures { Writes self.old self.new (λ s. some (storage_for s variable (body_of inner))) }
    {
        let (local, ty) = (
            self.local(variable),
            self.erasure.ty(self.function.declaration(variable).ty),
        );
        self.work.out.push_storage(local, ty, &mut inner);
        self.work.spare.push(inner);
    }
}
