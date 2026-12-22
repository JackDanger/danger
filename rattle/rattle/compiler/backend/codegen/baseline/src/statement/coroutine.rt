// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Resumes a coroutine, by jumping to the label that its tag names.

ghost { from Rattle.assembler.specs.Assembler use Appends, Nothing };
ghost { from Rattle.assembler.specs.Labels use IsComplete };
ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Meaning use place_of };
ghost { from Rattle.x64_backend.specs.Statements.Cases use HasLabels };
ghost { from Rattle.x64_backend.specs.Emits use Adds };
ghost { from Rattle.x64_backend.specs.Labels use Awaits, Resumes, cleared };
ghost {
  from Rattle.x64_backend.specs.Statements.Scopes use
    BindsPoints, CompilesCoroutine, HasPoints, ResumesAt, flatten, or_zero, point_at
};
ghost { use Rattle.x64_refinement.specs.Internal.Statement as spec };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use OnSome };
ghost { from RattleLemmas.Results use OnOk };

use crate::codegen::Codegen;
use crate::refusal::Refusal;
use crate::scopes::Scopes;
use crate::statement::cases::{Case, jump_to_case};
use assembler::{Instruction, Label, Unbound};
use mir::{Body, Local, Operand, Place, Rvalue, Statement};
use object::Runtime;

impl<'a> Codegen<'a> {
    /// The code panics if the tag names no label.
    pub fn coroutine(
        &mut self,
        scopes: &mut Scopes,
        tag: Place<'_>,
        local: Local,
        labels: u32,
        body: Body<'_>,
    ) -> Result<(), Refusal>
        requires outermost { scopes.old ≡ ([], []) }
        requires no_label { IsComplete self.old.asm }
        ensures complete { OnOk result (IsComplete self.new.asm) }
        ensures compiles {
            OnOk result (
              CompilesCoroutine self.old self.new
                (place_of tag)
                local labels
                (body_of body))
        }
        ensures has_label { OnOk result (0 < labels) }
        ensures starts {
            OnOk result ((rest : Mir.Body) × (body_of body ≡ Mir.seq (Mir.label 0) rest))
        }
    {
        if labels == 0 {
            return Err(Refusal::IllTyped);
        }
        expect_first_label(body.clone())?;

        let depth = self.depth;
        self.assign(local, Rvalue::Load(tag))?;
        self.free_temporaries(depth);
        self.load_key(Operand::Copy(local))?;

        make_resume_points(self, labels);
        jump_to_resume_point(self, labels);
        self.call_runtime(Runtime::Panic);

        self.body(scopes, body)?;
        self.emit(Instruction::Ud2);

        bind_missing_points(self, labels);
        self.call_runtime(Runtime::Panic);
        Ok(())
    }

    fn resume_point(&self, number: u32) -> Option<Label>
        ensures point { flatten (Some result) ≡ point_at self.now.resume_points number }
        ensures is_inside { OnSome result (number < length self.now.resume_points) }
    {
        match self.resume_points.get(number as usize) {
            Some(Some(point)) => Some(point.label()),
            _ => None,
        }
    }

    fn take_resume_point(&mut self, number: usize) -> Option<Unbound>
        ensures rest { self.new ≡ record self.old { resume_points = self.new.resume_points } }
        ensures point { flatten (Some result) ≡ point_at self.old.resume_points number }
        ensures points {
            self.new.resume_points ≡ cleared self.old.resume_points number
        }
    {
        if number >= self.resume_points.len() {
            return None;
        }
        std::mem::replace(&mut self.resume_points[number], None)
    }

    pub fn swap_resume_points(&mut self, points: Vec<Option<Unbound>>) -> Vec<Option<Unbound>>
        ensures rest { self.new ≡ record self.old { resume_points = points } }
        ensures old_points { result ≡ self.old.resume_points }
    {
        std::mem::replace(&mut self.resume_points, points)
    }
}

fn make_resume_points(pass: &mut Codegen<'_>, count: u32)
    requires { IsComplete pass.old.asm }
    ensures awaits { Awaits [] pass.new }
    ensures rest {
        pass.new ≡ record pass.old { asm = pass.new.asm; resume_points = pass.new.resume_points }
    }
    ensures appends { Appends pass.old.asm pass.new.asm Nothing }
    ensures points { HasPoints pass.new.resume_points count }
{
    let mut points = Vec::new();
    for number in 0..count {
        points.push(Some(pass.fresh_label()));
    }
    pass.swap_resume_points(points);
}

/// Goes on with the code that follows if `rax` numbers no point.
fn jump_to_resume_point(pass: &mut Codegen<'_>, count: u32)
    requires points { HasPoints pass.old.resume_points count }
    requires awaits { Awaits [] pass.old }
    ensures {
        Adds pass.old pass.new (
          spec.JumpToPoint (λ number. or_zero (point_at pass.old.resume_points number)) count)
    }
{
    let cases = resume_cases(pass, count);
    let missing = pass.fresh_label();

    jump_to_case(pass, cases, false, missing.label());
    pass.bind_label(missing);
}

fn resume_cases(pass: &Codegen<'_>, count: u32) -> Vec<Case>
    requires points { HasPoints pass.now.resume_points count }
    requires awaits { Awaits [] pass.now }
    ensures value {
        result ≡ spec.resume_cases
          (λ number. or_zero (point_at pass.now.resume_points number))
          count
    }
    ensures made { HasLabels pass.now.asm result }
{
    let mut cases = Vec::with_capacity(count as usize);
    for number in 0..count {
        let label = pass.resume_point(number).unwrap();
        cases.push((number as u128, label));
    }
    cases
}

/// Binds the points whose labels the body doesn't have.
fn bind_missing_points(pass: &mut Codegen<'_>, count: u32)
    requires { Awaits [] pass.old × (length pass.old.resume_points ≡ count) }
    ensures binds { BindsPoints pass.old pass.new count }
    ensures complete { IsComplete pass.new.asm }
{
    for number in 0..count {
        resume_here(pass, number);
    }
}

/// A label does nothing in MIR. Only the first with its number, outside any storage, has a point.
pub fn resume_here(pass: &mut Codegen<'_>, number: u32)
    requires { (around : _) × Awaits around pass.old }
    ensures resumes { ResumesAt pass.old pass.new number }
    ensures labels { Resumes pass.old pass.new }
    ensures points { pass.new.resume_points ≡ cleared pass.old.resume_points number }
{
    if let Some(label) = pass.take_resume_point(number as usize) {
        pass.bind_label(label);
    }
}

fn expect_first_label(mut body: Body<'_>) -> Result<(), Refusal>
    ensures { OnOk result ((rest : Mir.Body) × (body_of body ≡ Mir.seq (Mir.label 0) rest)) }
{
    let Some(Statement::Label(number)) = body.next() else {
        return Err(Refusal::IllTyped);
    };
    if number != 0 {
        return Err(Refusal::Unsupported);
    }
    Ok(())
}
