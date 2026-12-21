// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Starts a draft, as a function at closed generic arguments.
//!
//! Each call through a known witness goes straight to its function, or to that function's instance if
//! the plan has one.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, operand_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    CalleeIn, IsTyped, IsTypedDraft, StatementIn, StaysTyped, StillReads
};
ghost {
  from Rattle.mir_optimizer.specs.Copies use
    AreInstances, Begins, HasInstances, Holds, IsCopiedIn, IsSpecialized, Reaches, Specializes,
    StaysPut, context_in, guest_at, own_terms, reads_own, renaming_scope, rewrites_by, specializing,
    writes_closed
};
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Scoping use
    Bounded, CalleeNames, IsScoped, IsSteady, NamesOnly, StaysScoped, below, scoped_by
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use AddsNoExit, IsTame, IsWalkable };
ghost {
  from Rattle.mir_optimizer.specs.Terms use
    AreCallsBelow, Fits, IsInstance, KeepsItems, Learns, StandsFor, count_of
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Wrote };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Syntax use ◌⨾◌ };
ghost { from RattleLanguage.Value use Callee };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleMirOptimizer.Copying use Host, to_caller };
ghost { from std.List use map };

use super::rename::Renaming;
use crate::draft::Draft;
use crate::mapping::{Mapping, map_leaf, map_operands};
use crate::table::{Table, try_u32};
use crate::terms::{Instance, TermId, Terms, as_known};
use crate::walk::{Nesting, Rewriter, TOP, rewrite};
use crate::writer::Writer;
use base::ItemId;
use mir::{Body, BodyBuf, Function, FunctionRef, GenericArg, List, Local, Operand, Statement, Ty};

/// The contracts below assume that each id that this gives stands for its instance.
pub trait Instances {
    fn instance_id(&self, terms: &Terms<'_>, instance: Instance) -> Option<ItemId>
        requires { instance.term < count_of terms.now };
}

#[derive(Drop)]
pub struct Specialized {
    pub body: BodyBuf,
    /// The instances that it calls. Their ids are hashes, so it is right if those don't collide.
    pub calls: Table<(ItemId, TermId)>,
}

/// `None` if the function would abort for a type that is too large or too deep.
pub fn specialize<I: Instances>(
    function: &Function<'_>,
    instance: TermId,
    plan: &I,
    draft: &mut Draft<'_>,
    out: &mut Writer,
) -> Option<Specialized>
    requires instance { instance < count_of draft.old.terms }
    requires function { IsWalkable function.now }
    ensures keeps { Learns draft.old.terms draft.new.terms λ _. ⊤ }
    ensures parameters { IfSome result λ _. draft.new.parameter_count ≤ length draft.new.locals }
    ensures scoped { IfSome result λ it. IsScoped (length draft.new.locals) (body_of it.body) }
    ensures tame { IfSome result λ it. IsTame 0 (body_of it.body) }
    ensures copies {
        IfSome result λ it. (host : Host)
          → Holds host draft.new.terms draft.new.locals
          → AreInstances host it.calls
          → Fits (context_in host) draft.old.terms
            × ((callee : Callee)
                → IsInstance (context_in host) instance callee
                → IsSpecialized host
                    (function_of function.now)
                    callee.generic_args draft.new
                    (body_of it.body))
    }
    ensures items { KeepsItems draft.old.terms draft.new.terms }
    ensures calls { IfSome result λ it. AreCallsBelow (count_of draft.new.terms) it.calls }
    ensures typed { IfSome result λ it. IsTypedDraft draft.new (body_of it.body) }
{
    let parameter_count = try_u32(function.parameters.len())?;
    draft.locals.truncate(0);
    let mut renaming = Renaming::take(&mut draft.terms);
    if !renaming.enter(function, instance, &mut draft.locals) {
        renaming.give_back(&mut draft.terms);
        return None;
    }
    let returned = renaming.ty(function.result);

    let mut specializer = Specializer {
        renaming,
        calls: Table::new(),
        plan,
    };
    let body = specializer.copy(function.body.clone(), out);
    let calls = std::mem::replace(&mut specializer.calls, Table::new());
    let has_layouts = specializer.renaming.has_layouts;

    specializer.renaming.give_back(&mut draft.terms);
    draft.parameter_count = parameter_count;
    draft.result = returned;
    if has_layouts {
        Some(Specialized { body, calls })
    } else {
        None
    }
}

struct Specializer<'a, 'p, I> {
    renaming: Renaming<'a>,
    calls: Table<(ItemId, TermId)>,
    plan: &'p I,
    ghost has_calls: { AreCallsBelow (count_of renaming.terms) calls },
}

/// A derive would bound every parameter.
impl<'a, 'p, I> Drop for Specializer<'a, 'p, I> {
    fn drop(&mut self);
}

impl<'a, 'p, I: Instances> Specializer<'a, 'p, I> {
    fn copy(&mut self, body: Body<'_>, out: &mut Writer) -> BodyBuf
        requires sound { renaming_scope.IsSound self.old.renaming }
        requires names { IsScoped self.old.renaming.local_count (body_of body) }
        requires tame { IsTame 0 (body_of body) }
        requires typed { IsTyped (own_terms self.old.renaming) (body_of body) }
        ensures learns {
            Specializes
              (self.old.renaming, self.old.calls)
              (self.new.renaming, self.new.calls)
              λ w. IsCopiedIn w (body_of body) (body_of result)
        }
        ensures items { KeepsItems self.old.renaming.terms self.new.renaming.terms }
        ensures scoped {
            IsScoped
              (self.old.renaming.first_local + self.old.renaming.local_count)
              (body_of result)
        }
        ensures tame { IsTame 0 (body_of result) }
        ensures typed { IsTyped (count_of self.new.renaming.terms) (body_of result) }
    {
        let outer = out.open();
        rewrite(body, TOP, self, out);
        out.close(outer)
    }

    fn call<'b>(
        &mut self,
        target: Local,
        name: FunctionRef<'b>,
        operands: List<'b, Operand>,
        out: &mut Writer,
    )
        requires sound { renaming_scope.IsSound self.old.renaming }
        requires names {
            NamesOnly
              (below self.old.renaming.local_count)
              (Syntax.call target (function_ref_of name) (map operand_of operands))
        }
        requires typed {
            StatementIn
              (own_terms self.old.renaming)
              (Syntax.call target (function_ref_of name) (map operand_of operands))
        }
        ensures learns {
            Specializes
              (self.old.renaming, self.old.calls)
              (self.new.renaming, self.new.calls)
              λ w. Wrote out.old out.new λ written. (depth : ℕ)
                → HasInstances w
                → Begins w.site.host
                    (guest_at w.site to_caller)
                    depth
                    (λ rest.
                      Syntax.call target
                        (function_ref_of name)
                        (map operand_of operands)
                      ⨾ rest)
                    written
        }
        ensures items { KeepsItems self.old.renaming.terms self.new.renaming.terms }
        ensures steady { IsSteady renaming_scope self.old.renaming self.new.renaming }
        ensures room {
            Bounded renaming_scope self.old.renaming self.new.renaming (StaysScoped out.old out.new)
        }
        ensures tame { AddsNoExit out.old out.new }
        ensures reads { StillReads (reads_own λ it. it) self.old.renaming self.new.renaming }
        ensures typed {
            (count : ℕ)
            → count_of self.new.renaming.terms ≤ count
            → StaysTyped out.old out.new count
        }
    {
        let Some(instance) = self.renaming.callee(&name) else {
            return map_leaf(
                Statement::Call(target, name, operands),
                &mut self.renaming,
                out,
            );
        };
        let renamed = self.renaming.local(target);
        let direct = self.name(instance, &mut out.arguments);
        let mapped = map_operands(operands, &mut self.renaming, &mut out.operands);
        out.body.push(&Statement::Call(renamed, direct, mapped));
    }

    fn name<'b>(&mut self, instance: Instance, buffer: &'b mut Vec<GenericArg>) -> FunctionRef<'b>
        requires { instance.term < count_of self.old.renaming.terms }
        ensures learns {
            Specializes
              (self.old.renaming, self.old.calls)
              (self.new.renaming, self.new.calls)
              λ w. (callee : Callee)
                → HasInstances w
                → StandsFor (context_in w.site.host) instance callee
                → Reaches w.site.host (function_ref_of result) callee
        }
        ensures items { KeepsItems self.old.renaming.terms self.new.renaming.terms }
        ensures rest { StaysPut self.old.renaming self.new.renaming }
        ensures names { (count : ℕ) → CalleeNames (below count) (function_ref_of result) }
        ensures typed { CalleeIn (count_of self.new.renaming.terms) (function_ref_of result) }
    {
        if let Some(id) = self.plan.instance_id(&self.renaming.terms, instance) {
            self.calls.push((id, instance.term));
            return FunctionRef::Function(id, List::empty());
        }

        let (_, arguments) = self.renaming.terms.unpack(instance.term);
        as_known(arguments.as_slice(), buffer);
        FunctionRef::Function(instance.function, List::new(buffer.as_slice()))
    }
}

impl<'a, 'p, I: Instances> Rewriter for Specializer<'a, 'p, I> {
    ghost rewriting = {
        rewrites_by
          (specializing λ (it : Self). (it.renaming, it.calls))
          (λ w. w.site.host)
          (λ w. guest_at w.site to_caller)
          HasInstances
    };

    ghost table = { λ (it : Self). it.renaming.terms };

    ghost scoping = { scoped_by (λ (it : Self). it.renaming) renaming_scope };

    ghost reading = { reads_own λ (it : Self). it.renaming };

    ghost typing = { writes_closed λ (it : Self). it.renaming };

    fn leaf(&mut self, leaf: Statement<'_>, _nesting: Nesting, out: &mut Writer) {
        match leaf {
            Statement::Call(target, name, operands) => self.call(target, name, operands, out),
            other => map_leaf(other, &mut self.renaming, out),
        }
    }

    fn test(&mut self, test: Operand) -> Operand {
        self.renaming.operand(test)
    }

    fn storage(&mut self, pointer: Local, ty: Ty, _out: &mut Writer) -> (Local, Ty) {
        (self.renaming.local(pointer), self.renaming.ty(ty))
    }

    fn refuse(&mut self) {
        self.renaming.refuse();
    }
}
