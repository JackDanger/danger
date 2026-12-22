// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lays types out, as `Layout.antt` does. `depth` is how deeply a type may nest.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.layout.specs.Handles use Meaning, value_of };
ghost {
  from Rattle.layout.specs.Internal.Laying use Follows, IsAdmitted, LaysOut, WorksOut, laying, seen
};
ghost { from Rattle.layout.specs.Internal.Lookups use size_for };
ghost {
  from Rattle.layout.specs.Internal.Memos use
    HasLayout, IsMeant, IsRight, IsValid, IsWithin, Measures, TableStep, behind
};
ghost { from Rattle.layout.specs.Internal.Nodes use first_node };
ghost { from Rattle.layout.specs.Internal.Opening use Begins, HasPlace, IsShallow, Resumes };
ghost { from Rattle.layout.specs.Internal.Owning use IsScalarOrKept, Tends };
ghost { from Rattle.layout.specs.Internal.Places use KeepPlaces };
ghost { from Rattle.layout.specs.Internal.Ranges use IsAt, IsList, Knows };
ghost { use Rattle.layout.specs.Internal.Steps as steps };
ghost { from Rattle.layout.specs.Internal.Steps use Allows, IsAcyclic, first_unknowns };
ghost { from Rattle.layout.types use concrete-Node as Node };
ghost { from Rattle.mir.specs.Items use type_definition_of };
ghost { from Rattle.stack.specs.Machine use borrowed, lifted };
ghost { from RattleLanguage.Types use instance_of, to_args };
ghost { from RattleLemmas.Results use IfOk, OnOk };
ghost { from RattleUsable.Conditions use Each };
ghost { from std.Option use some };

use crate::concrete::{Arguments, Concrete, Node};
use crate::error::Error;
use crate::evaluate::instantiate;
use crate::held::Held;
use crate::interner::Interner;
use crate::item::{Item, Stop};
use crate::kept::Kept;
use crate::lookup::{Lookup, max_type_depth};
use crate::memo::{Contents, Entry, Measured};
use crate::spares::Spares;
use crate::waiting::{Holder, Instance, Open, Progress};
use base::ItemId;
use mir::{TermIndex, TypeDefinition};
use stack::{Machine, Step, run};

#[derive(Drop)]
pub(crate) struct Table<'a> {
    pub(crate) nodes: Interner,
    pub(crate) kept: Kept<'a>,
    pub(crate) spares: Spares,
    pub(crate) budget: Budget,
    pub(crate) held: Held,
    /// The last unknown whose layout was needed.
    pub(crate) unknown: Option<TermIndex>,
}

impl<'a> Table<'a> {
    /// Has room for about this many terms.
    pub(crate) fn with_capacity(terms: usize) -> Self
        ensures nodes { result.nodes ≡ [] }
        ensures entries { result.kept.memo.entries ≡ [] }
        ensures valid {
            (m : Meaning) → IsValid behind m result.kept.memo.entries result.kept.shared
        }
    {
        Table {
            nodes: Interner::with_capacity(terms.saturating_mul(3)),
            kept: Kept::with_capacity(terms),
            spares: Spares::new(),
            budget: Budget::new(),
            held: Held::new(),
            unknown: None,
        }
    }

    pub(crate) fn clear(&mut self)
        ensures { (m : Meaning) → IsValid behind m self.new.kept.memo.entries self.new.kept.shared }
    {
        self.budget = Budget::new();
        self.nodes.clear();
        self.kept.clear(&mut self.spares);
        self.held.clear();
    }

    /// Lets the type nest as deeply as the program's limits allow.
    #[inline]
    #[partial]
    pub(crate) fn lay_out_fully<S: Lookup<'a>>(
        &mut self,
        items: &mut S,
        ty: Concrete,
    ) -> Result<Measured, Error>
        requires { Knows self.old.nodes ty }
        ensures step {
            TableStep S-Lookup.source behind items.old items.new self.old self.new
              λ m. Measures m.program (suc m.program.limits.max_type_depth) (value_of m ty) result
        }
        ensures tends {
            IsMeant S-Lookup.source behind items.new self.old self.new → Tends S-Lookup.shares self.old self.new
        }
        ensures places { KeepPlaces self.old.kept.shared self.new.kept.shared }
        ensures kept { OnOk result (IsScalarOrKept self.new.kept.memo ty) }
        ensures size { IfOk result λ it. size_for self.new.kept.memo ty ≡ Some it.layout.size }
    {
        let max_depth = max_type_depth(items);
        self.lay_out(items, ty, max_depth as u64 + 1)
    }

    #[inline]
    #[partial]
    fn lay_out<S: Lookup<'a>>(
        &mut self,
        items: &mut S,
        ty: Concrete,
        depth: u64,
    ) -> Result<Measured, Error>
        requires shallow { Allows S-Lookup.source items.old depth }
        requires known { Knows self.old.nodes ty }
        ensures {
            LaysOut S-Lookup.source S-Lookup.shares
              (seen items.old self.old)
              ty depth
              (seen items.new self.new)
              result
        }
    {
        if let Some(known) = self.kept.memo().recall(ty, depth) {
            return known;
        }
        run(&mut Laying { table: self, items }, Wanted { ty, depth })
    }

    /// Here and below, `depth` is for the type's fields.
    #[inline(always)]
    #[partial]
    fn work_out<S: Lookup<'a>>(
        &mut self,
        items: &mut S,
        ty: Concrete,
        depth: u64,
    ) -> Result<Progress<'a>, Error>
        requires shallow { Allows S-Lookup.source items.old (suc depth) }
        requires known { Knows self.old.nodes ty }
        requires node { first_node ≤ ty.index }
        ensures {
            WorksOut S-Lookup.source S-Lookup.shares
              (λ _. ⊤)
              (seen items.old self.old)
              ty depth
              (seen items.new self.new)
              result
        }
    {
        if !self.budget.spend(items.limits().max_held_types()) {
            return Err(Error::TooComplex);
        }
        match self.nodes.get(ty.index) {
            Node::Array(element, count) => self.hold(ty, depth, element, Holder::Array(count)),
            Node::Simd(lane, count) => {
                self.nodes.check_vector(lane, count)?;
                self.hold(ty, depth, lane, Holder::Simd(count))
            }
            Node::MaybeUninit(inner) => self.hold(ty, depth, inner, Holder::MaybeUninit),
            Node::Instance(arguments, id) => self.instance(items, ty, id, arguments, depth),
            Node::Const(_) => Err(Error::Malformed),
            Node::Witness(..) => Err(Error::Malformed),
            Node::Unknown(index) => {
                self.unknown = Some(index);
                Err(Error::Open)
            }
            Node::Argument(..) => Err(Error::Open),
        }
    }

    /// Waits only if the held type's layout takes work to find.
    #[inline(always)]
    #[partial]
    fn hold(
        &mut self,
        ty: Concrete,
        depth: u64,
        held: Concrete,
        holder: Holder<'a>,
    ) -> Result<Progress<'a>, Error>
        requires { IsShallow (record { ty = ty; depth = depth; held = held; holder = holder }) }
        ensures begins {
            Begins self.old.kept.memo
              (record { ty = ty; depth = depth; held = held; holder = holder })
              result
        }
        ensures nodes { self.new.nodes ≡ self.old.nodes }
        ensures kept { self.new.kept ≡ self.old.kept }
    {
        let waiting = Open {
            ty,
            depth,
            held,
            holder,
        };
        match self.kept.memo().recall(held, depth) {
            Some(known) => self.resume(waiting, known),
            None => Ok(Progress::Waits(waiting)),
        }
    }

    #[inline(always)]
    #[partial]
    fn instance<S: Lookup<'a>>(
        &mut self,
        items: &mut S,
        ty: Concrete,
        id: ItemId,
        arguments: Arguments,
        depth: u64,
    ) -> Result<Progress<'a>, Error>
        requires shallow { Allows S-Lookup.source items.old (suc depth) }
        requires list { IsList self.old.nodes arguments }
        requires at { IsAt self.old.nodes ty.index (Node.Instance arguments id) }
        ensures {
            WorksOut S-Lookup.source S-Lookup.shares
              (λ _. ⊤)
              (seen items.old self.old)
              ty depth
              (seen items.new self.new)
              result
        }
    {
        let Some(found) = items.get(id) else {
            return Err(Error::Missing(id));
        };

        let count = self.nodes.count(arguments);
        if let Some(measured) = found.shared_layout(count, depth) {
            let place = self.kept.borrow(found);
            return Ok(Progress::Made(Entry {
                ty,
                measured,
                contents: Contents::Shared(id, place),
            }));
        }

        if let Some(stop) = found.stop
            && let Some(unknown) = self.nodes.unknown_at(arguments, count, stop)
        {
            let most = items.limits().max_held_types();
            self.budget.skip(stop.before, most);
            if self.budget.spend_levels(stop.levels, depth, most) {
                self.unknown = Some(unknown);
            }
            return Err(Error::Open);
        }

        let definition = found.as_type()?;
        self.defined(items, ty, definition, arguments, depth)
    }

    #[inline(always)]
    #[partial]
    fn defined<'b, S: Lookup<'a>>(
        &mut self,
        items: &mut S,
        ty: Concrete,
        definition: TypeDefinition<'b>,
        arguments: Arguments,
        depth: u64,
    ) -> Result<Progress<'b>, Error>
        requires shallow { Allows S-Lookup.source items.old (suc depth) }
        requires list { IsList self.old.nodes arguments }
        requires node { first_node ≤ ty.index }
        ensures {
            (id : ℕ)
            → IsAt self.old.nodes ty.index (Node.Instance arguments id)
            → WorksOut S-Lookup.source S-Lookup.shares
                (λ m. m.program.types id ≡ some (type_definition_of definition))
                (seen items.old self.old)
                ty depth
                (seen items.new self.new)
                result
        }
    {
        let spare = self.spares.take_environment();
        let arguments = self.nodes.unpack(arguments, spare);
        let environment = instantiate(items, &mut self.nodes, &definition.generics, arguments)?;
        Instance::start(
            ty,
            depth,
            definition,
            environment,
            self.kept.memo(),
            &mut self.spares,
        )
    }

    #[inline(always)]
    #[partial]
    fn resume<'b>(
        &mut self,
        waiting: Open<'b>,
        outcome: Result<Measured, Error>,
    ) -> Result<Progress<'b>, Error>
        requires shallow { IsShallow waiting }
        requires within { IfOk outcome (IsWithin waiting.depth waiting.held) }
        ensures resumes { Resumes self.old.kept.memo waiting outcome result }
        ensures nodes { self.new.nodes ≡ self.old.nodes }
        ensures kept { self.new.kept ≡ self.old.kept }
    {
        waiting.resume(outcome, self.kept.memo(), &mut self.spares)
    }

    /// Refuses a type that is only within the budget because others were laid out first.
    #[inline(always)]
    #[partial]
    fn admit<'b>(
        &mut self,
        progress: Result<Progress<'b>, Error>,
        most: u32,
    ) -> Result<Progress<'b>, Error>
        ensures admits { IsAdmitted progress result }
        ensures nodes { self.new.nodes ≡ self.old.nodes }
        ensures kept { self.new.kept ≡ self.old.kept }
    {
        let Ok(Progress::Made(entry)) = &progress else {
            return progress;
        };
        let count = self.held.count(entry, self.kept.memo(), &self.nodes, most);
        self.budget.has_run_out |= count >= most;
        if count > most {
            return Err(Error::TooComplex);
        }
        progress
    }

    /// Lays out a type at unknown arguments.
    #[partial]
    pub(crate) fn lay_out_generic<S: Lookup<'a>>(
        &mut self,
        items: &mut S,
        id: ItemId,
        definition: TypeDefinition<'_>,
    ) -> Result<(Concrete, Measured), Error>
        ensures acyclic { OnOk result (IsAcyclic self.new.nodes) }
        ensures root {
            steps.Step S-Lookup.source items.old items.new self.old.nodes self.new.nodes λ m.
              IsValid behind m self.old.kept.memo.entries self.old.kept.shared
              → m.program.types id ≡ some (type_definition_of definition)
              → IfOk result λ root.
                Each (IsRight m) self.new.kept.memo.entries
                × HasLayout m.program (value_of m root.0) root.1
                × (value_of m root.0
                    ≡ instance_of id
                        (to_args (first_unknowns m definition.generics.parameter_count)))
        }
    {
        let arguments = self.nodes.unknowns(definition.generics.parameter_count);
        let ty = self.nodes.handle(Node::Instance(arguments, id));
        let max_depth = max_type_depth(items);
        let mut progress = self.defined(items, ty, definition, arguments, max_depth as u64)?;
        loop {
            match progress {
                Progress::Waits(waiting) => {
                    let (held, depth) = (waiting.held, waiting.depth);
                    let outcome = self.lay_out(items, held, depth);
                    progress = self.resume(waiting, outcome)?;
                }
                Progress::Made(entry) => {
                    let measured = entry.measured;
                    self.kept.insert(entry);
                    self.nodes.note_acyclic();
                    return Ok((ty, measured));
                }
            }
        }
    }

    /// Where `lay_out_generic` stopped, if it failed on a new table.
    pub(crate) fn stop(&self, parameter_count: u32) -> Option<Stop> {
        let laid_out = self
            .budget
            .skipped
            .saturating_add(self.kept.memo().len() as u64);
        let before = laid_out.min(self.budget.spent as u64) as u32;
        Some(Stop {
            parameter: self.unknown?,
            parameter_count,
            levels: self.budget.spent - before,
            before,
        })
    }
}

/// A type whose layout takes work to find.
#[derive(Clone, Copy)]
struct Wanted {
    ty: Concrete,
    depth: u64,
}

/// Lays out a type, and first those that it holds.
struct Laying<'s, 'a, S> {
    table: &'s mut Table<'a>,
    items: &'s mut S,
}

/// A derive would bound every parameter.
impl<'s, 'a, level m, S> Drop<m> for Laying<'s, 'a, S> {
    ghost dropped = { λ it. Lift {0, m} ((it.table.new ≡ it.table.old) × (it.items.new ≡ it.items.old)) };

    fn drop(&mut self);
}

impl<'s, 'a, S: Lookup<'a>> Machine<Wanted> for Laying<'s, 'a, S> {
    type Frame = Open<'a>;

    type Value = Result<Measured, Error>;

    ghost contract = {
        borrowed {Names = _ × _}
          (λ it. seen it.items.old it.table.old)
          (λ it. (it.items.new, it.table.new))
          (lifted (laying S-Lookup.source S-Lookup.shares))
    };

    #[inline(always)]
    #[partial]
    fn start(&mut self, task: Wanted) -> Step<Wanted, Open<'a>, Result<Measured, Error>> {
        let progress = self.table.work_out(self.items, task.ty, task.depth - 1);
        let most = self.items.limits().max_held_types();
        let admitted = self.table.admit(progress, most);
        follow(&mut self.table.kept, admitted)
    }

    #[inline(always)]
    #[partial]
    fn resume(
        &mut self,
        frame: Open<'a>,
        value: Result<Measured, Error>,
    ) -> Step<Wanted, Open<'a>, Result<Measured, Error>> {
        let progress = self.table.resume(frame, value);
        let most = self.items.limits().max_held_types();
        let admitted = self.table.admit(progress, most);
        follow(&mut self.table.kept, admitted)
    }
}

#[inline(always)]
fn follow<'a>(
    kept: &mut Kept<'a>,
    progress: Result<Progress<'a>, Error>,
) -> Step<Wanted, Open<'a>, Result<Measured, Error>>
    requires { IfOk progress (HasPlace (length kept.old.shared)) }
    ensures { Follows kept.old progress kept.new result }
{
    match progress {
        Ok(Progress::Waits(waiting)) => {
            let held = Wanted {
                ty: waiting.held,
                depth: waiting.depth,
            };
            Step::Call(held, waiting)
        }
        Ok(Progress::Made(entry)) => {
            let measured = entry.measured;
            kept.insert(entry);
            Step::Done(Ok(measured))
        }
        Err(error) => Step::Done(Err(error)),
    }
}

/// Counts the types that are laid out for the one that was asked for.
#[derive(Clone, Copy)]
pub(crate) struct Budget {
    spent: u32,
    /// For any type so far.
    pub(crate) has_run_out: bool,
    /// The types that were paid for but not laid out, for any type so far.
    pub(crate) skipped: u64,
}

impl Budget {
    pub(crate) fn new() -> Self {
        Budget {
            spent: 0,
            has_run_out: false,
            skipped: 0,
        }
    }

    /// For the next type that is asked for.
    pub(crate) fn refill(&mut self) {
        self.spent = 0;
    }

    #[inline]
    fn spend(&mut self, most: u32) -> bool {
        if self.spent >= most {
            return false;
        }
        self.spent += 1;
        self.has_run_out |= self.spent == most;
        true
    }

    /// Spends what laying out this many types would, if none of them were known.
    fn skip(&mut self, count: u32, most: u32) {
        self.skipped = self.skipped.saturating_add(count as u64);
        self.spent += count.min(most.saturating_sub(self.spent));
    }

    /// Spends what laying out this many nested types would. False if depth or budget ends it early.
    fn spend_levels(&mut self, levels: u32, depth: u64, most: u32) -> bool {
        let within = depth.min(levels as u64) as u32;
        let spent = within.min(most.saturating_sub(self.spent));
        self.spent += spent;
        self.has_run_out |= self.spent == most;
        spent == levels
    }
}
