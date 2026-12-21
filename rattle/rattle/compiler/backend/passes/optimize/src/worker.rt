// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs the passes on one function.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir_optimizer.specs.Copies use context_in };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsScoped, below };
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use IsWalkable };
ghost {
  from Rattle.mir_optimizer.specs.Terms use
    AreCallsBelow, AreLaidOut, Fits, HasContext, IsClosed, KeepsItems, Learns, count_of
};
ghost {
  from Rattle.mir_optimizer.specs.Waves.Working use
    Advances, Derives, IsDraft, IsReady, Optimizes, nothing
};
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleMirOptimizer.Copying use Host, Starts };

use crate::draft::Draft;
use crate::heuristics::{Advisor, Readings, spare_types};
use crate::passes::control::control;
use crate::passes::devirtualize::devirtualize;
use crate::passes::finish::Finisher;
use crate::passes::inline::{Callees, inline};
use crate::passes::pick::{pick, wanted};
use crate::passes::promote::promote;
use crate::passes::propagate::propagate;
use crate::passes::separate::separate;
use crate::passes::specialize::{Specialized, specialize};
use crate::passes::split::split;
use crate::passes::sweep::{Contents, sweep};
use crate::table::Table;
use crate::terms::TermId;
use crate::writer::Writer;
use base::ItemId;
use mir::{BodyBuf, Function, PackedFunction, Ty};
use mir_library::Declarations;
use std::mem::swap;

#[derive(Clone, Copy)]
enum Pass {
    Separate,
    Propagate,
    Sweep,
    /// It looks only in a first round.
    Pick(bool),
    Promote,
    Split,
    Thread,
    Tidy,
    Devirtualize,
}

#[derive(Drop)]
pub struct Optimized {
    pub function: PackedFunction,
    /// The instances that it calls or has inlined, each with the id that stands for it.
    pub calls: Table<(ItemId, TermId)>,
}

/// What one thread reuses from one function to the next. No output depends on what it did before.
#[derive(Drop)]
pub struct Worker<'a> {
    pub draft: Draft<'a>,
    out: Writer,
    body: BodyBuf,
    finisher: Finisher<'a>,
    /// The last function has calls that specializing it again would resolve.
    pub has_new_calls: bool,
    /// A load at an index has become a switch since this was cleared.
    pub has_picked: bool,
    /// A pass has moved code after the address that it reads through.
    has_lent: bool,
    /// The last rounds ended with work left.
    ran_out: bool,
    /// Whether the last cleaning wrote out a loop's turns.
    has_turned: bool,
    /// As of the last sweep.
    contents: Contents,
    readings: Readings,
}

/// The rounds that it may then take to promote storage, and to thread what that shows.
const MORE_ROUNDS: u32 = 4;

impl<'a> Worker<'a> {
    pub fn new(declarations: &'a Declarations) -> Self
        ensures { result.draft.terms.0 ≡ declarations.now.items }
    {
        let draft = Draft::new(declarations);
        let finisher = Finisher::new(&draft);
        Worker {
            draft,
            out: Writer::new(),
            body: BodyBuf::new(),
            finisher,
            has_new_calls: false,
            has_picked: false,
            has_lent: false,
            ran_out: false,
            has_turned: false,
            contents: Contents::ANY,
            readings: Readings::new(),
        }
    }

    /// The nodes that had no result when they were asked for, since the last time.
    pub fn take_unseen(&mut self) -> Vec<u32>
        ensures { self.new.draft ≡ self.old.draft }
    {
        std::mem::take(&mut self.readings.unseen)
    }

    /// `None` if the function can't be specialized, or is refused.
    pub fn optimize<C: Callees>(
        &mut self,
        function: &Function<'_>,
        instance: TermId,
        advisor: &mut Advisor<'_, '_>,
        callees: &C,
    ) -> Option<Optimized>
        requires instance { instance < count_of self.old.draft.terms }
        requires function { IsWalkable function.now }
        ensures keeps { Learns self.old.draft.terms self.new.draft.terms λ _. ⊤ }
        ensures walkable { IfSome result λ it. IsWalkable it.function }
        ensures optimizes {
            IfSome result λ it.
              HasContext self.new.draft.terms
              × Optimizes
                  (C-Callees.offers callees.now)
                  self.old.draft.terms self.new.draft.terms
                  (function_of function.now)
                  instance
                  (function_of it.function)
                  it.calls
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
        ensures calls { IfSome result λ it. AreCallsBelow (count_of self.new.draft.terms) it.calls }
    {
        let plan = advisor.plan();
        let Some(first) = specialize(function, instance, plan, &mut self.draft, &mut self.out)
        else {
            return None;
        };
        let Specialized { body, calls } = first;
        self.body = body;

        let last = self.improve(advisor, callees);
        if !self.draft.terms.accepts() {
            return None;
        }
        Some(Optimized {
            function: last,
            calls,
        })
    }

    /// Whether the advisor would inline a call of this optimized function.
    pub fn has_offers(&mut self, function: &Function<'_>, advisor: &mut Advisor<'_, '_>) -> bool
        requires { IsWalkable function.now }
        ensures { self.new.draft ≡ self.old.draft }
    {
        let count = function.parameters.len() as u128 + function.variables.len() as u128;
        if count > u32::MAX as u128 {
            return false;
        }
        swap(&mut advisor.readings, &mut self.readings);
        let has_offers = advisor.survey(function.body.clone(), count as u32);
        swap(&mut advisor.readings, &mut self.readings);
        has_offers
    }

    fn improve<C: Callees>(&mut self, advisor: &mut Advisor<'_, '_>, callees: &C) -> PackedFunction
        requires { IsReady self.old.draft self.old.body }
        ensures walkable { IsWalkable result }
        ensures learns {
            (host : Host)
            → let c = context_in host in
              Fits c self.new.draft.terms
              → Fits c self.old.draft.terms
                × (IsClosed c
                    → AreLaidOut c (self.old.draft.result ∷ self.old.draft.locals)
                    → (first : Syntax.Function) × IsDraft first self.old.draft
                        (body_of self.old.body)
                      × Starts c.declarations first [] c.environment
                      × Derives (C-Callees.offers callees.now) c.declarations first (function_of result))
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        self.contents = Contents::ANY;
        self.run(Pass::Separate, advisor);
        self.expand(advisor, callees, true);
        self.expand(advisor, callees, false);
        self.has_new_calls = self.run(Pass::Devirtualize, advisor);
        let wanted = self.spares();
        self.finisher.finish(self.body.as_body(), &wanted, &mut self.draft, &mut self.out)
    }

    fn spares(&self) -> Vec<TermId>
        requires { IsReady self.now.draft self.now.body }
        ensures { All (below (count_of self.now.draft.terms)) result }
    {
        if self.contents.uses_storage {
            let parameters = self.draft.parameter_count;
            let variables = self.draft.locals.len() - parameters;
            spare_types(self.body.as_body(), parameters as usize, variables as usize)
        } else {
            Vec::new()
        }
    }

    /// The second time sees the calls that the first brought in, with their arguments simplified.
    fn expand<C: Callees>(&mut self, advisor: &mut Advisor<'_, '_>, callees: &C, is_first: bool)
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances
              (C-Callees.offers callees.now)
              (self.old.draft, self.old.body)
              (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        let has_work = self.inline(advisor, callees) | is_first;
        if !has_work {
            return;
        }
        self.simplify(advisor);
    }

    /// Says whether it left the passes some work.
    fn inline<C: Callees>(&mut self, advisor: &mut Advisor<'_, '_>, callees: &C) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances
              (C-Callees.offers callees.now)
              (self.old.draft, self.old.body)
              (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        if !wants_inlining(
            advisor,
            &self.body,
            self.draft.locals.len(),
            &mut self.readings,
        ) {
            return false;
        }
        let outer = self.out.open();
        inline(
            self.body.as_body(),
            advisor,
            callees,
            &mut self.draft,
            &mut self.out,
        );
        keep(&mut self.body, outer, &mut self.out);
        advisor.has_news()
    }

    fn simplify(&mut self, advisor: &mut Advisor<'_, '_>)
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        self.has_lent = false;
        let rounds = advisor.plan().budget().rounds;
        self.settle(advisor, rounds);
        if !self.goes_on(advisor) {
            return;
        }
        self.settle(advisor, MORE_ROUNDS);
    }

    /// Whether the rounds ran out just before storage could leave memory.
    fn goes_on(&mut self, advisor: &mut Advisor<'_, '_>) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        if self.has_lent | !self.ran_out {
            return self.has_lent;
        }
        self.follow_loans(advisor);
        self.run(Pass::Promote, advisor)
    }

    /// Tidying may have brought an address to the load that reads through it, as after a `peek`.
    fn follow_loans(&mut self, advisor: &mut Advisor<'_, '_>)
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        if !self.contents.lends_tested {
            return;
        }
        self.clean(advisor);
    }

    fn settle(&mut self, advisor: &mut Advisor<'_, '_>, rounds: u32)
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        self.ran_out = false;
        self.clean(advisor);
        for round in 0..rounds {
            if !self.restructure(round == 0, advisor) {
                return;
            }
            self.clean(advisor);
        }
        self.ran_out = true;
        self.run(Pass::Tidy, advisor);
    }

    fn clean(&mut self, advisor: &mut Advisor<'_, '_>)
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        let has_turned = self.run(Pass::Propagate, advisor);
        self.run(Pass::Sweep, advisor);
        let has_more = self.separate_turns(has_turned, advisor);
        self.separate_turns(has_more, advisor);
        self.has_turned = has_turned;
    }

    /// The turns of a loop that were written out share their locals, which hides what each holds.
    /// Says whether a loop inside them has now been written out too.
    fn separate_turns(&mut self, has_turned: bool, advisor: &mut Advisor<'_, '_>) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        if !has_turned {
            return false;
        }
        self.run(Pass::Separate, advisor);
        let has_more = self.run(Pass::Propagate, advisor);
        self.run(Pass::Sweep, advisor);
        has_more
    }

    /// Says whether propagating again may help.
    fn restructure(&mut self, is_first: bool, advisor: &mut Advisor<'_, '_>) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        let has_picked = self.run(Pass::Pick(is_first), advisor);
        let has_promoted = self.run(Pass::Promote, advisor);
        advisor.note_promoted(has_promoted);
        let has_split = self.split_nested(advisor);
        if has_picked {
            self.straighten(advisor);
            return true;
        }
        let has_changed = has_promoted | has_split;
        if has_changed {
            return true;
        }
        // Without the blocks of those turns, the loop around them may be written out too.
        self.run(Pass::Thread, advisor) | self.has_turned
    }

    /// A loop's turns are written out only once its test leads straight to its exit.
    fn straighten(&mut self, advisor: &mut Advisor<'_, '_>)
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        self.clean(advisor);
        self.run(Pass::Thread, advisor);
        self.clean(advisor);
        self.run(Pass::Thread, advisor);
    }

    /// A split can make a new aggregate to split, so this needs a bound.
    fn split_nested(&mut self, advisor: &mut Advisor<'_, '_>) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        let most = advisor.plan().budget().split_depth;
        for depth in 0..most {
            if !self.run(Pass::Split, advisor) {
                return depth > 0;
            }
        }
        most > 0
    }

    fn may_run(&self, pass: Pass, advisor: &mut Advisor<'_, '_>) -> bool {
        let is_wanted = match pass {
            Pass::Separate => advisor.may_separate(),
            Pass::Pick(_) => advisor.may_pick(),
            _ => true,
        };
        is_wanted && advisor.allows_pass() && self.draft.terms.accepts() && self.has_work(pass)
    }

    fn has_work(&self, pass: Pass) -> bool {
        match pass {
            Pass::Pick(_) => self.contents.has_index,
            Pass::Promote => self.contents.uses_storage,
            Pass::Split => self.contents.has_parts,
            Pass::Thread | Pass::Tidy => self.contents.has_control,
            Pass::Devirtualize => self.contents.has_late_call,
            _ => true,
        }
    }

    /// Once the fuel has run out, or after a refusal, this does nothing and gives `false`.
    fn run(&mut self, pass: Pass, advisor: &mut Advisor<'_, '_>) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        if !self.may_run(pass, advisor) {
            return false;
        }
        match pass {
            Pass::Separate => self.separate(),
            Pass::Propagate => self.propagate(),
            Pass::Sweep => self.sweep(),
            Pass::Pick(is_first) => self.pick(is_first),
            Pass::Promote => self.promote(advisor.may_pick()),
            Pass::Split => self.split(advisor),
            Pass::Thread => self.control(true),
            Pass::Tidy => self.control(false),
            Pass::Devirtualize => self.devirtualize(),
        }
    }

    fn separate(&mut self) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        let outer = self.out.open();
        separate(self.body.as_body(), &mut self.draft, &mut self.out);
        keep(&mut self.body, outer, &mut self.out);
        true
    }

    fn propagate(&mut self) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        let outer = self.out.open();
        let has_turned = propagate(self.body.as_body(), &mut self.draft, &mut self.out);
        keep(&mut self.body, outer, &mut self.out);
        has_turned
    }

    fn sweep(&mut self) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        let outer = self.out.open();
        self.contents = sweep(self.body.as_body(), &mut self.draft, &mut self.out);
        keep(&mut self.body, outer, &mut self.out);
        true
    }

    fn pick(&mut self, is_first: bool) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        if !is_first {
            return false;
        }
        let storages = wanted(self.body.as_body());
        if storages.is_empty() {
            return false;
        }
        self.has_picked = true;
        let outer = self.out.open();
        pick(
            self.body.as_body(),
            storages,
            &mut self.draft,
            &mut self.out,
        );
        keep(&mut self.body, outer, &mut self.out);
        true
    }

    fn promote(&mut self, may_pick: bool) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        let outer = self.out.open();
        if !promote(
            self.body.as_body(),
            &mut self.draft,
            &mut self.out,
            may_pick,
        ) {
            self.out.discard(outer);
            return false;
        }
        keep(&mut self.body, outer, &mut self.out);
        self.contents = Contents::ANY;
        true
    }

    fn split(&mut self, advisor: &mut Advisor<'_, '_>) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        let count = self.draft.locals.len();
        let outer = self.out.open();
        if !split(
            self.body.as_body(),
            advisor.most_split_bytes(),
            advisor.most_split_locals(count),
            &mut self.draft,
            &mut self.out,
        ) {
            self.out.discard(outer);
            return false;
        }
        keep(&mut self.body, outer, &mut self.out);
        advisor.charge_split(count, self.draft.locals.len());
        self.contents.has_parts = has_aggregate(&self.draft.locals, count);
        true
    }

    fn devirtualize(&mut self) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        let (parameters, locals) = (self.draft.parameter_count, self.draft.locals.len());
        let found = devirtualize(
            self.body.as_body(),
            parameters,
            locals,
            &mut self.draft.terms,
        );
        let Some(direct) = found else {
            return false;
        };
        self.body = direct;
        true
    }

    fn control(&mut self, threads: bool) -> bool
        requires { IsReady self.old.draft self.old.body }
        ensures ready { IsReady self.new.draft self.new.body }
        ensures learns {
            Advances nothing (self.old.draft, self.old.body) (self.new.draft, self.new.body)
        }
        ensures items { KeepsItems self.old.draft.terms self.new.draft.terms }
    {
        let outer = self.out.open();
        let is_promising = control(
            self.body.as_body(),
            threads,
            self.draft.result,
            self.draft.locals.len(),
            &mut self.out,
            &mut self.has_lent,
        );
        keep(&mut self.body, outer, &mut self.out);
        is_promising
    }
}

fn wants_inlining(
    advisor: &mut Advisor<'_, '_>,
    body: &BodyBuf,
    locals: u32,
    readings: &mut Readings,
) -> bool
    requires { IsScoped locals (body_of body.now) }
{
    swap(&mut advisor.readings, readings);
    let has_offers = advisor.survey(body.as_body(), locals);
    swap(&mut advisor.readings, readings);
    has_offers && advisor.allows_pass()
}

/// Among the locals from `first` on.
fn has_aggregate(locals: &Table<Ty>, first: u32) -> bool {
    for local in first..locals.len() {
        if matches!(locals.item(local), Ty::Term(_)) {
            return true;
        }
    }
    false
}

/// Closes what a pass has written, which takes the body's place.
fn keep(body: &mut BodyBuf, outer: BodyBuf, out: &mut Writer)
    ensures { body_of body.new ≡ body_of out.old.body }
{
    let old = std::mem::replace(body, out.close(outer));
    hooks::rewritten(&old, &*body);
    out.recycle(old);
}
