// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Hands out functions' code, and the instances that it turns out to call.

ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.specializer.specs.Internal.Core use core_of };
ghost { from Rattle.specializer.specs.Internal.Graph use Adds, Goes };
ghost {
  from Rattle.specializer.specs.Internal.Ready use
    AreBought, HasBought, HasMeaning, IsBought, IsDue, IsReady, Serves, ServesOpen, WaitsLast
};
ghost {
  from Rattle.specializer.specs.Internal.Results use
    Becomes, CanName, DecodesFunction, Enqueues, HasPlainTemplate, IsHeld, IsIdOf, IsIndexed,
    IsNamedInstance, IsUnwrapped, Names, NamesItself, Queues, WritesFunction, WritesInstance
};
ghost {
  from Rattle.specializer.specs.Internal.View use
    Grows, HasRead, IsNamed, Keeps, OwesNoOther, code_of, is_owed, reading_of, store_of, term_of,
    waiting
};
ghost { from Rattle.specializer.specs.Lending use HasLent, LendsMore };
ghost { from Rattle.specializer.specs.Valid.Lender use IsValidLender };
ghost { from RattleDenotation.Program use Program };
ghost { from RattleLanguage.Value use Callee };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleMirOptimizer.Inlined use plain_callee };
ghost { from RattleSpecializer.Code use Name, by_instance };
ghost { from RattleSpecializer.Meaning use IsVersionCode, described };
ghost { from std.Option use some };

use crate::code::Code;
use crate::graph::{Graph, Origin, Read, Record, RecordId};
use crate::lender::Lender;
use crate::policy::exposed::{self, Exposed, Home};
use crate::policy::tags::stays_as_written;
use crate::table::{EMPTY, NONE, Span};
use crate::terms::{TermId, Terms, find_plain, mix};
use crate::pack::describe;
use crate::{Specializer, finish, graph};
use base::ItemId;
use mir::PackedFunction;

#[derive(Clone, Copy)]
pub struct Instance {
    pub id: ItemId,
    pub generic: ItemId,
    /// The function that a private copy belongs to.
    pub buyer: Option<ItemId>,
    pub(crate) record: RecordId,
}

impl Instance {
    /// No other instance of the same session has it.
    #[never_panics]
    pub fn number(&self) -> u32 {
        self.record
    }
}

#[derive(Clone, Copy)]
pub struct Origins<'a> {
    pub generic: Origin<'a>,
    pub buyer: Option<Origin<'a>>,
}

impl<'a> Specializer<'a> {
    /// `None` leaves the function as it is. The code lasts until the next function or instance.
    #[never_panics]
    pub(crate) fn function<level l>(
        &mut self,
        lender: &mut Lender<'_, 'a, '_>,
        id: ItemId,
    ) -> Option<Code>
    where
        l >= 1,
        logic l
        requires { Serves lender.old (core_of self.old) }
        ensures ready {
            (program : Program)
            → IsReady self.old program
            → HasLent lender.new program.declarations
            → IsReady self.new program
        }
        ensures keeps {
            (program : Program)
            → IsReady self.old program
            → HasLent lender.new program.declarations
            → Grows self.old self.new × OwesNoOther self.old self.new
        }
        ensures gives {
            (program : Program)
            → IsReady self.old program
            → HasLent lender.new program.declarations
            → HasRead self.new program
            → IfSome result λ code.
              IsVersionCode
                (store_of self.new)
                (reading_of self.new)
                (code_of code)
                program
                (plain_callee id)
        }
        ensures meant {
            (program : Program)
            → IsReady self.old program
            → HasLent lender.new program.declarations
            → HasRead self.new program
            → IfSome result (HasMeaning (core_of self.new) program.declarations)
        }
        ensures lends { LendsMore lender.old lender.new }
        ensures valid { IsValidLender lender.new }
    {
        write_function(self, lender, id)
    }

    /// An instance that a function so far calls.
    #[never_panics]
    pub(crate) fn next_instance<level l>(&mut self) -> Option<Instance>
    where
        l >= 1,
        logic l
        requires { IsIndexed self.old.b.terms self.old.graph }
        ensures ready { (program : Program) → IsReady self.old program → IsReady self.new program }
        ensures keeps {
            (program : Program)
            → IsReady self.old program
            → Keeps self.old self.new × ((term : ℕ) → is_owed self.new term ≡ is_owed self.old term)
        }
        ensures takes {
            (program : Program)
            → IsReady self.old program
            → MatchOption result ((waiting self.old ≡ []) × (waiting self.new ≡ [])) λ it.
              (term : ℕ) × (term_of self.new it.«record» ≡ some term)
              × (waiting self.old ≡ waiting self.new ++ [ term ])
              × ((reading_of self.new).name term ≡ some (by_instance it.id))
              × (callee : Callee) × ((reading_of self.new).callee term ≡ some callee)
              × (callee.id ≡ it.generic)
        }
    {
        let record = take_waiting(&mut self.graph)?;
        Some(Instance {
            id: instance_id(&self.b.terms, &self.graph, record),
            generic: graph::item_of(&self.b.terms, &self.graph, record),
            buyer: id_of(self.graph.owners.item(record)),
            record,
        })
    }

    #[total]
    pub(crate) fn waiting(&self) -> u32
        ensures { result ≡ length (waiting self.now) }
    {
        self.graph.queue.len()
    }

    #[total]
    pub(crate) fn explored(&self) -> u32 {
        self.graph.records.len()
    }

    /// Whether a function leads to this many callees that have been met.
    #[never_panics]
    pub(crate) fn leads_to(&self, id: ItemId, count: u32) -> bool {
        let g = &self.graph;
        let Some(node) = self.b.terms.nodes.find(find_plain(&self.b.terms, id)) else {
            return false;
        };
        let (mut is_met, mut met) = (vec![false; g.records.len() as usize], vec![node.memo]);
        let mut next = 0;
        while met.len() < count as usize
            && let Some(&caller) = met.get(next)
            && let Some(plan) = g.plans.all.find(caller)
        {
            next += 1;
            for index in plan.edges.start..plan.edges.start.saturating_add(plan.edges.len) {
                if let Some(edge) = g.edges.find(index)
                    && let Some(mark) = is_met.get_mut(edge.callee as usize)
                    && !std::mem::replace(mark, true)
                {
                    met.push(edge.callee);
                }
            }
        }
        met.len() >= count as usize
    }

    /// `None` if the code would be too large.
    #[never_panics]
    pub(crate) fn instance<level l>(
        &mut self,
        lender: &mut Lender<'_, 'a, '_>,
        instance: Instance,
    ) -> Option<Code>
    where
        l >= 1,
        logic l
        requires serves {
            (instance.«record» < length self.old.graph.records)
            × Serves lender.old (core_of self.old)
        }
        requires named { IsNamedInstance (core_of self.old) instance.«record» }
        ensures ready {
            (program : Program)
            → IsReady self.old program
            → HasLent lender.new program.declarations
            → IsReady self.new program
        }
        ensures keeps {
            (program : Program)
            → IsReady self.old program
            → HasLent lender.new program.declarations
            → Grows self.old self.new × OwesNoOther self.old self.new
        }
        ensures gives {
            (program : Program) (term : ℕ) (callee : Callee)
            → IsReady self.old program
            → HasLent lender.new program.declarations
            → HasRead self.new program
            → term_of self.old instance.«record» ≡ some term
            → (reading_of self.old).callee term ≡ some callee
            → IfSome result λ code.
              IsVersionCode (store_of self.new) (reading_of self.new) (code_of code) program callee
        }
        ensures meant {
            (program : Program)
            → IsReady self.old program
            → HasLent lender.new program.declarations
            → HasRead self.new program
            → instance.«record» < length self.old.graph.records
            → IfSome result (HasMeaning (core_of self.new) program.declarations)
        }
        ensures lends { LendsMore lender.old lender.new }
        ensures valid { IsValidLender lender.new }
    {
        write_instance(self, lender, instance.record)
    }

    /// Its generic function, and the function that a private copy belongs to.
    #[never_panics]
    pub(crate) fn origins<level l>(&self, found: Option<Instance>) -> Option<Origins<'a>>
    where
        l >= 1,
        logic l
        requires { IsHeld (core_of self.now) × IfSome found (IsDue (core_of self.now)) }
        ensures { result ≡ None → found ≡ None }
    {
        let Some(instance) = found else {
            return None;
        };
        Some(Origins {
            generic: graph::origin_of(&self.b.terms, &self.graph, instance.record),
            buyer: self.graph.owners.item(instance.record),
        })
    }

    /// The code so far relies on these.
    #[never_panics]
    pub(crate) fn read(&self) -> &[(ItemId, Read<'a>)]
        ensures { result.now ≡ self.now.graph.read }
    {
        self.graph.read.as_slice()
    }

    /// Ids are hashes, so two instances are only the same if these are.
    #[never_panics]
    pub(crate) fn describe<level l>(&mut self, instance: Instance) -> PackedFunction
    where
        l >= 1,
        logic l
        requires { (instance.«record» < length self.old.graph.records) × IsHeld (core_of self.old) }
        ensures ready { (program : Program) → IsReady self.old program → IsReady self.new program }
        ensures keeps {
            (program : Program)
            → IsReady self.old program
            → Keeps self.old self.new × OwesNoOther self.old self.new
        }
        ensures describes {
            (program : Program) (term : ℕ) (callee : Callee)
            → IsReady self.old program
            → term_of self.old instance.«record» ≡ some term
            → (reading_of self.old).callee term ≡ some callee
            → callee.id ≡ instance.generic
            → described program.declarations (function_of result) ≡ some callee
        }
        ensures same { (self.new.b.store ≡ self.old.b.store) × (self.new.graph ≡ self.old.graph) }
    {
        let term = self.graph.records.item(instance.record).instance;
        describe::description(
            &mut self.b.terms,
            &mut self.packer.writer,
            term,
            instance.generic,
            instance.buyer,
        )
    }

    /// The function that a call names, and its generic arguments. This queues an instance.
    #[never_panics]
    pub(crate) fn name_callee<level l>(&mut self, term: TermId) -> (ItemId, Span)
    where
        l >= 1,
        logic l
        requires { IsIndexed self.old.b.terms self.old.graph × CanName self.old.b.terms term }
        ensures ready { (program : Program) → IsReady self.old program → IsReady self.new program }
        ensures keeps {
            (program : Program)
            → IsReady self.old program
            → Keeps self.old self.new × OwesNoOther self.old self.new
        }
        ensures names {
            (program : Program) (callee : Callee) (name : Name)
            → IsReady self.old program
            → (reading_of self.old).callee term ≡ some callee
            → (reading_of self.old).name term ≡ some name
            → IsNamed callee name result.0 result.1.len
        }
        ensures owes {
            (program : Program) (id : ℕ)
            → IsReady self.old program
            → (callee : Callee) → (reading_of self.old).callee term ≡ some callee
            → (reading_of self.old).name term ≡ some (by_instance id)
            → is_owed self.new term ≡ true
        }
        ensures same_store { self.new.b.store ≡ self.old.b.store }
    {
        name_of(&self.b.terms, &mut self.graph, term)
    }

    /// A copy to declare, for a function so far. This drops the latest code.
    #[never_panics]
    pub(crate) fn next_exposed<level l>(
        &mut self,
        lender: &mut Lender<'_, 'a, '_>,
        home: &mut Home,
        bought: &mut Vec<Exposed>,
    ) -> Option<Exposed>
    where
        l >= 1,
        logic l
        requires serves { Serves lender.old (core_of self.old) }
        requires bought { AreBought (core_of self.old) bought.old }
        ensures ready {
            (program : Program)
            → IsReady self.old program
            → HasLent lender.new program.declarations
            → IsReady self.new program
        }
        ensures keeps {
            (program : Program)
            → IsReady self.old program
            → HasLent lender.new program.declarations
            → Grows self.old self.new × OwesNoOther self.old self.new
        }
        ensures lends { LendsMore lender.old lender.new }
        ensures valid { IsValidLender lender.new }
        ensures bought { HasBought (core_of self.new) bought.new result }
    {
        finish::drop_latest(self);
        exposed::buy(self, lender, home, bought);
        bought.pop()
    }

    /// Makes an instance the next one, even if it has been handed out before.
    #[never_panics]
    pub(crate) fn queue<level l>(&mut self, copy: Exposed)
    where
        l >= 1,
        logic l
        requires { IsHeld (core_of self.old) × IsBought (core_of self.old) copy }
        ensures ready { (program : Program) → IsReady self.old program → IsReady self.new program }
        ensures keeps {
            (program : Program)
            → IsReady self.old program
            → Keeps self.old self.new × OwesNoOther self.old self.new
        }
        ensures same_store { self.new.b.store ≡ self.old.b.store }
        ensures waits { WaitsLast (core_of self.old) (core_of self.new) copy.id }
    {
        let record = self.graph.records.item(copy.record);
        enqueue(&mut self.graph, copy.record, record);
    }
}

#[never_panics]
fn id_of(origin: Option<Origin<'_>>) -> Option<ItemId> {
    Some(origin?.id)
}

#[never_panics]
fn write_function<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: ItemId,
) -> Option<Code>
where
    l >= 1,
    logic l
    requires { Serves lender.old (core_of s.old) }
    ensures writes { WritesFunction lender.new (core_of s.old) (core_of s.new) id result }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    let record = decode_function(s, lender, id)?;
    finish::write(s, lender, record)
}

/// `None` leaves the function as it is.
#[never_panics]
pub(crate) fn decode_function<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: ItemId,
) -> Option<RecordId>
where
    l >= 1,
    logic l
    requires { Serves lender.old (core_of s.old) }
    ensures decodes { DecodesFunction lender.new (core_of s.old) (core_of s.new) id result }
    ensures is_record { IfSome result λ it. it < length s.new.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    let function = lender.function(id)?;
    if s.graph.policy.fuel == 0 || function.is_generic {
        return None;
    }

    finish::drop_latest(s);
    let term = s.b.terms.function(id);
    // Callers may inline a function that stays as written, so read it for `add_small_functions`.
    let record = graph::record_of(s, lender, term);
    if stays_as_written(lender, function) {
        return None;
    }
    if !has_plain_template(s, lender, record) {
        return None;
    }
    Some(record)
}

#[never_panics]
fn write_instance<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
) -> Option<Code>
where
    l >= 1,
    logic l
    requires serves { (id < length s.old.graph.records) × Serves lender.old (core_of s.old) }
    requires named { IsNamedInstance (core_of s.old) id }
    ensures writes { WritesInstance lender.new (core_of s.old) (core_of s.new) id result }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    finish::drop_latest(s);
    finish::write(s, lender, id)
}

/// Decodes the function, if it was too large to be decoded for a caller.
#[never_panics]
fn has_plain_template<'s, level l>(
    s: &mut Specializer<'s>,
    lender: &mut Lender<'_, 's, '_>,
    id: RecordId,
) -> bool
where
    l >= 1,
    logic l
    requires { (id < length s.old.graph.records) × ServesOpen lender.old (core_of s.old) }
    ensures goes {
        Goes lender.new s.old s.new λ _.
          Adds (core_of s.old) (core_of s.new)
          × (IsTrue result → HasPlainTemplate (core_of s.new) id)
    }
    ensures records { s.new.graph.records ≡ s.old.graph.records }
    ensures lends { LendsMore lender.old lender.new }
    ensures valid { IsValidLender lender.new }
{
    let template = graph::template_of(&s.b.terms, &s.graph, id);
    if template.code != NONE {
        return template.parameter_count == 0;
    }
    let item = graph::instance_of(&s.b.terms, &s.graph, id).payload;
    graph::read_template(s, lender, item, true);
    let template = graph::template_of(&s.b.terms, &s.graph, id);
    (template.code != NONE) & (template.parameter_count == 0)
}

#[never_panics]
pub(crate) fn name_of<level l>(terms: &Terms<'_>, g: &mut Graph<'_>, term: TermId) -> (ItemId, Span)
where
    l >= 1,
    logic l
    requires { IsIndexed terms.now g.old × CanName terms.now term }
    ensures { Names terms.now g.old g.new term result.0 result.1 }
{
    let id = terms.look(term).memo;
    let record = g.records.item(id);
    if !(record.is_copied & record.is_explored) {
        return name_itself(terms, term);
    }
    let name = instance_id(terms, g, id);
    wait_for(g, id, record);
    (name, EMPTY)
}

/// Only a callee has such a name.
#[never_panics]
fn name_itself(terms: &Terms<'_>, term: TermId) -> (ItemId, Span)
    requires { CanName terms.now term }
    ensures { NamesItself terms.now term result.0 result.1 }
{
    let function = terms.look(unwrapped(terms, term));
    (terms.items.item(function.payload), function.arguments)
}

#[never_panics]
fn unwrapped(terms: &Terms<'_>, term: TermId) -> TermId
    requires { CanName terms.now term }
    ensures { IsUnwrapped terms.now term result }
{
    let node = terms.look(term);
    if node.kind.is_wrapper() {
        return terms.arguments.item(node.arguments.start);
    }
    term
}

#[never_panics]
fn take_waiting(g: &mut Graph<'_>) -> Option<RecordId>
    ensures takes {
        MatchOption result
          ((g.old.queue ≡ []) × (g.new.queue ≡ []))
          λ last. g.old.queue ≡ g.new.queue ++ [ last ]
    }
    ensures is { Becomes g.old g.new λ it. record it { queue = g.new.queue } }
    ensures is_record { IfSome result λ it. it < length g.new.records }
    ensures indexed { (terms : _) → IsIndexed terms g.old → IsIndexed terms g.new }
{
    g.queue.pop()
}

#[never_panics]
fn wait_for(g: &mut Graph<'_>, id: RecordId, record: Record)
    requires { id < length g.old.records }
    ensures queues { Queues g.old g.new id «record» }
    ensures count { length g.new.records ≡ length g.old.records }
{
    if !record.is_queued {
        enqueue(g, id, record);
    }
}

#[never_panics]
fn enqueue(g: &mut Graph<'_>, id: RecordId, record: Record)
    requires { id < length g.old.records }
    ensures queues { Enqueues g.old g.new id «record» }
    ensures count { length g.new.records ≡ length g.old.records }
{
    let queued = Record {
        is_queued: true,
        ..record
    };
    g.records.put(id, queued);
    g.queue.push(id);
}

#[never_panics]
pub(crate) fn instance_id(terms: &Terms<'_>, g: &Graph<'_>, id: RecordId) -> ItemId
    requires { (id < length g.now.records) × IsIndexed terms.now g.now }
    ensures { IsIdOf terms.now g.now id result }
{
    ItemId::from_bits(mix(
        g.crate_id.to_bits(),
        terms.look(g.records.item(id).term).hash,
    ))
}
