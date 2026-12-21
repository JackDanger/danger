// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keeps a variable in locals if its address is used only to load and store whole fields. Its
//! storage stays, so other addresses don't change.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use
    AreTyped, HasTypes, IsTyped, IsTypedDraft, StatementIn, StaysTyped, keeps_terms, reads_in
};
ghost { from Rattle.mir_optimizer.specs.Promote.Checking use IsChecked };
ghost {
  from Rattle.mir_optimizer.specs.Promote.Emitting use
    AreLaid, Emits, HasLocals, HasReplaced, HasRoom, IfRoom, IsPromotion, IsStorageCode, SameHeader,
    Starts, StayLaid, promoting, promoting_scope, rules_of
};
ghost { from Rattle.mir_optimizer.specs.Promote.EmittingSteps use Assigns, HasPart };
ghost { from Rattle.mir_optimizer.specs.Promote.Growing use Narrows };
ghost {
  from Rattle.mir_optimizer.specs.Promote.Plans use
    AccessIn, AccessNames, AreNumbered, ArePartsIn, Has, HasLocal, IfPartsIn, IsAccess, IsPlanned,
    part_used, plan_of, use_of
};
ghost { from Rattle.mir_optimizer.specs.Promote.Refusing use AreParts };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsScoped, NamesOnly, StaysScoped };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Taming use AddsNoExit, ExitsAs, IsTame, StaysTame
};
ghost { from Rattle.mir_optimizer.specs.Terms use IsTypeBelow, KeepsItems, Learns, count_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use IsLeaf, Wrote };
ghost { from Rattle.mir_optimizer.specs.Traversal.Writing use Writes };
ghost { from Rattle.mir_optimizer.types use passes-promote-plan-Access as Access };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Syntax use skip, ◌⨾◌ };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattlePlans.Code use AccessCode, variant_code };
ghost { from RattlePlans.Plan use loads, local_type, reads_variant };

mod check;
mod emit;
mod moves;
mod plan;
mod propose;
mod refusals;
mod retests;
mod scope;
mod staying;
mod tested;
mod types;
mod variants;
mod views;

use crate::draft::Draft;
use crate::table::Table;
use crate::terms::Terms;
use crate::walk::{Nesting, Rewriter, TOP, rewrite};
use crate::writer::Writer;
use mir::{Body, Local, Operand, Rvalue, Statement, Ty};
use plan::{Access, PartId, Plan};
use scope::Scope;
use std::mem;

/// Writes nothing, and gives `false`, if no storage can be promoted.
pub fn promote(body: Body<'_>, draft: &mut Draft<'_>, out: &mut Writer, may_pick: bool) -> bool
    requires names { IsScoped (length draft.old.locals) (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    requires typed { IsTypedDraft draft.old (body_of body) }
    ensures header { SameHeader draft.old draft.new }
    ensures body {
        Learns draft.old.terms draft.new.terms λ c.
          Wrote out.old out.new
            λ code. IsPromotion c draft.old.locals draft.new.locals (body_of body) code result
    }
    ensures items { KeepsItems draft.old.terms draft.new.terms }
    ensures scoped { StaysScoped out.old out.new (length draft.new.locals) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures grows { length draft.old.locals ≤ length draft.new.locals }
    ensures types { HasTypes draft.new }
    ensures typed { StaysTyped out.old out.new (count_of draft.new.terms) }
{
    promote_in(&body, &mut draft.terms, &mut draft.locals, out, may_pick)
}

fn promote_in(
    body: &Body<'_>,
    terms: &mut Terms<'_>,
    locals: &mut Table<Ty>,
    out: &mut Writer,
    may_pick: bool,
) -> bool
    requires names { IsScoped (length locals.old) (body_of body.now) }
    requires tame { IsTame 0 (body_of body.now) }
    requires typed {
        AreTyped (count_of terms.old) locals.old × IsTyped (count_of terms.old) (body_of body.now)
    }
    ensures learns {
        Learns terms.old terms.new λ c.
          Wrote out.old out.new
            λ code. IsPromotion c locals.old locals.new (body_of body.now) code result
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures scoped { StaysScoped out.old out.new (length locals.new) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures grows { length locals.old ≤ length locals.new }
    ensures types { AreTyped (count_of terms.new) locals.new }
    ensures typed { StaysTyped out.old out.new (count_of terms.new) }
{
    let count = locals.len();
    let proposed = propose::propose(body.clone(), count, terms, may_pick);
    let Some(plan) = narrow(proposed, body) else {
        return false;
    };
    if !staying::are_orderly(&plan) {
        return false;
    }
    add_locals(&plan, locals);
    replace(plan, body, terms, locals, out);
    true
}

/// Refuses storage until the body passes the check.
fn narrow(mut plan: Plan, body: &Body<'_>) -> Option<Plan>
    requires names { IsScoped (length plan.roots) (body_of body.now) }
    requires tame { IsTame 0 (body_of body.now) }
    ensures { IfSome result λ it. IsChecked it (body_of body.now) × Narrows plan it }
{
    while has_storage(&plan) {
        match first_refusal(&plan, body) {
            Some(part) => {
                let refused = refusals::find(&plan, body.clone(), part);
                refuse_all(&mut plan, &refused);
            }
            None => return Some(plan),
        }
    }
    None
}

fn refuse_all(plan: &mut Plan, parts: &Table<PartId>)
    requires { AreParts plan.old parts.now }
    ensures { Narrows plan.old plan.new }
{
    let count = parts.len();
    for index in 0..count {
        propose::refuse(plan, parts.item(index));
    }
}

fn first_refusal(plan: &Plan, body: &Body<'_>) -> Option<PartId>
    requires names { IsScoped (length plan.now.roots) (body_of body.now) }
    requires tame { IsTame 0 (body_of body.now) }
    ensures checked { result ≡ None → IsChecked plan.now (body_of body.now) }
    ensures refuses { IfSome result (Has plan.now) }
{
    match check::check_body(plan, body.clone(), Scope::new(), Table::new()) {
        Ok(_) => None,
        Err(part) => Some(part),
    }
}

fn has_storage(plan: &Plan) -> bool {
    for pointer in 0..plan.roots.len() {
        if plan.root(pointer).is_some() {
            return true;
        }
    }
    false
}

fn add_locals(plan: &Plan, locals: &mut Table<Ty>)
    requires { length plan.now.roots ≡ length locals.old }
    ensures locals { HasLocals plan.now (length plan.now.parts) locals.old locals.new }
    ensures fits { AreNumbered plan.now (length plan.now.parts) }
    ensures laid { AreLaid plan.now locals.new }
    ensures types {
        IfPartsIn plan.now λ count. AreTyped count locals.old → AreTyped count locals.new
    }
{
    let size = plan.parts.len();
    for id in 0..size {
        locals.push(type_of_local(plan, id));
    }
}

fn type_of_local(plan: &Plan, id: PartId) -> Ty
    requires { Has plan.now id }
    ensures ty { ty_of result ≡ local_type (plan_of plan.now) id }
    ensures typed { IfPartsIn plan.now λ count. IsTypeBelow count result }
{
    if plan.piece_count(id) == 0 {
        return plan.part(id).ty;
    }
    Ty::Int(mir::IntTy::U32)
}

fn replace(
    plan: Plan,
    body: &Body<'_>,
    terms: &mut Terms<'_>,
    locals: &mut Table<Ty>,
    out: &mut Writer,
)
    requires room { HasRoom plan (length locals.old) }
    requires fits { AreNumbered plan (length plan.parts) }
    requires laid { AreLaid plan locals.old }
    requires names { IsScoped (length plan.roots) (body_of body.now) }
    requires tame { IsTame 0 (body_of body.now) }
    requires types {
        ArePartsIn (count_of terms.old) plan × AreTyped (count_of terms.old) locals.old
    }
    requires typed { IsTyped (count_of terms.old) (body_of body.now) }
    ensures learns {
        HasReplaced plan terms.old terms.new locals.old locals.new out.old out.new
          (body_of body.now)
    }
    ensures items { KeepsItems terms.old terms.new }
    ensures scoped { StaysScoped out.old out.new (length locals.new) }
    ensures tame { StaysTame out.old out.new 0 }
    ensures grows { length locals.old ≤ length locals.new }
    ensures types { AreTyped (count_of terms.new) locals.new }
    ensures typed { StaysTyped out.old out.new (count_of terms.new) }
{
    let blank = terms.blank();
    let mut promoter = Promoter {
        plan,
        terms: mem::replace(terms, blank),
        locals: mem::replace(locals, Table::new()),
    };
    rewrite(body.clone(), TOP, &mut promoter, out);
    promoter.give_back(terms, locals);
}

#[derive(Drop)]
struct Promoter<'a> {
    plan: Plan,
    terms: Terms<'a>,
    locals: Table<Ty>,
    ghost has_parts: { length plan.roots + length plan.parts ≤ length locals },
    ghost fits: { AreNumbered plan (length plan.parts) },
    ghost laid: { AreLaid plan locals },
    ghost parts: { ArePartsIn (count_of terms) plan },
    ghost types: { AreTyped (count_of terms) locals },
}

impl<'a> Promoter<'a> {
    fn give_back(self, terms: &mut Terms<'a>, locals: &mut Table<Ty>)
        ensures terms { terms.new ≡ self.terms }
        ensures locals { locals.new ≡ self.locals }
    {
        let Promoter {
            terms: own,
            locals: all,
            ..
        } = self;
        *terms = own;
        *locals = all;
    }
}

impl<'a> Rewriter for Promoter<'a> {
    ghost rewriting = { promoting λ it. (it.plan, it.terms, it.locals) };

    ghost table = { λ (it : Self). it.terms };

    ghost scoping = { promoting_scope λ it. (it.plan, it.locals) };

    ghost typing = { keeps_terms (reads_in λ (it : Self). it.terms) };

    fn leaf(&mut self, leaf: Statement<'_>, _nesting: Nesting, out: &mut Writer) {
        write_leaf(&self.plan, &leaf, &mut self.locals, out);
    }

    fn test(&mut self, test: Operand) -> Operand {
        test
    }

    fn storage(&mut self, pointer: Local, ty: Ty, out: &mut Writer) -> (Local, Ty) {
        write_storage(&self.plan, pointer, ty, out)
    }

    fn refuse(&mut self) {
        self.terms.refuse();
    }
}

#[inline]
fn write_storage(plan: &Plan, pointer: Local, ty: Ty, out: &mut Writer) -> (Local, Ty)
    requires pointer { HasLocal plan.now pointer }
    requires fits { AreNumbered plan.now (length plan.now.parts) }
    ensures starts {
        Starts plan.now out.old out.new
          λ frame code. IsStorageCode plan.now frame pointer (ty_of ty) code result
    }
    ensures pointer { result.0 ≡ pointer }
    ensures scoped { (count : ℕ) → HasRoom plan.now count → StaysScoped out.old out.new count }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { (result.1 ≡ ty) × IfPartsIn plan.now (StaysTyped out.old out.new) }
{
    let Some(id) = plan.root(pointer) else {
        return (pointer, ty);
    };
    emit::start(plan, id, out);
    (pointer, ty)
}

#[inline]
fn write_leaf(plan: &Plan, leaf: &Statement<'_>, locals: &mut Table<Ty>, out: &mut Writer)
    requires leaf { (depth : ℕ) × IsLeaf depth (statement_of leaf.now) }
    requires locals { HasRoom plan.now (length locals.old) }
    requires fits { AreNumbered plan.now (length plan.now.parts) }
    requires names { NamesOnly (HasLocal plan.now) (statement_of leaf.now) }
    ensures emits {
        Emits locals.old locals.new out.old out.new
          λ frame. (rules_of plan.now frame).Leaf 0 (statement_of leaf.now)
    }
    ensures laid { StayLaid plan.now locals.old locals.new }
    ensures scoped { IfRoom plan.now locals.new (StaysScoped out.old out.new) }
    ensures tame { ExitsAs out.old out.new (statement_of leaf.now) }
    ensures types {
        IfPartsIn plan.now λ count. AreTyped count locals.old → AreTyped count locals.new
    }
    ensures typed {
        IfPartsIn plan.now
          λ count. StatementIn count (statement_of leaf.now) → StaysTyped out.old out.new count
    }
{
    let Some(access) = plan.access(leaf) else {
        return out.push(leaf);
    };
    write_access(plan, leaf, access, locals, out);
}

fn write_access(
    plan: &Plan,
    leaf: &Statement<'_>,
    access: Access,
    locals: &mut Table<Ty>,
    out: &mut Writer,
)
    requires leaf { (depth : ℕ) × IsLeaf depth (statement_of leaf.now) }
    requires access { IsAccess plan.now (statement_of leaf.now) (Some access) }
    requires part { Has plan.now (part_used access) }
    requires fits { AreNumbered plan.now (length plan.now.parts) }
    requires names {
        NamesOnly (HasLocal plan.now) (statement_of leaf.now)
        × AccessNames (HasLocal plan.now) access
    }
    ensures emits {
        Emits locals.old locals.new out.old out.new λ frame code.
          frame.scratch ≤ length locals.old
          → IsPlanned plan.now frame.context
          → AccessCode (plan_of plan.now) frame (statement_of leaf.now) (use_of access) code
    }
    ensures laid { StayLaid plan.now locals.old locals.new }
    ensures scoped { IfRoom plan.now locals.new (StaysScoped out.old out.new) }
    ensures tame { ExitsAs out.old out.new (statement_of leaf.now) }
    ensures types {
        IfPartsIn plan.now λ count. AreTyped count locals.old → AreTyped count locals.new
    }
    ensures typed {
        IfPartsIn plan.now λ count.
          StatementIn count (statement_of leaf.now)
          → AccessIn count access
          → StaysTyped out.old out.new count
    }
{
    match access {
        Access::Load(target, id) => write_load(plan, id, target, locals, out),
        Access::ReadVariant(target, id) => write_variant(plan, id, target, locals, out),
        Access::Store(id, source) => write_store(plan, leaf, id, source, locals, out),
        Access::Clear(id) => emit::start(plan, id, out),
        Access::Begin(_) => unreachable!(),
    }
}

/// The store stays for an array that stays.
fn write_store(
    plan: &Plan,
    leaf: &Statement<'_>,
    id: PartId,
    source: Operand,
    locals: &mut Table<Ty>,
    out: &mut Writer,
)
    requires leaf { (depth : ℕ) × IsLeaf depth (statement_of leaf.now) }
    requires access { IsAccess plan.now (statement_of leaf.now) (Some (Access.Store id source)) }
    requires part { Has plan.now id }
    requires fits { AreNumbered plan.now (length plan.now.parts) }
    requires names {
        NamesOnly (HasLocal plan.now) (statement_of leaf.now)
        × AccessNames (HasLocal plan.now) (Access.Store id source)
    }
    ensures emits {
        Emits locals.old locals.new out.old out.new λ frame code.
          frame.scratch ≤ length locals.old
          → AccessCode
              (plan_of plan.now)
              frame
              (statement_of leaf.now)
              (use_of (Access.Store id source))
              code
    }
    ensures laid { StayLaid plan.now locals.old locals.new }
    ensures scoped { IfRoom plan.now locals.new (StaysScoped out.old out.new) }
    ensures tame { ExitsAs out.old out.new (statement_of leaf.now) }
    ensures types {
        IfPartsIn plan.now λ count. AreTyped count locals.old → AreTyped count locals.new
    }
    ensures typed {
        IfPartsIn plan.now λ count.
          StatementIn count (statement_of leaf.now)
          → AccessIn count (Access.Store id source)
          → StaysTyped out.old out.new count
    }
{
    if !plan.part(id).holds {
        return emit::scatter(plan, id, source, locals, out);
    }
    out.push(leaf);
    emit::scatter(plan, id, source, locals, out);
}

fn write_load(plan: &Plan, id: PartId, target: Local, locals: &mut Table<Ty>, out: &mut Writer)
    requires { HasPart plan.now id }
    ensures {
        Assigns plan.now target (loads target id) (locals.old, out.old) (locals.new, out.new)
    }
{
    if plan.part(id).view.is_seen {
        return emit::open(plan, id, target, locals, out);
    }
    emit::gather(plan, id, target, locals, out);
}

fn write_variant(plan: &Plan, id: PartId, target: Local, locals: &mut Table<Ty>, out: &mut Writer)
    requires { HasPart plan.now id }
    ensures {
        Assigns plan.now target
          (reads_variant target id)
          (locals.old, out.old)
          (locals.new, out.new)
    }
{
    if plan.part(id).view.is_seen {
        return emit::open_variant(plan, id, target, locals, out);
    }
    write_tag(plan, id, target, out);
}

fn write_tag(plan: &Plan, id: PartId, target: Local, out: &mut Writer)
    requires part { Has plan.now id }
    requires fits { AreNumbered plan.now (length plan.now.parts) }
    ensures {
        Writes out.old out.new (Syntax.assign target (variant_code (plan_of plan.now) id) ⨾ skip)
    }
{
    let own = Operand::Copy(plan.local(id));
    if plan.piece_count(id) == 0 {
        return out.assign(target, Rvalue::VariantOf(own));
    }
    out.copy(target, own);
}
