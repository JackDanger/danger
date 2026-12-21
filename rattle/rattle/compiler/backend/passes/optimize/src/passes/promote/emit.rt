// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the statements that put a part's value together, take one apart, and start a part.

ghost { from Rattle.mir.specs.Meaning use operand_of, ty_of };
ghost {
  from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use AreTyped, OperandIn, StaysTyped
};
ghost {
  from Rattle.mir_optimizer.specs.Promote.Emitting use
    Emits, HasRoom, IfRoom, Starts, StayLaid, construction
};
ghost {
  from Rattle.mir_optimizer.specs.Promote.EmittingSteps use
    ArmClosed, CanMatch, GathersOthers, HasFields, HasPart, IsInArm, IsStruct, MatchesOthers,
    MovesPart, MovesVariant, OpensPart, ReadsVariant, ScattersOthers, StartsOthers, TakesOut,
    mover_keeps, moving, output_of, starter_keeps, starting
};
ghost { from Rattle.mir_optimizer.specs.Promote.Keeping use keeping };
ghost {
  from Rattle.mir_optimizer.specs.Promote.Plans use
    AreNumbered, Has, HasVariant, IfPartsIn, IsBlank, plan_of
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsAllowed, StaysScoped, below };
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use AddsNoExit };
ghost { from Rattle.mir_optimizer.specs.Terms use IsTypeBelow };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use Wrote };
ghost { from Rattle.mir_optimizer.specs.Traversal.Writing use Writes };
ghost { from Rattle.mir_optimizer.types use passes-promote-emit-Way as Way };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from Rattle.stack.specs.Pieces use Ends };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
ghost { from RattleMirOptimizer.Promote.Parts use NewLocals };
ghost { from RattlePlans.Code use Gathered as Gathered_, Scattered, Started, WholeStarts };
ghost { from RattlePlans.Plan use IsFresh, NeedsBytes };

use super::plan::{Part, PartId, Plan};
use crate::table::Table;
use crate::writer::Writer;
use mir::{BodyBuf, List, Local, Operand, Rvalue, Statement, Ty};
use stack::{Machine, Step};

pub fn gather(plan: &Plan, id: PartId, target: Local, locals: &mut Table<Ty>, out: &mut Writer)
    requires part { Has plan.now id }
    requires fits { AreNumbered plan.now (length plan.now.parts) }
    ensures emits {
        Emits locals.old locals.new out.old out.new
          λ frame. Gathered_ (plan_of plan.now) frame id (length locals.old) target
    }
    ensures laid { StayLaid plan.now locals.old locals.new }
    ensures scoped {
        IfRoom plan.now locals.new λ count. target < count → StaysScoped out.old out.new count
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures types {
        IfPartsIn plan.now λ count. AreTyped count locals.old → AreTyped count locals.new
    }
    ensures typed { IfPartsIn plan.now (StaysTyped out.old out.new) }
{
    move_part(plan, id, Way::Gather(target), locals, out);
}

pub fn scatter(plan: &Plan, id: PartId, source: Operand, locals: &mut Table<Ty>, out: &mut Writer)
    requires part { Has plan.now id }
    requires fits { AreNumbered plan.now (length plan.now.parts) }
    ensures emits {
        Emits locals.old locals.new out.old out.new
          λ frame. Scattered (plan_of plan.now) frame id (length locals.old) (operand_of source)
    }
    ensures laid { StayLaid plan.now locals.old locals.new }
    ensures scoped {
        IfRoom plan.now locals.new
          λ count. IsAllowed (below count) (operand_of source) → StaysScoped out.old out.new count
    }
    ensures tame { AddsNoExit out.old out.new }
    ensures types {
        IfPartsIn plan.now λ count. AreTyped count locals.old → AreTyped count locals.new
    }
    ensures typed {
        IfPartsIn plan.now
          λ count. OperandIn count (operand_of source) → StaysTyped out.old out.new count
    }
{
    move_part(plan, id, Way::Scatter(source), locals, out);
}

/// Takes the part's value out of the local that holds it with others.
pub fn open(plan: &Plan, id: PartId, target: Local, locals: &mut Table<Ty>, out: &mut Writer)
    requires { HasPart plan.now id }
    ensures { OpensPart plan.now id target (locals.old, out.old) (locals.new, out.new) tt }
{
    stack::run(&mut Mover { plan, locals, out }, Task::Seen(id, target));
}

pub fn open_variant(
    plan: &Plan,
    id: PartId,
    target: Local,
    locals: &mut Table<Ty>,
    out: &mut Writer,
)
    requires { HasPart plan.now id }
    ensures { ReadsVariant plan.now id target (locals.old, out.old) (locals.new, out.new) }
{
    let value = locals.push(plan.part(id).ty);
    open(plan, id, value, locals, out);
    out.assign(target, Rvalue::VariantOf(Operand::Copy(value)));
}

/// Gives a value to each part that can be loaded from fresh storage.
pub fn start(plan: &Plan, id: PartId, out: &mut Writer)
    requires part { Has plan.now id }
    requires fits { AreNumbered plan.now (length plan.now.parts) }
    ensures starts {
        Starts plan.now out.old out.new
          λ frame code. IsFresh (plan_of plan.now) id → Started (plan_of plan.now) frame id code
    }
    ensures scoped { (count : ℕ) → HasRoom plan.now count → StaysScoped out.old out.new count }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { IfPartsIn plan.now (StaysTyped out.old out.new) }
{
    stack::run(&mut Starter { plan, out }, id);
}

/// Whether a value goes from a part's locals to a target, or from a source to them.
#[derive(Clone, Copy)]
pub enum Way {
    Gather(Local),
    Scatter(Operand),
}

#[derive(Clone, Copy)]
pub enum Task {
    Part(PartId, Way),
    Variant(PartId, u32, Way),
    /// With the target.
    Seen(PartId, Local),
}

/// A variant's fields, from `next` on.
#[derive(Clone, Copy)]
pub struct Fields {
    pub id: PartId,
    pub variant: u32,
    pub next: u32,
}

/// A match on a part's variant, with the arms for the variants before `next`.
#[derive(Drop)]
pub struct Match {
    pub id: PartId,
    pub way: Way,
    pub arms: Vec<BodyBuf>,
    pub next: u32,
}

/// Work that waits while the code for one field or arm is written.
#[derive(Drop)]
pub enum Frame {
    /// With the target, and the values of the fields so far.
    GatheredField(Fields, Local, Table<Operand>),
    ScatteredField(Fields, Operand),
    /// With the body around the match.
    Arm(Match, BodyBuf),
    /// With the target, and the local for the value of the part's parent.
    Opened(PartId, Local, Local),
}

#[derive(Drop)]
struct Mover<'a> {
    plan: &'a Plan,
    locals: &'a mut Table<Ty>,
    out: &'a mut Writer,
}

fn move_part(plan: &Plan, id: PartId, way: Way, locals: &mut Table<Ty>, out: &mut Writer)
    requires { HasPart plan.now id }
    ensures { MovesPart plan.now way id (locals.old, out.old) (locals.new, out.new) tt }
{
    stack::run(&mut Mover { plan, locals, out }, Task::Part(id, way));
}

type Next = Step<Task, Frame, ()>;

impl<'a> Machine<Task> for Mover<'a> {
    type Frame = Frame;

    type Value = ();

    ghost contract = { lifted (keeping mover_keeps output_of λ kept. moving kept.0) };

    fn start(&mut self, task: Task) -> Next {
        match task {
            Task::Part(id, Way::Gather(target)) => gather_part(self.plan, id, target, self.out),
            Task::Part(id, Way::Scatter(source)) => scatter_part(self.plan, id, source, self.out),
            Task::Variant(id, variant, way) => move_variant(
                self.plan,
                id,
                variant,
                way,
                self.locals,
                self.out,
            ),
            Task::Seen(id, target) => open_part(self.plan, id, target, self.locals, self.out),
        }
    }

    fn resume(&mut self, frame: Frame, value: ()) -> Next {
        match frame {
            Frame::GatheredField(fields, target, operands) => gather_next_field(
                self.plan,
                fields,
                target,
                operands,
                self.locals,
                self.out,
            ),
            Frame::ScatteredField(fields, source) => scatter_next_field(
                self.plan,
                fields,
                source,
                self.locals,
                self.out,
            ),
            Frame::Arm(written, outer) => close_arm(self.plan, written, outer, self.out),
            Frame::Opened(id, target, outer) => take_out(self.plan, id, target, outer, self.out),
        }
    }
}

fn open_part(
    plan: &Plan,
    id: PartId,
    target: Local,
    locals: &mut Table<Ty>,
    out: &mut Writer,
) -> Next
    requires { HasPart plan.now id }
    ensures {
        Ends
          (moving plan.now)
          (OpensPart plan.now id target (locals.old, out.old))
          (locals.new, out.new)
          result
    }
{
    let Part { parent, view, .. } = plan.part(id);
    if view.is_viewed | (parent >= id) {
        return Step::Done(out.copy(target, Operand::Copy(plan.local(id))));
    }
    let outer = locals.push(plan.part(parent).ty);
    Step::Call(Task::Seen(parent, outer), Frame::Opened(id, target, outer))
}

fn take_out(plan: &Plan, id: PartId, target: Local, outer: Local, out: &mut Writer) -> Next
    requires { HasPart plan.now id }
    ensures {
        (locals : _)
        → Ends
            (moving plan.now)
            (TakesOut plan.now id target outer (locals, out.old))
            (locals, out.new)
            result
    }
{
    let part = plan.part(id);
    let field = Rvalue::Extract(Operand::Copy(outer), part.variant, part.index);
    Step::Done(out.assign(target, field))
}

fn gather_part(plan: &Plan, id: PartId, target: Local, out: &mut Writer) -> Next
    requires { HasPart plan.now id }
    ensures {
        (locals : _)
        → Ends
            (moving plan.now)
            (MovesPart plan.now (Way.Gather target) id (locals, out.old))
            (locals, out.new)
            result
    }
{
    let count = plan.piece_count(id);
    if count == 0 {
        return Step::Done(out.copy(target, Operand::Copy(plan.local(id))));
    }
    if count == 1 {
        return Step::Tail(Task::Variant(id, 0, Way::Gather(target)));
    }
    let arms = out.no_arms();
    let way = Way::Gather(target);
    open_next_arm(
        plan,
        Match {
            id,
            way,
            arms,
            next: 0,
        },
        out,
    )
}

fn scatter_part(plan: &Plan, id: PartId, source: Operand, out: &mut Writer) -> Next
    requires { HasPart plan.now id }
    ensures {
        (locals : _)
        → Ends
            (moving plan.now)
            (MovesPart plan.now (Way.Scatter source) id (locals, out.old))
            (locals, out.new)
            result
    }
{
    let count = plan.piece_count(id);
    let local = plan.local(id);
    if count == 0 {
        if plan.part(id).stays {
            return Step::Done(());
        }
        return Step::Done(out.copy(local, source));
    }
    if count == 1 {
        return Step::Tail(Task::Variant(id, 0, Way::Scatter(source)));
    }
    out.assign(local, Rvalue::VariantOf(source));
    let arms = out.no_arms();
    let way = Way::Scatter(source);
    open_next_arm(
        plan,
        Match {
            id,
            way,
            arms,
            next: 0,
        },
        out,
    )
}

fn open_next_arm(plan: &Plan, written: Match, out: &mut Writer) -> Next
    requires { CanMatch plan.now written }
    ensures {
        (locals : _)
        → Ends
            (moving plan.now)
            (MatchesOthers plan.now written locals out.old.body)
            (locals, out.new)
            result
    }
{
    if written.next >= plan.variant_count(written.id) {
        let tag = plan.local(written.id);
        return Step::Done(out.write_match(tag, written.arms, &Statement::Unreachable));
    }
    let outer = out.open();
    Step::Call(
        Task::Variant(written.id, written.next, written.way),
        Frame::Arm(written, outer),
    )
}

fn close_arm(plan: &Plan, mut written: Match, outer: BodyBuf, out: &mut Writer) -> Next
    requires { IsInArm plan.now written }
    ensures {
        (locals : _)
        → Ends
            (moving plan.now)
            (ArmClosed plan.now written outer (locals, out.old))
            (locals, out.new)
            result
    }
{
    out.close_arm(outer, &mut written.arms);
    written.next += 1;
    open_next_arm(plan, written, out)
}

fn move_variant(
    plan: &Plan,
    id: PartId,
    variant: u32,
    way: Way,
    locals: &mut Table<Ty>,
    out: &mut Writer,
) -> Next
    requires part { HasPart plan.now id }
    requires variant { HasVariant plan.now id variant }
    ensures {
        Ends
          (moving plan.now)
          (MovesVariant plan.now way id variant (locals.old, out.old))
          (locals.new, out.new)
          result
    }
{
    let fields = Fields {
        id,
        variant,
        next: 0,
    };
    match way {
        Way::Gather(target) => gather_next_field(plan, fields, target, Table::new(), locals, out),
        Way::Scatter(source) => scatter_next_field(plan, fields, source, locals, out),
    }
}

fn gather_next_field(
    plan: &Plan,
    fields: Fields,
    target: Local,
    mut operands: Table<Operand>,
    locals: &mut Table<Ty>,
    out: &mut Writer,
) -> Next
    requires { HasFields plan.now fields }
    ensures {
        Ends
          (moving plan.now)
          (GathersOthers plan.now fields target operands (locals.old, out.old))
          (locals.new, out.new)
          result
    }
{
    let Fields { id, variant, next } = fields;
    if next >= plan.field_count(id, variant) {
        return Step::Done(construct(target, plan.part(id).ty, variant, &operands, out));
    }
    let field = plan.field(id, variant, next);
    let value = locals.push(plan.part(field).ty);
    operands.push(Operand::Copy(value));
    let others = Fields {
        next: next + 1,
        ..fields
    };
    Step::Call(
        Task::Part(field, Way::Gather(value)),
        Frame::GatheredField(others, target, operands),
    )
}

#[inline]
fn construct(target: Local, ty: Ty, variant: u32, operands: &Table<Operand>, out: &mut Writer)
    ensures { Writes out.old out.new (construction target ty variant operands.now) }
{
    out.assign(
        target,
        Rvalue::Construct(ty, variant, List::new(operands.as_slice())),
    );
}

fn scatter_next_field(
    plan: &Plan,
    fields: Fields,
    source: Operand,
    locals: &mut Table<Ty>,
    out: &mut Writer,
) -> Next
    requires { HasFields plan.now fields }
    ensures {
        Ends
          (moving plan.now)
          (ScattersOthers plan.now fields source (locals.old, out.old))
          (locals.new, out.new)
          result
    }
{
    let Fields { id, variant, next } = fields;
    if next >= plan.field_count(id, variant) {
        return Step::Done(());
    }
    let field = plan.field(id, variant, next);
    let value = locals.push(plan.part(field).ty);
    out.assign(value, Rvalue::Extract(source, variant, next));
    let others = Fields {
        next: next + 1,
        ..fields
    };
    Step::Call(
        Task::Part(field, Way::Scatter(Operand::Copy(value))),
        Frame::ScatteredField(others, source),
    )
}

#[derive(Drop)]
struct Starter<'a> {
    plan: &'a Plan,
    out: &'a mut Writer,
}

/// A frame is a part with one variant, and the index of its next field.
impl<'a> Machine<PartId> for Starter<'a> {
    type Frame = (PartId, u32);

    type Value = ();

    ghost contract = { lifted (keeping starter_keeps (λ it. it.out.old) λ kept. starting kept.0) };

    fn start(&mut self, task: PartId) -> Step<PartId, (PartId, u32), ()> {
        start_part(self.plan, task, self.out)
    }

    fn resume(&mut self, frame: (PartId, u32), value: ()) -> Step<PartId, (PartId, u32), ()> {
        start_next_field(self.plan, frame.0, frame.1)
    }
}

fn start_part(plan: &Plan, id: PartId, out: &mut Writer) -> Step<PartId, (PartId, u32), ()>
    requires { HasPart plan.now id }
    ensures { Ends (starting plan.now) ((starting plan.now).Post out.old id) out.new result }
{
    let variants = plan.piece_count(id);
    if variants == 0 {
        if plan.part(id).stays {
            return Step::Done(());
        }
        return Step::Done(start_whole(plan.part(id), plan.local(id), out));
    }
    if variants > 1 {
        return Step::Done(());
    }
    start_next_field(plan, id, 0)
}

fn start_next_field(plan: &Plan, id: PartId, next: u32) -> Step<PartId, (PartId, u32), ()>
    requires { IsStruct plan.now id next }
    ensures { (out : _) → Ends (starting plan.now) (StartsOthers plan.now id next out) out result }
{
    if next >= plan.field_count(id, 0) {
        return Step::Done(());
    }
    Step::Call(plan.field(id, 0, next), (id, next + 1))
}

fn start_whole(part: Part, local: Local, out: &mut Writer)
    ensures starts {
        Wrote out.old out.new λ code. (frame : NewLocals)
          → (IsTrue part.is_blank → IsBlank frame.context part.ty)
          → (IsFalse part.is_blank → NeedsBytes frame.context (ty_of part.ty))
          → WholeStarts frame (ty_of part.ty) local code
    }
    ensures scoped { (count : ℕ) → local < count → StaysScoped out.old out.new count }
    ensures tame { AddsNoExit out.old out.new }
    ensures typed { (count : ℕ) → IsTypeBelow count part.ty → StaysTyped out.old out.new count }
{
    if part.is_blank {
        out.copy(local, Operand::Constant(part.ty, 0));
    }
}
