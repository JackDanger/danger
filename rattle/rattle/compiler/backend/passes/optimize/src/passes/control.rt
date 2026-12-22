// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Simplifies control flow, and threads jumps.
//!
//! It knows nothing of values. Its main step is to move or copy what follows a statement to each place
//! that leads there. Propagation then often finds that a copied test is constant, as when an inlined
//! `next` returns an `Option` that is matched at once.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir_optimizer.specs.Traversal.Bodies.Typing use IsTyped, StaysTyped };
ghost { from Rattle.mir_optimizer.specs.Control.Blocks use IsInnermost };
ghost { from Rattle.mir_optimizer.specs.Control.Cursors use Follows };
ghost { from Rattle.mir_optimizer.specs.Control.Leaving use any_exit, in_loop };
ghost {
  from Rattle.mir_optimizer.specs.Control.Points use
    HasArms, HasTest, IsInside, IsTested, Knows, arms_of, count_of
};
ghost {
  from Rattle.mir_optimizer.specs.Control.Progress use
    AreNumbered, ClosesBlock, CopiesAs, CopiesNext, Opens, state
};
ghost { from Rattle.mir_optimizer.specs.Control.Scoped use CopiesBody, KeepsScope };
ghost {
  from Rattle.mir_optimizer.specs.Control.Tasks use
    After, CanGoOn, Does, Finishes, Post, Pre, Resumes, WritesBody, WritesStatement, first_in,
    pieces, task_of
};
ghost {
  from Rattle.mir_optimizer.specs.Control.Ways use
    CanDrop, CanPrecede, CanSplit, CanTest, Charts, TellsJump, way
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsScoped, StaysScoped };
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use IsTame, StaysTame };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use IsBranch, Wrote };
ghost { from Rattle.mir_optimizer.types use passes-control-tasks-Task as Task };
ghost { from Rattle.stack.specs.Pieces use Ends };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Syntax use ◌⨾◌ };
ghost { from RattleMirOptimizer.Control use Rearranges };

mod answers;
mod arms;
mod blocks;
mod cursor;
mod kind;
mod lent;
mod points;
mod shapes;
mod tasks;

use crate::walk::Branch;
use crate::writer::Writer;
use arms::Arms;
use blocks::Blocks;
use cursor::Cursor;
use kind::{Kind, kind_of};
use mir::{Body, BodyBuf, Local, Statement, Ty};
use points::{Around, Code, NOWHERE, PointId, Points, Route, Test};
use shapes::{Measured, Shape};
use stack::{Machine, Step, run};
use tasks::{Compound, Frame, Later, Outlined, Split, Task};

/// Says whether propagation may now find out more. It sets `has_lent` if code has gone after the
/// address that it reads through.
pub fn control(
    body: Body<'_>,
    threads: bool,
    result: Ty,
    local_count: u32,
    out: &mut Writer,
    has_lent: &mut bool,
) -> bool
    requires scoped { IsScoped local_count (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    ensures rearranges { Wrote out.old out.new λ new. Rearranges new (body_of body) }
    ensures scoped { StaysScoped out.old out.new local_count }
    ensures tame { StaysTame out.old out.new 0 }
    ensures typed {
        (count : ℕ) → IsTyped count (body_of body) → StaysTyped out.old out.new count
    }
{
    let shapes = shapes::measure(body.clone(), local_count, threads);
    let mut control = Control {
        points: Points::new(),
        blocks: Blocks::new(),
        has_changed: false,
        has_lent: false,
        is_narrow: answers::is_narrow(result),
        survey: lent::Survey::new(body.clone(), local_count),
    };

    let around = Around {
        next: NOWHERE,
        scope: NOWHERE,
        storages: 0,
    };
    control.write(Cursor::new(body, shapes.as_slice()), around, NOWHERE, out);
    *has_lent |= control.has_lent & (shapes.len() <= lent::MAX_SHAPES_FOR_ROUNDS);
    control.has_changed
}

#[derive(Drop)]
struct Control<'b> {
    points: Points<'b>,
    blocks: Blocks,
    has_changed: bool,
    has_lent: bool,
    /// Of the function's result.
    is_narrow: bool,
    survey: lent::Survey<'b>,
}

#[derive(Drop)]
struct Writing<'x, 'b> {
    control: &'x mut Control<'b>,
    out: &'x mut Writer,
}

type Next<'b> = Step<Task<'b>, Frame<'b>, bool>;

impl<'x, 'b> Machine<Task<'b>> for Writing<'x, 'b> {
    ghost { from Rattle.mir_optimizer.specs.Control.Tasks use pieces };
    ghost { from Rattle.stack.specs.Machine use borrowed, lifted };
    ghost { from Rattle.stack.specs.Pieces use in_pieces };

    type Frame = Frame<'b>;

    type Value = bool;

    ghost contract = {
        borrowed {Names = _ × _}
          (λ it. (it.control.old, it.out.old))
          (λ it. (it.control.new, it.out.new))
          (lifted (in_pieces pieces))
    };

    #[inline(always)]
    fn start(&mut self, task: Task<'b>) -> Next<'b> {
        self.control.start(task, self.out)
    }

    #[inline(always)]
    fn resume(&mut self, frame: Frame<'b>, value: bool) -> Next<'b> {
        self.control.resume(frame, value, self.out)
    }
}

// In these methods, output that runs off its end gets to `fall`. The value of a task says whether
// it can.
impl<'b> Control<'b> {
    fn write(&mut self, at: Cursor<'b>, around: Around, fall: PointId, out: &mut Writer) -> bool
        requires { Pre (self.old, out.old) (Task.Body at around fall) }
        ensures {
            Post (self.old, out.old) (Task.Body at around fall) (self.new, out.new) result
        }
    {
        run(
            &mut Writing { control: self, out },
            Task::Body(at, around, fall),
        )
    }

    #[inline(always)]
    fn start(&mut self, task: Task<'b>, out: &mut Writer) -> Next<'b>
        requires { Pre (self.old, out.old) task }
        ensures { Does (self.old, out.old) task (self.new, out.new) result }
    {
        match task {
            Task::Body(at, around, fall) => self.body(at, around, fall, out),
            Task::GoTo(id, storages, fall) => self.go_to(id, storages, fall, out),
            Task::Run(id, storages, fall) => self.run(id, storages, fall, out),
            Task::Compound(it, fall) => self.compound(it, fall, out),
            Task::KeepBlock(inner, around) => self.keep_block(inner, around, out),
            Task::Storage(pointer, ty, inner, around) => self.storage(
                pointer, ty, inner, around, out,
            ),
            Task::InBlock(it, end) => self.in_block(it, end, out),
            Task::Outline(it, arms, end) => self.outline(it, arms, end, out),
            Task::WithArms(it, arms, fall) => self.with_arms(it, arms, fall, out),
        }
    }

    #[inline(always)]
    fn resume(&mut self, frame: Frame<'b>, goes_on: bool, out: &mut Writer) -> Next<'b>
        requires { Resumes (self.old, out.old) frame goes_on }
        ensures {
            Ends pieces (After (self.old, out.old) frame goes_on) (self.new, out.new) result
        }
    {
        match frame {
            Frame::Then(next) => if goes_on {
                self.go_on(next, out)
            } else {
                Step::Done(false)
            },
            Frame::Block(id, outer) => Step::Done(self.close_block(id, goes_on, outer, out)),
            Frame::Loop(top, outer) => {
                self.blocks.close(top);
                out.close_loop(outer);
                Step::Done(false)
            }
            Frame::Storage(pointer, ty, outer) => {
                out.close_storage(outer, pointer, ty);
                Step::Done(goes_on)
            }
            Frame::Arm(mut split, outer) => {
                split.arms.close(goes_on, outer, out);
                self.next_arm(split, out)
            }
        }
    }

    #[inline(always)]
    fn go_on(&mut self, next: Later<'b>, out: &mut Writer) -> Next<'b>
        requires { Pre (self.old, out.old) (task_of next) }
        ensures { Does (self.old, out.old) (task_of next) (self.new, out.new) result }
    {
        match next {
            Later::Body(at, around, fall) => Step::Tail(Task::Body(at, around, fall)),
            Later::GoTo(id, storages, fall) => self.go_to(id, storages, fall, out),
            Later::Run(id, storages, fall) => Step::Tail(Task::Run(id, storages, fall)),
        }
    }

    #[inline(always)]
    fn body(
        &mut self,
        mut at: Cursor<'b>,
        around: Around,
        fall: PointId,
        out: &mut Writer,
    ) -> Next<'b>
        requires { Pre (self.old, out.old) (Task.Body at around fall) }
        ensures {
            Does (self.old, out.old) (Task.Body at around fall) (self.new, out.new) result
        }
    {
        'statements: loop {
            let from = at.body.clone();
            let Some((kind, shapes)) = copy_plain(&mut at, out) else {
                return self.go_to(around.next, around.storages, fall, out);
            };
            match kind {
                Kind::Straight => {}
                Kind::Ending => return Step::Done(false),
                Kind::Exit(depth) => {
                    let target = self.points.target(around.scope, depth);
                    return self.go_to(target, around.storages, fall, out);
                }
                Kind::Compound => {
                    return self.before_rest(from, shapes, at, around, fall, out);
                }
            }
        }
    }

    /// Picks how a statement that holds bodies gets to the rest of its own.
    #[inline(always)]
    fn before_rest(
        &mut self,
        from: Body<'b>,
        shapes: Measured<'b>,
        rest: Cursor<'b>,
        around: Around,
        fall: PointId,
        out: &mut Writer,
    ) -> Next<'b>
        requires inside { IsInside self.old.points around }
        requires ways { Charts self.old (CanPrecede around (first_in from) shapes rest fall) }
        ensures {
            WritesBody
              (self.old, out.old)
              around
              (first_in from ⨾ body_of rest.body)
              fall
              (self.new, out.new)
              result
        }
    {
        if let Some(next) = self.points.shortcut(rest.body.clone(), around) {
            let direct = Compound {
                from,
                shapes,
                around: Around { next, ..around },
            };
            return Step::Tail(Task::Compound(direct, fall));
        }
        let is_lent = lent::is_read_after(&mut self.survey, &from, shapes.own, &rest.body);
        let is_answer = self.is_narrow && answers::is_answer(&from, shapes.own, &rest.body);
        if shapes.own.has_one_exit() | is_lent | is_answer {
            return self.move_rest(from, shapes, rest, around, fall, is_lent, out);
        }
        if let Some((test, after)) = self.points.thread(&rest, around) {
            self.has_changed = true;
            let copied = self.points.add_test(rest, around, test);
            let before_test = Compound {
                from,
                shapes,
                around: Around {
                    next: copied,
                    ..around
                },
            };
            let arms = Outlined {
                first_arm: test.first_arm,
                count: test.arm_count,
            };
            return Step::Call(
                Task::Outline(before_test, arms, test.join),
                Frame::Then(Later::Body(after, around, fall)),
            );
        }

        let join = self.points.add_code(rest.copy(), around, Route::Join);
        let joined = Compound {
            from,
            shapes,
            around: Around {
                next: join,
                ..around
            },
        };
        Step::Call(
            Task::Compound(joined, join),
            Frame::Then(Later::Body(rest, around, fall)),
        )
    }

    #[inline(always)]
    fn go_to(&mut self, id: PointId, storages: u32, fall: PointId, out: &mut Writer) -> Next<'b>
        requires { Pre (self.old, out.old) (Task.GoTo id storages fall) }
        ensures { Does (self.old, out.old) (Task.GoTo id storages fall) (self.new, out.new) result }
    {
        if id == fall {
            return Step::Done(true);
        }
        if self.points.is_written_out(id) {
            return Step::Tail(Task::Run(id, storages, fall));
        }

        let depth = self.blocks.exit(id);
        out.push(&Statement::Exit(depth));
        Step::Done(false)
    }

    /// Writes the code at a point.
    fn run(&mut self, id: PointId, storages: u32, fall: PointId, out: &mut Writer) -> Next<'b>
        requires { Pre (self.old, out.old) (Task.Run id storages fall) }
        ensures { Does (self.old, out.old) (Task.Run id storages fall) (self.new, out.new) result }
    {
        let Code { at, around, route } = self.points.code(id);
        if let Route::Test(test) = route {
            return self.test(at, around, test, fall, out);
        }
        Step::Tail(Task::Body(at, around, fall))
    }

    #[inline(always)]
    fn compound(&mut self, it: Compound<'b>, fall: PointId, out: &mut Writer) -> Next<'b>
        requires { Pre (self.old, out.old) (Task.Compound it fall) }
        ensures {
            Does (self.old, out.old) (Task.Compound it fall) (self.new, out.new) result
        }
    {
        let Compound {
            from,
            shapes: Measured { own, inside },
            around,
        } = it;
        let statement = first_of(from);
        match &statement {
            Statement::Block(body) => self.block(
                Cursor::new(body.clone(), inside),
                own,
                around,
                fall,
                out,
            ),
            Statement::Loop(body) => self.repeat(
                Cursor::new(body.clone(), inside),
                around,
                fall,
                out,
            ),
            Statement::WithStorage(pointer, ty, body) => Step::Call(
                Task::Storage(*pointer, *ty, Cursor::new(body.clone(), inside), around),
                Frame::Then(Later::GoTo(around.next, around.storages, fall)),
            ),
            Statement::Cond(..) => self.branch(statement, inside, around, None, fall, out),
            Statement::Switch(..) => self.branch(statement, inside, around, None, fall, out),
            _ => unreachable!(),
        }
    }

    #[inline(always)]
    fn block(
        &mut self,
        inner: Cursor<'b>,
        own: Shape,
        around: Around,
        fall: PointId,
        out: &Writer,
    ) -> Next<'b>
        requires inside { IsInside self.old.points around }
        requires ways { Charts self.old (CanDrop around own inner fall) }
        ensures {
            WritesStatement
              (self.old, out.now)
              around
              (Syntax.block (body_of inner.body))
              fall
              (self.new, out.now)
              result
        }
    {
        let go_on = Later::GoTo(around.next, around.storages, fall);
        if own.is_pinned {
            let end = self.points.add_end(around, Route::Jump);
            let pinned = Around {
                next: end,
                ..around
            };
            return Step::Call(Task::KeepBlock(inner, pinned), Frame::Then(go_on));
        }
        if own.needs_block & !self.can_jump_to(around.next) {
            return Step::Call(Task::KeepBlock(inner, around), Frame::Then(go_on));
        }

        let scope = self.points.add_scope(around.next, around.scope);
        Step::Tail(Task::Body(inner, Around { scope, ..around }, fall))
    }

    #[inline(always)]
    fn keep_block(&mut self, inner: Cursor<'b>, around: Around, out: &mut Writer) -> Next<'b>
        requires { Pre (self.old, out.old) (Task.KeepBlock inner around) }
        ensures {
            Does (self.old, out.old) (Task.KeepBlock inner around) (self.new, out.new) result
        }
    {
        let scope = self.points.add_scope(around.next, around.scope);
        let outer = self.open(around.next, out);
        Step::Call(
            Task::Body(inner, Around { scope, ..around }, around.next),
            Frame::Block(around.next, outer),
        )
    }

    #[inline(always)]
    fn repeat(
        &mut self,
        inner: Cursor<'b>,
        around: Around,
        fall: PointId,
        out: &mut Writer,
    ) -> Next<'b>
        requires inside { IsInside self.old.points around }
        requires ways { Charts self.old λ chart. Follows (in_loop (way chart around)) inner }
        ensures {
            WritesStatement
              (self.old, out.old)
              around
              (Syntax.loop (body_of inner.body))
              fall
              (self.new, out.new)
              result
        }
    {
        let top = self.points.add_top(inner.body.clone(), around);
        let scope = self.points.add_scope(top, around.scope);
        let outer = self.open(top, out);
        let turn = Around {
            next: top,
            scope,
            ..around
        };
        Step::Call(Task::Body(inner, turn, top), Frame::Loop(top, outer))
    }

    #[inline(always)]
    fn storage(
        &mut self,
        pointer: Local,
        ty: Ty,
        inner: Cursor<'b>,
        around: Around,
        out: &mut Writer,
    ) -> Next<'b>
        requires { Pre (self.old, out.old) (Task.Storage pointer ty inner around) }
        ensures {
            Does
              (self.old, out.old)
              (Task.Storage pointer ty inner around)
              (self.new, out.new)
              result
        }
    {
        let end = self.points.add_end(around, Route::Join);
        let storages = around.storages + 1;
        let outer = out.open();
        let stored = Around {
            next: end,
            storages,
            ..around
        };
        Step::Call(
            Task::Body(inner, stored, end),
            Frame::Storage(pointer, ty, outer),
        )
    }

    #[inline(always)]
    fn branch(
        &mut self,
        statement: Statement<'b>,
        shapes: &'b [Shape],
        around: Around,
        first_arm: Option<PointId>,
        fall: PointId,
        out: &mut Writer,
    ) -> Next<'b>
        requires inside { IsInside self.old.points around }
        requires branch { IsBranch (statement_of statement) }
        requires arms { Knows self.old.points (HasArms first_arm around (statement_of statement)) }
        requires ids { AreNumbered first_arm (length (arms_of (statement_of statement))) }
        requires ways {
            Charts self.old (CanSplit first_arm around (statement_of statement) shapes.now fall)
        }
        ensures {
            WritesStatement
              (self.old, out.old)
              around
              (statement_of statement)
              fall
              (self.new, out.new)
              result
        }
    {
        let left = Branch::of(&statement);
        let arms = Arms::new(out);
        let split = Box::new(Split {
            statement,
            left,
            shapes,
            around,
            first_arm,
            fall,
            arms,
        });
        self.next_arm(split, out)
    }

    #[inline(always)]
    fn next_arm(&mut self, mut split: Box<Split<'b>>, out: &mut Writer) -> Next<'b>
        requires { CanGoOn self.old split }
        ensures {
            Ends pieces (Finishes (self.old, out.old) split) (self.new, out.new) result
        }
    {
        let it = &mut *split;
        let Some(arm) = it.left.next_arm() else {
            let original = Branch::of(&it.statement);
            return Step::Done(it.arms.take().write(&original, out));
        };

        let (at, others) = Cursor::of_arm(arm.body, it.shapes);
        it.shapes = others;
        let outer = out.open();
        if let Some(first) = it.first_arm {
            let jump = Task::GoTo(first + it.arms.len(), it.around.storages, it.fall);
            return Step::Call(jump, Frame::Arm(split, outer));
        }
        let inner = Task::Body(at, it.around, it.fall);
        Step::Call(inner, Frame::Arm(split, outer))
    }

    /// Moves the rest of a body to the only exit from the block before it, or copies it to each.
    #[inline(always)]
    fn move_rest(
        &mut self,
        from: Body<'b>,
        shapes: Measured<'b>,
        rest: Cursor<'b>,
        around: Around,
        fall: PointId,
        is_lent: bool,
        out: &mut Writer,
    ) -> Next<'b>
        requires inside { IsInside self.old.points around }
        requires ways { Charts self.old (CanPrecede around (first_in from) shapes rest fall) }
        requires rest { body_of rest.body ≢ Syntax.skip }
        ensures {
            WritesBody
              (self.old, out.old)
              around
              (first_in from ⨾ body_of rest.body)
              fall
              (self.new, out.new)
              result
        }
    {
        self.has_changed |= is_lent;
        self.has_lent |= is_lent;
        let moved = self.points.add_code(rest, around, Route::Move);
        let before_moved = Compound {
            from,
            shapes,
            around: Around {
                next: moved,
                ..around
            },
        };
        if self.can_jump_to(around.next) {
            return Step::Tail(Task::Compound(before_moved, fall));
        }
        Step::Call(
            Task::InBlock(before_moved, around.next),
            Frame::Then(Later::GoTo(around.next, around.storages, fall)),
        )
    }

    /// Writes the statement in a block that leads to `end`.
    fn in_block(&mut self, it: Compound<'b>, end: PointId, out: &mut Writer) -> Next<'b>
        requires { Pre (self.old, out.old) (Task.InBlock it end) }
        ensures { Does (self.old, out.old) (Task.InBlock it end) (self.new, out.new) result }
    {
        let outer = self.open(end, out);
        Step::Call(Task::Compound(it, end), Frame::Block(end, outer))
    }

    /// Writes a block that leads to `end`. It holds the statement and then the arms, each after a
    /// block that the copies of their test can exit from.
    fn outline(
        &mut self,
        it: Compound<'b>,
        arms: Outlined,
        end: PointId,
        out: &mut Writer,
    ) -> Next<'b>
        requires { Pre (self.old, out.old) (Task.Outline it arms end) }
        ensures {
            Does (self.old, out.old) (Task.Outline it arms end) (self.new, out.new) result
        }
    {
        let outer = self.open(end, out);
        Step::Call(Task::WithArms(it, arms, end), Frame::Block(end, outer))
    }

    fn with_arms(
        &mut self,
        it: Compound<'b>,
        arms: Outlined,
        fall: PointId,
        out: &mut Writer,
    ) -> Next<'b>
        requires { Pre (self.old, out.old) (Task.WithArms it arms fall) }
        ensures {
            Does (self.old, out.old) (Task.WithArms it arms fall) (self.new, out.new) result
        }
    {
        if arms.count == 0 {
            return Step::Tail(Task::Compound(it, fall));
        }

        let others = Outlined {
            count: arms.count - 1,
            ..arms
        };
        let last = others.first_arm + others.count;
        let last_arm = Later::Run(last, it.around.storages, fall);
        Step::Call(Task::Outline(it, others, last), Frame::Then(last_arm))
    }

    /// Copies the assignments up to a branch, and then its test.
    fn test(
        &mut self,
        mut at: Cursor<'b>,
        around: Around,
        test: Test,
        fall: PointId,
        out: &mut Writer,
    ) -> Next<'b>
        requires inside { IsInside self.old.points around × (test.join < count_of self.old.points) }
        requires knows { Knows self.old.points (HasTest around test (body_of at.body)) }
        requires tested { IsTested test.first_arm (body_of at.body) }
        requires ways { Charts self.old λ chart. CanTest chart at test }
        ensures {
            WritesBody
              (self.old, out.old)
              around
              (body_of at.body)
              fall
              (self.new, out.new)
              result
        }
    {
        'assignments: loop {
            let (statement, shapes) = at.take();
            if !points::is_assignment(&statement) {
                let inner = Around {
                    next: test.join,
                    ..around
                };
                let first_arm = Some(test.first_arm);
                return self.branch(statement, shapes.inside, inner, first_arm, fall, out);
            }
            out.push(&statement);
        }
    }

    fn open(&mut self, id: PointId, out: &mut Writer) -> BodyBuf
        ensures opens { Opens (state self.old out.old) (state self.new out.new) id }
        ensures outer { result ≡ out.old.body }
        ensures scoped { KeepsScope self.old self.new out.old out.new }
    {
        self.blocks.open(id);
        out.open()
    }

    /// Says whether the block's end can be reached.
    fn close_block(&mut self, id: PointId, goes_on: bool, outer: BodyBuf, out: &mut Writer) -> bool
        requires { IsInnermost self.old.blocks id }
        ensures emits {
            ClosesBlock
              (state self.old out.old)
              (state self.new out.new)
              (body_of outer)
              id goes_on result
        }
        ensures scoped { CopiesBody self.old self.new out.old out.new (body_of outer) }
    {
        out.close_block(outer);
        self.blocks.close(id) | goes_on
    }

    fn can_jump_to(&self, id: PointId) -> bool
        requires { id < count_of self.now.points }
        ensures { TellsJump self.now id result }
    {
        self.points.is_written_out(id) || self.blocks.leads_to(id)
    }
}

/// Takes the next statement, and writes it unless it is an exit or holds bodies.
fn copy_plain<'b>(at: &mut Cursor<'b>, out: &mut Writer) -> Option<(Kind, Measured<'b>)>
    requires { Follows any_exit at.old }
    ensures { CopiesNext at.old out.old result at.new out.new }
{
    let next = at.body.next();
    let Some(statement) = &next else {
        return None;
    };
    let kind = kind_of(statement);
    copy_as(kind, statement, out);
    Some((kind, at.shapes_of(statement)))
}

#[inline]
fn copy_as(kind: Kind, statement: &Statement<'_>, out: &mut Writer)
    ensures { CopiesAs kind (statement_of statement.now) out.old out.new }
{
    match kind {
        Kind::Straight | Kind::Ending => out.push(statement),
        Kind::Exit(_) | Kind::Compound => {}
    }
}

fn first_of<'b>(mut body: Body<'b>) -> Statement<'b>
    ensures { statement_of result ≡ first_in body }
{
    match body.next() {
        Some(first) => first,
        None => Statement::Unreachable,
    }
}
