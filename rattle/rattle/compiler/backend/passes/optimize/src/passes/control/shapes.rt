// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Measures how control leaves each statement, and picks the tests to thread.
//!
//! The counts of edges are a heuristic. If one is wrong, the rewrite copies more than it should.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir_optimizer.specs.Control.Leaving use Obeys, Split, has_shape, no_exit };
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsScoped };
ghost { from Rattle.mir_optimizer.specs.Traversal.Taming use IsTame };

use crate::reads::add_reads;
use crate::table::Table;
use crate::uses::is_removable;
use crate::walk::{Branch, is_jump};
use limits::{MAX_THREADED_COPIES, MAX_THREADED_STATEMENTS};
use mir::{Body, Local, Operand, Rvalue, Statement};
use stack::{Machine, Step};

/// There is one for each statement that holds a body, and for each arm, in the order that they start.
#[derive(Clone, Copy)]
pub struct Shape {
    /// How many shapes are inside this one. They follow it.
    pub inside: u32,
    /// From how many places control reaches what follows. An exit from a loop counts twice.
    pub edges: u32,
    /// A block has an exit that isn't its last step.
    pub needs_block: bool,
    /// A block has an exit from a `WithStorage`, into which no code may move.
    pub is_pinned: bool,
    /// A branch should be copied to each edge before it, where its test may be constant.
    pub is_copied: bool,
}

pub const PLAIN: Shape = Shape {
    inside: 0,
    edges: 0,
    needs_block: false,
    is_pinned: false,
    is_copied: false,
};

impl Shape {
    pub fn has_one_exit(self) -> bool {
        self.edges == 1 && self.needs_block && !self.is_pinned
    }
}

/// The shape of a statement or an arm, and those inside it.
#[derive(Clone, Copy)]
pub struct Measured<'s> {
    pub own: Shape,
    pub inside: &'s [Shape],
}

/// Also gives the shapes that follow.
#[inline]
pub fn split_first<'s>(shapes: &'s [Shape]) -> (Measured<'s>, &'s [Shape])
    requires { Split shapes.now }
    ensures parts { shapes.now ≡ result.0.own ∷ (result.0.inside.now ++ result.1.now) }
    ensures count { result.0.own.inside ≡ length result.0.inside.now }
{
    let own = shapes[0];
    let (inside, after) = shapes[1..].split_at(own.inside as usize);
    (Measured { own, inside }, after)
}

#[inline]
pub fn is_compound(statement: &Statement<'_>) -> bool
    ensures { result ≡ has_shape (statement_of statement.now) }
{
    matches!(
        statement,
        Statement::WithStorage(..)
            | Statement::WithWitness(..)
            | Statement::Cond(..)
            | Statement::Switch(..)
            | Statement::Block(_)
            | Statement::Loop(_)
    )
}

pub fn measure(body: Body<'_>, local_count: u32, threads: bool) -> Table<Shape>
    requires locals { IsScoped local_count (body_of body) }
    requires tame { IsTame 0 (body_of body) }
    ensures { Obeys no_exit (body_of body) result }
{
    let mut measurer = Measurer {
        threads,
        shapes: Table::with_room(local_count / 2),
        targets: Table::with_room(16),
        loops: 0,
        decided_in: Table::filled(local_count, 0),
        reads: Table::new(),
    };
    stack::run(&mut measurer, whole(body, ALONE));

    let Measurer { shapes, .. } = measurer;
    shapes
}

/// A block or a loop that is open, how many loops are around it, and what its exits have shown.
#[derive(Clone, Copy)]
struct Target {
    loops: u32,
    shape: Shape,
}

/// Counts of the innermost blocks and loops.
#[derive(Clone, Copy)]
struct Nest {
    /// Those that end where the body does.
    ending: u32,
    /// Those that are inside the innermost `WithStorage`.
    near: u32,
}

const ALONE: Nest = Nest { ending: 0, near: 0 };

impl Nest {
    fn deeper(self, is_block: bool) -> Nest
        requires { (self.ending + 1 < 2 ^ 32) × (self.near + 1 < 2 ^ 32) }
        ensures ending { result.ending ≡ cond is_block (self.ending + 1) 0 }
        ensures near { result.near ≡ self.near + 1 }
    {
        Nest {
            ending: if is_block { self.ending + 1 } else { 0 },
            near: self.near + 1,
        }
    }
}

/// The last statement with a shape.
#[derive(Clone, Copy)]
struct Candidate {
    number: u32,
    edges: u32,
    /// How many assignments have followed it.
    count: u32,
}

#[derive(Drop)]
struct Measurer {
    threads: bool,
    shapes: Table<Shape>,
    targets: Table<Target>,
    loops: u32,
    /// For each local, how many shapes had started when it was last set to a constant or tested.
    decided_in: Table<u32>,
    reads: Table<Local>,
}

/// What is left of a body. Measuring it gives the body's edges.
#[derive(Drop)]
struct Rest<'b> {
    body: Body<'b>,
    nest: Nest,
    /// The edges of the last statement, or 1 if there is none yet.
    edges: u32,
    candidate: Option<Candidate>,
}

fn whole(body: Body<'_>, nest: Nest) -> Rest<'_>
    ensures { result ≡ record { body = body; nest = nest; edges = 1; candidate = None } }
{
    Rest {
        body,
        nest,
        edges: 1,
        candidate: None,
    }
}

/// A shape that has started.
#[derive(Clone, Copy)]
struct Open {
    number: u32,
    is_copied: bool,
}

/// A statement's shape, and the rest of the body around it.
#[derive(Drop)]
struct Outer<'b> {
    opened: Open,
    body: Body<'b>,
    nest: Nest,
}

/// What is left of a branch.
#[derive(Drop)]
struct Arms<'b> {
    branch: Branch<'b>,
    nest: Nest,
    /// The sum over the earlier arms.
    edges: u32,
    outer: Outer<'b>,
}

#[derive(Drop)]
enum Frame<'b> {
    /// With how many blocks end where it does.
    Block(Outer<'b>, u32),
    /// With how many loops are around it.
    Loop(Outer<'b>, u32),
    Storage(Outer<'b>),
    Arm(Open, Box<Arms<'b>>),
}

type Next<'b> = Step<Rest<'b>, Frame<'b>, u32>;

impl<'b> Machine<Rest<'b>> for Measurer {
    ghost { from Rattle.mir_optimizer.specs.Control.Measurer use measuring };
    ghost { from Rattle.stack.specs.Machine use lifted };
    ghost { from Rattle.stack.specs.Pieces use in_pieces };

    type Frame = Frame<'b>;

    type Value = u32;

    ghost contract = { lifted (in_pieces measuring) };

    #[inline(always)]
    fn start(&mut self, task: Rest<'b>) -> Next<'b> {
        self.rest(task)
    }

    #[inline(always)]
    fn resume(&mut self, frame: Frame<'b>, edges: u32) -> Next<'b> {
        match frame {
            Frame::Block(outer, ending) => self.end_block(outer, ending, edges),
            Frame::Loop(outer, loops) => self.end_loop(outer, loops),
            Frame::Storage(outer) => self.end_plain(outer, edges.min(1)),
            Frame::Arm(opened, arms) => self.end_arm(opened, arms, edges),
        }
    }
}

impl Measurer {
    ghost { from Rattle.mir.specs.Bodies use statement_of };
    ghost { from Rattle.mir.specs.Meaning use operand_of };
    ghost { from Rattle.mir_optimizer.specs.Control.Leaving use has_shape };
    ghost {
      from Rattle.mir_optimizer.specs.Control.Measurer use
        After, Begins, CanBegin, CanBranch, CanEnd, Closes, EndsArms, EndsPlain, IsDone,
        IsDoneAfter, IsReady, Leads, Opens, OpensScope, Resumes, Then
    };
    ghost {
      from Rattle.mir_optimizer.specs.Control.Shapes use
        CanMeasureStatement, IsNested, Leaves, MarksExit, NeedsBlocks, Notes, Passes, local_count
    };
    ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use IsAllowed, NamesOnly, below };
    ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use IsBranch };
    ghost { from Rattle.mir_optimizer.types use passes-control-shapes-Frame as Frame };
    ghost { from Rattle.stack.types use step-Step as Step };
    ghost { from RattleLemmas.Tests use IsTrue };
    ghost { from RattleLemmas.Options use MatchOption };
    ghost { from RattleLanguage.Options use is_some };

    /// Measures as far as the first statement with a shape.
    #[inline(always)]
    fn rest<'b>(&mut self, mut rest: Rest<'b>) -> Next<'b>
        requires { IsReady self.old rest }
        ensures { Leads (IsDone self.old rest) self.new result }
    {
        'statements: loop {
            if let Some(step) = self.statement(&mut rest) {
                return step;
            }
        }
    }

    /// Takes one statement. It gives `None` after a leaf, when the caller goes on to the next.
    fn statement<'b>(&mut self, rest: &mut Rest<'b>) -> Option<Next<'b>>
        requires { IsReady self.old rest.old }
        ensures {
            MatchOption result
              (Leads (IsDone self.old rest.old) self.new (Step.Tail rest.new))
              (Leads (IsDone self.old rest.old) self.new)
        }
    {
        let next = rest.body.next();
        let Some(statement) = &next else {
            return Some(Step::Done(rest.edges));
        };
        if is_compound(statement) {
            let later = Rest {
                body: rest.body.clone(),
                nest: rest.nest,
                edges: rest.edges,
                candidate: rest.candidate,
            };
            return Some(self.compound(statement, later));
        }
        rest.edges = !is_jump(statement) as u32;
        rest.candidate = self.leaf(statement, rest.nest, rest.candidate);
        None
    }

    fn leaf(
        &mut self,
        leaf: &Statement<'_>,
        nest: Nest,
        candidate: Option<Candidate>,
    ) -> Option<Candidate>
        requires leaf { has_shape (statement_of leaf.now) ≡ false }
        requires statement { CanMeasureStatement self.old (statement_of leaf.now) }
        ensures leaves { Leaves self.old self.new nest (statement_of leaf.now) }
        ensures passes { Passes candidate result (statement_of leaf.now) }
    {
        self.leave(leaf, nest);
        self.pass(candidate, leaf)
    }

    #[inline(always)]
    fn compound<'b>(&mut self, statement: &Statement<'b>, rest: Rest<'b>) -> Next<'b>
        requires { CanBegin self.old (statement_of statement.now) rest }
        ensures {
            Leads (IsDoneAfter self.old (statement_of statement.now) rest) self.new result
        }
    {
        let (outer, nest) = self.begin(statement, rest);
        match statement {
            Statement::Block(inner) => {
                let body = whole(inner.clone(), self.open_scope(nest, true));
                Step::Call(body, Frame::Block(outer, nest.ending))
            }
            Statement::Loop(inner) => {
                let loops = self.loops;
                self.loops = loops.saturating_add(1);
                let body = whole(inner.clone(), self.open_scope(nest, false));
                Step::Call(body, Frame::Loop(outer, loops))
            }
            Statement::WithStorage(_, _, inner) => {
                Step::Call(whole(inner.clone(), ALONE), Frame::Storage(outer))
            }
            Statement::Cond(test, ..) | Statement::Switch(test, ..) => {
                self.decide_test(*test);
                self.arms(Box::new(Arms {
                    branch: Branch::of(statement),
                    nest,
                    edges: 0,
                    outer,
                }))
            }
            _ => unreachable!(),
        }
    }

    /// Starts the statement's shape. It also gives the statement's `Nest`.
    #[inline(always)]
    fn begin<'b>(&mut self, statement: &Statement<'b>, rest: Rest<'b>) -> (Outer<'b>, Nest)
        requires { CanBegin self.old (statement_of statement.now) rest }
        ensures {
            Begins self.old self.new (statement_of statement.now) rest result.0 result.1
        }
    {
        let is_copied = self.is_worth_copying(rest.candidate, statement);
        let Rest { body, nest, .. } = rest;
        let is_last = body.is_empty();
        let ending = if is_last & !is_copied { nest.ending } else { 0 };
        let opened = self.open_shape(is_copied);
        (Outer { opened, body, nest }, Nest { ending, ..nest })
    }

    /// For a block or a loop. It gives the `Nest` of its body.
    fn open_scope(&mut self, nest: Nest, is_block: bool) -> Nest
        requires { IsNested self.old nest }
        ensures { OpensScope self.old self.new nest is_block result }
    {
        self.targets.push(Target {
            loops: self.loops,
            shape: PLAIN,
        });
        nest.deeper(is_block)
    }

    #[inline(always)]
    fn end_block<'b>(&mut self, outer: Outer<'b>, ending: u32, at_end: u32) -> Next<'b>
        requires { Resumes self.old (Frame.Block outer ending) }
        ensures { Leads (After self.old (Frame.Block outer ending)) self.new result }
    {
        let shape = self.targets.pop().unwrap().shape;
        if shape.is_pinned {
            self.need_blocks(ending);
            return self.end(outer, Shape { edges: 1, ..shape });
        }
        let edges = at_end.saturating_add(shape.edges);
        self.end(outer, Shape { edges, ..shape })
    }

    #[inline(always)]
    fn end_loop<'b>(&mut self, outer: Outer<'b>, loops: u32) -> Next<'b>
        requires { Resumes self.old (Frame.Loop outer loops) }
        ensures { Leads (After self.old (Frame.Loop outer loops)) self.new result }
    {
        self.targets.pop().unwrap();
        self.loops = loops;
        self.end_plain(outer, 0)
    }

    #[inline(always)]
    fn arms<'b>(&mut self, mut arms: Box<Arms<'b>>) -> Next<'b>
        requires { CanBranch self.old arms }
        ensures { Leads (EndsArms self.old arms) self.new result }
    {
        let Some(arm) = arms.branch.next_arm() else {
            let Arms { edges, outer, .. } = Box::into_inner(arms);
            return self.end_plain(outer, edges);
        };
        let opened = self.open_shape(false);
        Step::Call(whole(arm.body.clone(), arms.nest), Frame::Arm(opened, arms))
    }

    #[inline(always)]
    fn end_arm<'b>(&mut self, opened: Open, mut arms: Box<Arms<'b>>, edges: u32) -> Next<'b>
        requires { Resumes self.old (Frame.Arm opened arms) }
        ensures { Leads (After self.old (Frame.Arm opened arms)) self.new result }
    {
        self.close(opened, Shape { edges, ..PLAIN });
        arms.edges = arms.edges.saturating_add(edges);
        self.arms(arms)
    }

    #[inline(always)]
    fn end_plain<'b>(&mut self, outer: Outer<'b>, edges: u32) -> Next<'b>
        requires { CanEnd self.old outer }
        ensures { Leads (Then (EndsPlain self.old outer.opened) outer) self.new result }
    {
        self.end(outer, Shape { edges, ..PLAIN })
    }

    /// Closes the statement's shape, and goes on after it.
    #[inline(always)]
    fn end<'b>(&mut self, outer: Outer<'b>, shape: Shape) -> Next<'b>
        requires { CanEnd self.old outer }
        ensures {
            Leads
              (Then (Closes self.old self.old.targets outer.opened shape) outer)
              self.new result
        }
    {
        let Outer { opened, body, nest } = outer;
        self.close(opened, shape);

        let edges = shape.edges;
        let candidate = if opened.is_copied | (edges < 2) | !self.threads {
            None
        } else {
            Some(Candidate {
                number: opened.number,
                edges,
                count: 0,
            })
        };
        Step::Tail(Rest {
            body,
            nest,
            edges,
            candidate,
        })
    }

    fn open_shape(&mut self, is_copied: bool) -> Open
        ensures { Opens self.old self.new result × (result.is_copied ≡ is_copied) }
    {
        let number = self.shapes.push(PLAIN);
        Open { number, is_copied }
    }

    fn close(&mut self, opened: Open, shape: Shape)
        requires { opened.number < length self.old.shapes }
        ensures { Closes self.old self.old.targets opened shape self.new }
    {
        let (inside, is_copied) = (self.shapes.len() - opened.number - 1, opened.is_copied);
        let closed = Shape {
            inside,
            is_copied,
            ..shape
        };
        self.shapes.put(opened.number, closed);
    }

    fn leave(&mut self, leaf: &Statement<'_>, nest: Nest)
        requires leaf { has_shape (statement_of leaf.now) ≡ false }
        requires statement { CanMeasureStatement self.old (statement_of leaf.now) }
        ensures { Leaves self.old self.new nest (statement_of leaf.now) }
    {
        if let Statement::Exit(depth) = leaf {
            self.exit(*depth, nest);
        }
    }

    fn exit(&mut self, depth: u32, nest: Nest)
        requires { depth < length self.old.targets }
        ensures { MarksExit self.old self.new nest depth }
    {
        let index = self.targets.from_end(depth);
        let Target { loops, mut shape } = self.targets.item(index);
        shape.edges = shape
            .edges
            .saturating_add(if self.loops > loops { 2 } else { 1 });
        shape.needs_block |= depth >= nest.ending;
        shape.is_pinned |= depth >= nest.near;
        self.targets.put(index, Target { loops, shape });
    }

    /// For this many of the innermost blocks.
    fn need_blocks(&mut self, count: u32)
        requires { count ≤ length self.old.targets }
        ensures { NeedsBlocks self.old self.new count }
    {
        for depth in 0..count {
            let index = self.targets.from_end(depth);
            let Target { loops, shape } = self.targets.item(index);
            let shape = Shape {
                needs_block: true,
                ..shape
            };
            self.targets.put(index, Target { loops, shape });
        }
    }

    fn decide_test(&mut self, test: Operand)
        requires { IsAllowed (below (local_count self.old)) (operand_of test) }
        ensures { Notes self.old self.new }
    {
        if let Operand::Copy(tested) = test {
            self.decide(tested);
        }
    }

    fn decide(&mut self, local: Local)
        requires { local < local_count self.old }
        ensures { Notes self.old self.new }
    {
        let started = self.shapes.len();
        self.decided_in.put(local, started);
    }

    /// Goes past a leaf. Only a few assignments may lie between a statement and the test that it decides.
    fn pass(&mut self, candidate: Option<Candidate>, leaf: &Statement<'_>) -> Option<Candidate>
        requires { NamesOnly (below (local_count self.old)) (statement_of leaf.now) }
        ensures notes { Notes self.old self.new }
        ensures passes { Passes candidate result (statement_of leaf.now) }
    {
        let Statement::Assign(target, rvalue) = leaf else {
            return None;
        };
        if let Rvalue::Operand(Operand::Constant(..)) = rvalue {
            self.decide(*target);
        }

        let found = candidate?;
        if found.count >= MAX_THREADED_STATEMENTS || !is_removable(rvalue) {
            return None;
        }

        if self.reads_decided(leaf, found.number) {
            self.decide(*target);
        }
        let count = found.count + 1;
        Some(Candidate { count, ..found })
    }

    /// Whether the leaf reads one local, which was decided since that shape started.
    fn reads_decided(&mut self, leaf: &Statement<'_>, number: u32) -> bool
        requires { NamesOnly (below (local_count self.old)) (statement_of leaf.now) }
        ensures { Notes self.old self.new }
    {
        self.reads.truncate(0);
        add_reads(leaf, &mut self.reads);
        self.reads.len() == 1 && self.decided_in.item(self.reads.item(0)) > number
    }

    /// Whether the statement is a branch that is to be copied into the candidate.
    fn is_worth_copying(&self, candidate: Option<Candidate>, statement: &Statement<'_>) -> bool
        requires { NamesOnly (below (local_count self.now)) (statement_of statement.now) }
        ensures {
            IsTrue result → (is_some candidate ≡ true) × IsBranch (statement_of statement.now)
        }
    {
        let Some(found) = candidate else {
            return false;
        };
        let (Statement::Cond(Operand::Copy(tested), _, _)
        | Statement::Switch(Operand::Copy(tested), _, _)) = statement
        else {
            return false;
        };

        let size = Branch::of(statement)
            .len()
            .saturating_add(found.count as usize);
        self.decided_in.item(*tested) > found.number
            && size.saturating_mul(found.edges as usize) <= MAX_THREADED_COPIES
    }
}
