// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The places in the source that control can go to.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir_optimizer.specs.Control.Cursors use Follows };
ghost {
  from Rattle.mir_optimizer.specs.Control.Leaving use
    ArmsObey, any_exit, leads_to_test, starts_copied
};
ghost {
  from Rattle.mir_optimizer.specs.Control.Points use
    Adds, AddsArms, AddsNext, ArmsFrom, HasTest, IsAssignment, IsBefore, IsCode, IsEarlier,
    IsInside, IsNode, IsOrdered, IsPlain, IsRouted, IsSatisfiable, IsScope, IsShortcut, IsStart,
    IsTarget, IsTested, IsTop, Knows, Routes, StartsNowhere, count_of
};
ghost {
  from Rattle.mir_optimizer.specs.Control.Scoped use
    AreScoped, BodyBelow, Count, KeepsPoints, anything, code_at, in_bodies, in_body
};
ghost {
  from Rattle.mir_optimizer.specs.Control.Ways use
    CanThread, FirstHasTarget, HasTarget, IsStored, OnlyLeadsTo, PlacesArms, Targets, Threads,
    is_written, route_at
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Writing use arm_bodies };
ghost {
  from Rattle.mir_optimizer.types use
    passes-control-points-Code as Code, passes-control-points-Node as Node,
    passes-control-points-Route as Route
};
ghost { from RattleLanguage.Syntax use skip };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from native.List use get_elem? as slice_get };

use super::cursor::Cursor;
use super::shapes::Shape;
use crate::table::at;
use crate::walk::Branch;
use base::checked;
use mir::{Body, Statement};

pub type PointId = u32;

/// It stands for the source's blocks and loops around a statement.
pub type ScopeId = u32;

/// The end of the function, and the scope around its body.
pub const NOWHERE: u32 = 0;

/// Where a body's end and its exits lead in the source, and how many `WithStorage`s it is in.
#[derive(Clone, Copy)]
pub struct Around {
    pub next: PointId,
    pub scope: ScopeId,
    pub storages: u32,
}

/// A branch whose arms have points of their own, with consecutive ids.
#[derive(Clone, Copy)]
pub struct Test {
    pub join: PointId,
    pub first_arm: PointId,
    pub arm_count: u32,
}

/// How the output goes to a point.
#[derive(Clone, Copy)]
pub enum Route {
    Jump,
    /// Likewise, but the statements there may gain from facts.
    Join,
    /// It writes all of the point's code.
    Move,
    /// It writes the code up to this branch, which then jumps to its arms.
    Test(Test),
}

#[derive(Drop)]
pub struct Code<'b> {
    pub at: Cursor<'b>,
    pub around: Around,
    pub route: Route,
}

#[derive(Drop)]
enum Node<'b> {
    Nowhere,
    Start(Code<'b>),
    /// Of a loop with this body.
    Top(Body<'b>, Around),
    /// Where the innermost block or loop leads, and the scope around it.
    Scope(PointId, ScopeId),
}

/// Points and scopes share their ids. Each refers only to earlier ones, and never changes.
#[derive(Drop)]
pub struct Points<'b> {
    nodes: Vec<Node<'b>>,
}

impl<'b> Points<'b> {
    pub fn new() -> Self
        ensures reading { IsSatisfiable result × Knows result StartsNowhere }
        ensures ids { IsOrdered result × (0 < count_of result) }
        ensures scoped { (count : Count) → AreScoped count result }
        ensures route { route_at result.nodes 0 ≡ Route.Jump }
    {
        let mut points = Points { nodes: Vec::new() };
        points.add(Node::Nowhere);
        points
    }

    pub fn add_code(&mut self, at: Cursor<'b>, around: Around, route: Route) -> PointId
        requires plain { IsPlain route }
        requires inside { IsBefore (count_of self.old) around }
        ensures adds {
            AddsNext self.old self.new result (IsStart result around (body_of at.body))
        }
        ensures scoped { KeepsPoints self.old self.new (in_body (body_of at.body)) anything }
        ensures stored {
            IsStored self.new.nodes result
              (record { at = at; around = around; route = route })
        }
    {
        self.add(Node::Start(Code { at, around, route }))
    }

    /// A new point for the end of a body, which has no code to write.
    pub fn add_end(&mut self, around: Around, route: Route) -> PointId
        requires plain { IsPlain route }
        requires inside { IsBefore (count_of self.old) around }
        ensures adds { AddsNext self.old self.new result (IsStart result around skip) }
        ensures scoped { KeepsPoints self.old self.new anything anything }
        ensures route { route_at self.new.nodes result ≡ route }
    {
        self.add_code(Cursor::empty(), around, route)
    }

    pub fn add_test(&mut self, at: Cursor<'b>, around: Around, test: Test) -> PointId
        requires knows { Knows self.old (HasTest around test (body_of at.body)) }
        requires inside { IsBefore (count_of self.old) around }
        requires test {
            (test.join < count_of self.old) × IsTested test.first_arm (body_of at.body)
        }
        ensures adds {
            AddsNext self.old self.new result (IsStart result around (body_of at.body))
        }
        ensures scoped { KeepsPoints self.old self.new (in_body (body_of at.body)) anything }
        ensures stored {
            IsStored self.new.nodes result
              (record { at = at; around = around; route = Route.Test test })
        }
    {
        self.add(Node::Start(Code {
            at,
            around,
            route: Route::Test(test),
        }))
    }

    pub fn add_top(&mut self, body: Body<'b>, around: Around) -> PointId
        requires { IsBefore (count_of self.old) around }
        ensures adds {
            AddsNext self.old self.new result (IsTop result around (body_of body))
        }
        ensures scoped { KeepsPoints self.old self.new anything anything }
        ensures route { route_at self.new.nodes result ≡ Route.Jump }
    {
        self.add(Node::Top(body, around))
    }

    pub fn add_scope(&mut self, target: PointId, outer: ScopeId) -> ScopeId
        requires { (target < count_of self.old) × (outer < count_of self.old) }
        ensures adds { AddsNext self.old self.new result (IsScope result target outer) }
        ensures scoped { KeepsPoints self.old self.new anything anything }
        ensures stored { slice_get self.new.nodes result ≡ Some (Node.Scope target outer) }
    {
        self.add(Node::Scope(target, outer))
    }

    /// Gives points to the arms of the branch that is to be threaded, and finds what follows it.
    pub fn thread(&mut self, rest: &Cursor<'b>, around: Around) -> Option<(Test, Cursor<'b>)>
        requires inside { IsBefore (count_of self.old) around }
        requires test { CanThread rest.now }
        ensures adds {
            MatchOption result (self.new ≡ self.old) λ it.
              AddsArms self.old self.new around (body_of rest.now.body) (body_of it.1.body) it.0
        }
        ensures scoped {
            KeepsPoints self.old self.new
              (in_body (body_of rest.now.body))
              λ count. IfSome result λ it. BodyBelow count (body_of it.1.body)
        }
        ensures ways { IfSome result λ it. Threads self.new around rest.now it.1 it.0 }
    {
        if !rest.starts_copied() {
            return None;
        }
        let mut after = rest.copy();
        let test = self.add_arms(&mut after, around);
        Some((test, after))
    }

    /// Moves `at` past the branch.
    fn add_arms(&mut self, at: &mut Cursor<'b>, around: Around) -> Test
        requires inside { IsBefore (count_of self.old) around }
        requires test { leads_to_test (body_of at.old.body) ≡ true }
        requires shapes { Follows any_exit at.old × (starts_copied at.old.shapes.now ≡ true) }
        ensures adds {
            AddsArms self.old self.new around (body_of at.old.body) (body_of at.new.body) result
        }
        ensures scoped {
            KeepsPoints self.old self.new
              (in_body (body_of at.old.body))
              (in_body (body_of at.new.body))
        }
        ensures ways { Threads self.new around at.old at.new result }
    {
        let (statement, shapes) = 'assignments: loop {
            let next = at.take();
            if !is_assignment(&next.0) {
                break next;
            }
        };

        let join = self.add_code(at.copy(), around, Route::Join);
        let first_arm = self.len();
        self.add_each(
            Branch::of(&statement),
            shapes.inside,
            Around {
                next: join,
                ..around
            },
        );
        Test {
            join,
            first_arm,
            arm_count: self.len() - first_arm,
        }
    }

    fn add_each(&mut self, mut branch: Branch<'b>, shapes: &'b [Shape], around: Around)
        requires inside { IsBefore (count_of self.old) around }
        requires shapes { ArmsObey any_exit (arm_bodies branch) shapes.now }
        ensures adds {
            Adds self.old self.new (ArmsFrom (count_of self.old) around (arm_bodies branch))
        }
        ensures count { count_of self.new ≡ count_of self.old + length (arm_bodies branch) }
        ensures scoped {
            KeepsPoints self.old self.new (in_bodies (arm_bodies branch)) anything
        }
        ensures ways { PlacesArms self.old self.new around (arm_bodies branch) shapes.now }
    {
        let mut left = shapes;
        while let Some(arm) = branch.next_arm() {
            let (at, others) = Cursor::of_arm(arm.body.clone(), left);
            self.add(Node::Start(Code {
                at,
                around,
                route: Route::Jump,
            }));
            left = others;
        }
    }

    fn add(&mut self, node: Node<'b>) -> u32
        requires earlier { IsEarlier (count_of self.old) node }
        requires routes { Knows self.old (Routes node) }
        ensures id { result ≡ count_of self.old }
        ensures count { count_of self.new ≡ result + 1 }
        ensures adds { Adds self.old self.new (IsNode result node) }
        ensures scoped { KeepsPoints self.old self.new (in_body (code_at node)) anything }
        ensures stored { slice_get self.new.nodes result ≡ Some node }
    {
        let id = self.len();
        self.nodes.push(node);
        id
    }

    fn len(&self) -> u32
        ensures { result ≡ count_of self.now }
    {
        checked::to_u32(self.nodes.len())
    }

    /// Where an exit goes.
    pub fn target(&self, scope: ScopeId, depth: u32) -> PointId
        requires ordered { IsOrdered self.now }
        requires target { HasTarget self.now scope depth }
        ensures knows {
            (result < count_of self.now) × Knows self.now (IsTarget result scope depth)
        }
        ensures found { Targets self.now.nodes scope depth result }
    {
        let (mut inner, mut left) = (scope, depth);
        'scopes: loop {
            let Node::Scope(innermost, outer) = self.node(inner) else {
                unreachable!()
            };
            if left == 0 {
                return *innermost;
            }
            inner = *outer;
            left -= 1;
        }
    }

    /// Where a body leads, if it does nothing else.
    pub fn shortcut(&self, mut body: Body<'b>, around: Around) -> Option<PointId>
        requires inside { IsInside self.now around }
        requires target { FirstHasTarget self.now around (body_of body) }
        ensures knows {
            IfSome result λ id.
              (id < count_of self.now) × Knows self.now (IsShortcut id around (body_of body))
        }
        ensures found {
            MatchOption result
              (body_of body ≢ skip)
              (OnlyLeadsTo self.now around (body_of body))
        }
    {
        let Some(statement) = body.next() else {
            return Some(around.next);
        };
        let Statement::Exit(depth) = &statement else {
            return None;
        };

        // Code that has moved to its one exit must stay in one copy.
        let target = self.target(around.scope, *depth);
        if let Route::Move = self.route(target) {
            return None;
        }
        Some(target)
    }

    /// The code at a point.
    pub fn code(&self, id: PointId) -> Code<'b>
        requires ordered { IsOrdered self.now }
        requires stored { (code : Code) × IsStored self.now.nodes id code }
        ensures code {
            Knows self.now (IsCode id result)
            × IsInside self.now result.around
            × IsRouted (count_of self.now) result.route (body_of result.at.body)
        }
        ensures scoped {
            (count : Count) → AreScoped count self.now → BodyBelow count (body_of result.at.body)
        }
        ensures copies {
            (code : Code)
            → IsStored self.now.nodes id code
            → (result.around ≡ code.around)
              × (result.route ≡ code.route)
              × (result.at.body ≡ code.at.body)
              × (result.at.shapes.now ≡ code.at.shapes.now)
        }
    {
        let Node::Start(code) = self.node(id) else {
            unreachable!()
        };
        Code {
            at: code.at.copy(),
            around: code.around,
            route: code.route,
        }
    }

    pub fn is_written_out(&self, id: PointId) -> bool
        requires { id < count_of self.now }
        ensures { result ≡ is_written (route_at self.now.nodes id) }
    {
        matches!(self.route(id), Route::Move | Route::Test(_))
    }

    fn route(&self, id: PointId) -> Route
        requires { id < count_of self.now }
        ensures { result ≡ route_at self.now.nodes id }
    {
        match self.node(id) {
            Node::Start(code) => code.route,
            _ => Route::Jump,
        }
    }

    fn node(&self, id: u32) -> &Node<'b>
        requires { id < count_of self.now }
        ensures { slice_get self.now.nodes id ≡ Some result.now }
    {
        at(self.nodes.as_slice(), id as usize)
    }
}

pub fn is_assignment(statement: &Statement<'_>) -> bool
    ensures { IsAssignment result (statement_of statement.now) }
{
    matches!(statement, Statement::Assign(..))
}
