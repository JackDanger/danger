// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writing a function.

mod handles;

ghost {
  from Rattle.body.specs.Internal.Building use AddsArms, IsBuilding, arm_span, has_body, starts_of
};
ghost { from Rattle.body.specs.Internal.Linking use IsLinked };
ghost { from Rattle.body.specs.Internal.Ranking use IsRanked };
ghost { from Rattle.body.specs.Writer.Levels use has_otherwise, level_of };
ghost { from Rattle.body.specs.Ranges use IsInside };
ghost {
  from Rattle.body.types use
    builder-Level as Level, builder-Unfinished as Unfinished, handle-Variable as Variable
};
ghost { from RattleLemmas.Quantifiers use All, Contains };
ghost { from native.List use get_or };
ghost { from std.List use IsPrefix, map };
ghost { from std.Option use get_or as unwrap_or };

use crate::function::{Node, Tables};
use crate::handle::Extent;
use crate::{
    Arm, Arms, Await, Body, Declaration, Function, Note, Operand, Place, Places, Point, Site,
    Statement, Step, Variable, Variables,
};
use base::checked::to_u32;
use types::{Generics, Table, Ty};

/// The kind of an open statement.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Level {
    Scope,
    Branch { has_otherwise: bool },
    Switch { has_otherwise: bool },
    Block,
    Loop,
    Await,
}

/// A statement that lacks its bodies.
#[derive(Clone, Copy)]
pub(crate) enum Unfinished {
    Scope,
    Branch(Operand),
    Switch(Place),
    Block,
    Loop,
    Await(Await),
}

#[derive(Clone, Copy)]
struct Open {
    statement: Unfinished,
    point: u32,
    /// How many of `arm_starts` belong to the statements around it.
    outer_arms: usize,
}

/// Writes a function from top to bottom. Its contracts ask that each `begin` has its end.
#[derive(Drop)]
pub(crate) struct Builder {
    tables: Tables,
    /// Empty tables, from recycled functions.
    spare: Vec<Tables>,
    /// Outermost first.
    open: Vec<Open>,
    /// With each arm's keys.
    arm_starts: Vec<(u32, Extent)>,
    body_end: Option<u32>,
    /// For each place, the highest rank of a step from it.
    highest: Vec<u64>,
    ghost is_building: {
        (IsBuilding tables spare «open» arm_starts body_end)
    },
    ghost is_linked: { IsLinked tables.places },
    ghost is_ranked: { IsRanked tables.places.entries highest },
    ghost has_few_points: { length tables.nodes ≤ 4294967295 },
}

impl Builder {
    ghost {
      from Rattle.body.specs.Internal.Progress use
        AreAwaits, CanComplete, arming, beginning, canceling, completing, nothing_yet, progress,
        seeing, writing
    };
    ghost { from Rattle.body.specs.Writer.Fitting use IsRanged, Keeps, Nothing, UnfinishedIn };
    ghost { from Rattle.body.specs.Writer.Leading use IsLed, targets_in };
    ghost { from Rattle.body.specs.Writer.Levels use has_body };
    ghost { use Rattle.body.specs.Ranges as Ranges };
    ghost {
      from Rattle.body.specs.Ranges use
        AwaitIn, CanStart, HasType, IsInRange, IsInside, StatementIn, StepIn, targets_needed
    };
    ghost { from Rattle.types.specs.Table use Has };
    ghost { from Rattle.body.specs.Writer.Planning use HasItsAwaits };
    ghost { from Rattle.body.specs.Storage use stored, within };
    ghost {
      from Rattle.body.specs.Writer.Seeing use
        AreVisible, Extends, IsEntered, IsLeft, IsSeen, KeepsPoints, Scopes, Stands, index_in,
        named_when_begun, unscoped
    };
    ghost { from Rattle.body.specs.Typing use IsScoped, named_by, on_path };
    ghost { from Rattle.body.types use handle-Variable as Variable };
    ghost { from Rattle.types.specs.Checks.Kinds use World };
    ghost {
      from Rattle.body.specs.Writer.Writing use
        ClosesOne, HasPlace, HasVariable, declaring, flagging, seen, viewed, with_places
    };
    ghost { from Rattle.body.types use builder-Unfinished as Unfinished };
    ghost { from RattleLemmas.Quantifiers use Contains };
    ghost { from RattleLemmas.Lists use first? as slice_first, is_empty as slice_is_empty };
    ghost { from native.List use get_elem? as slice_get };
    ghost { from std.List use IsPrefix, map };
    ghost { from RattleLemmas.Options use IsSomeAnd };
    ghost { from std.Option use get_or as unwrap_or };
    ghost { from Rattle.body.types use builder-Level as Level };

    pub fn new() -> Self
        ensures progress { progress result ≡ nothing_yet }
        ensures ranged { (terms : ℕ) → IsRanged (viewed result) terms }
        ensures led { IsLed (viewed result) }
        ensures seen { (parameters : ℕ) → IsSeen (viewed result) (unscoped parameters) }
    {
        Builder {
            tables: Tables::new(),
            spare: Vec::new(),
            open: Vec::new(),
            arm_starts: Vec::new(),
            body_end: None,
            highest: Vec::new(),
        }
    }

    /// The first `parameter_count` variables are the parameters. The builder can then be used again.
    pub(crate) fn build(
        &mut self,
        table: Table,
        generics: Generics,
        parameter_count: u32,
        result_ty: Ty,
    ) -> Function
        requires { (seen self.old).opened ≡ [] }
        ensures table { result.table ≡ table }
        ensures generics { result.generics ≡ generics }
        ensures parameter_count { result.parameter_count ≡ parameter_count }
        ensures returns { result.result ≡ result_ty }
        ensures tables { result.tables ≡ self.old.tables }
        ensures body {
            result.body.field-0.end ≡ unwrap_or self.old.body_end (length self.old.tables.nodes)
        }
        ensures awaits {
            AreAwaits (progress self.old) → HasItsAwaits (stored result.tables) result.body
        }
        ensures in_range {
            IsRanged (viewed self.old) (length table.entries)
            → (parameter_count ≤ (seen self.old).variables) × Has table result_ty
            → 0 < length self.old.tables.nodes
            → IsInRange result
        }
        ensures starts { IsLed (viewed self.old) → CanStart result }
        ensures scoped {
            (declared : List Variable)
            → IsSeen (viewed self.old) (record (unscoped parameter_count) { declared = declared })
            → (world : World) → IsScoped world result
        }
        ensures progress { progress self.new ≡ nothing_yet }
        ensures ranged { (terms : ℕ) → IsRanged (viewed self.new) terms }
        ensures led { IsLed (viewed self.new) }
        ensures seen { (parameters : ℕ) → IsSeen (viewed self.new) (unscoped parameters) }
    {
        let body = Body(Extent {
            start: 0,
            end: self.body_end.unwrap_or(self.next_point().0),
        });

        // A handle one past the last has to fit too.
        to_u32(self.tables.declarations.len());
        to_u32(self.tables.places.entries.len());

        let next = match self.spare.pop() {
            Some(spare) => spare,
            None => Tables::new(),
        };
        let tables = std::mem::replace(&mut self.tables, next);
        self.arm_starts.clear();
        self.body_end = None;
        self.highest.clear();
        Function::new(table, generics, parameter_count, result_ty, body, tables)
    }

    /// Drops what was written, and keeps the memory.
    pub(crate) fn restart(&mut self)
        ensures progress { progress self.new ≡ nothing_yet }
        ensures ranged { (terms : ℕ) → IsRanged (viewed self.new) terms }
        ensures led { IsLed (viewed self.new) }
        ensures seen { (parameters : ℕ) → IsSeen (viewed self.new) (unscoped parameters) }
    {
        self.tables.clear();
        self.open.clear();
        self.arm_starts.clear();
        self.body_end = None;
        self.highest.clear();
    }

    /// Keeps a function's memory for a later one, and gives back its table of types.
    pub fn recycle(&mut self, function: Function) -> Table
        ensures progress { progress self.new ≡ progress self.old }
        ensures ranged { Keeps (viewed self.old) (viewed self.new) Nothing }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
    {
        let (types, mut tables) = function.into_tables();
        tables.clear();
        self.spare.push(tables);
        types
    }

    // Variables and places

    #[inline(always)]
    pub fn declare(&mut self, declaration: Declaration) -> Variable
        ensures number { result.field-0 ≡ (seen self.old).variables }
        ensures progress {
            progress self.new ≡ seeing (progress self.old) (declaring (seen self.old))
        }
        ensures ranged { Keeps (viewed self.old) (viewed self.new) λ it. HasType it declaration.ty }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
    {
        let variable = self.tables.places.add_variable(declaration.ty);
        self.highest.push(0);
        self.tables.declarations.push(declaration);
        variable
    }

    pub(crate) fn declared(&self, variable: Variable) -> &Declaration
        requires { HasVariable (seen self.now) variable }
        ensures { slice_get self.now.tables.declarations variable.field-0 ≡ Some result.now }
    {
        &self.tables.declarations[variable.0 as usize]
    }

    #[inline]
    pub(crate) fn place_of(&self, variable: Variable) -> Place
        requires { HasVariable (seen self.now) variable }
        ensures value { slice_get self.now.tables.places.roots variable.field-0 ≡ Some result }
        ensures has { HasPlace (seen self.now) result }
        ensures holds {
            (parameters : ℕ)
            → Stands (viewed self.now) parameters λ world it. on_path world it result ≡ [ variable ]
        }
    {
        self.tables.places.roots[variable.0 as usize]
    }

    #[inline]
    pub(crate) fn root_of(&self, place: Place) -> Variable
        requires { HasPlace (seen self.now) place }
        ensures value {
            IsSomeAnd
              (slice_get self.now.tables.places.entries place.field-0)
              λ it. result ≡ it.root
        }
        ensures has { HasVariable (seen self.now) result }
    {
        self.tables.places.entry(place).root
    }

    pub fn places(&self) -> &Places
        ensures { result.now ≡ self.now.tables.places }
    {
        &self.tables.places
    }

    /// The place of type `ty` that is one step from `parent`.
    pub(crate) fn part_of(&mut self, parent: Place, step: Step, ty: Ty) -> Place
        requires { HasPlace (seen self.old) parent }
        ensures has { HasPlace (seen self.new) result }
        ensures grows { (seen self.old).places ≤ (seen self.new).places }
        ensures progress {
            progress self.new
            ≡ seeing (progress self.old) (with_places (seen self.old) (seen self.new).places)
        }
        ensures ranged {
            Keeps (viewed self.old) (viewed self.new) λ it. HasType it ty × StepIn it step
        }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
        ensures holds {
            (parameters : ℕ)
            → Stands
                (viewed self.new)
                parameters
                λ world it. on_path world it result ≡ index_in step ++ on_path world it parent
        }
    {
        self.tables
            .places
            .intern(&mut self.highest, parent, step, ty)
    }

    /// Makes each drop of the place depend on whether it is full.
    pub(crate) fn add_flag(&mut self, place: Place)
        requires { HasPlace (seen self.old) place }
        ensures has { Contains self.new.tables.flagged place }
        ensures keeps { IsPrefix self.old.tables.flagged self.new.tables.flagged }
        ensures progress {
            progress self.new
            ≡ seeing (progress self.old) (flagging (seen self.old) self.new.tables.flagged)
        }
        ensures ranged { Keeps (viewed self.old) (viewed self.new) Nothing }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
    {
        if self.tables.places.entry(place).flag.is_none() {
            self.tables
                .places
                .set_flag(place, to_u32(self.tables.flagged.len()));
            self.tables.flagged.push(place);
        }
    }

    pub fn require_move(&mut self, place: Place)
        ensures progress { progress self.new ≡ progress self.old }
        ensures ranged { Keeps (viewed self.old) (viewed self.new) λ it. Ranges.HasPlace it place }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
    {
        self.tables.must_move.push(place);
    }

    // Statements

    pub fn next_point(&self) -> Point
        ensures { result.field-0 ≡ length self.now.tables.nodes }
    {
        Point(self.tables.nodes.len() as u32)
    }

    /// Adds a statement that has no body inside it.
    #[inline(always)]
    pub(crate) fn write(&mut self, site: Site, statement: Statement)
        requires { has_body statement ≡ false }
        ensures adds {
            map (λ it. it.statement) self.new.tables.nodes
            ≡ map (λ it. it.statement) self.old.tables.nodes ++ [ statement ]
        }
        ensures node {
            self.new.tables.nodes ≡ self.old.tables.nodes ++ [
              record {
                statement = statement;
                end = record { field-0 = length self.new.tables.sites };
              },
            ]
        }
        ensures site { length self.new.tables.sites ≡ length self.old.tables.sites + 1 }
        ensures arms { self.new.tables.arms ≡ self.old.tables.arms }
        ensures open { self.new.open ≡ self.old.open }
        ensures arm_starts { self.new.arm_starts ≡ self.old.arm_starts }
        ensures body_end { self.new.body_end ≡ self.old.body_end }
        ensures progress { progress self.new ≡ writing (progress self.old) statement }
        ensures ranged { Keeps (viewed self.old) (viewed self.new) λ it. StatementIn it statement }
        ensures led {
            IsLed (viewed self.old)
            → targets_needed statement ≤ targets_in (seen self.old).opened
            → IsLed (viewed self.new)
        }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures seen {
            (scopes : Scopes)
            → IsSeen (viewed self.old) scopes
            → AreVisible (viewed self.old) scopes (λ world it. named_by world it statement)
            → IsSeen (viewed self.new) scopes
        }
    {
        if let Statement::Note(Note::Freeze(..)) = statement {
            self.tables.has_freezes = true;
        }
        self.tables.sites.push(site);
        let end = Point(to_u32(self.tables.sites.len()));
        self.tables.nodes.push(Node { statement, end });
    }

    pub fn begin_arm(&mut self, keys: &[u64])
        ensures progress {
            progress self.new ≡ arming (progress self.old) (slice_is_empty keys.now)
        }
        ensures ranged { Keeps (viewed self.old) (viewed self.new) Nothing }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
    {
        let start = (
            self.next_point().0,
            Extent::append(&mut self.tables.keys, keys),
        );
        self.arm_starts.push(start);
    }

    /// Ends a coroutine's body. What follows is its `Function::on_cancel`.
    pub(crate) fn end_body(&mut self)
        requires { (seen self.old).opened ≡ [] }
        ensures progress { progress self.new ≡ canceling (progress self.old) }
        ensures ranged { Keeps (viewed self.old) (viewed self.new) Nothing }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures points { KeepsPoints (viewed self.old) (viewed self.new) }
    {
        self.body_end = Some(self.next_point().0);
    }

    /// Ends the innermost open statement. Only a scope uses the variables.
    #[inline(always)]
    pub(crate) fn complete(&mut self, variables: Variables)
        requires { CanComplete (progress self.old) }
        ensures progress {
            progress self.new ≡ completing (progress self.old) (seen self.new).written.statements
        }
        ensures closes {
            ClosesOne (seen self.old).written.statements (seen self.new).written.statements
        }
        ensures ranged {
            Keeps
              (viewed self.old)
              (viewed self.new)
              λ it. IsInside it.tables.variables variables.field-0
        }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures seen {
            (own : List Variable)
            → ((parameters : ℕ)
                → Stands
                    (viewed self.old)
                    parameters
                    λ _ it. within it.tables.variables variables.field-0 ≡ own)
            → (slice_first (seen self.old).opened ≡ Some Level.Scope) ⊎ (own ≡ [])
            → IsLeft (viewed self.old) (viewed self.new) own
        }
    {
        let open = self.open.pop().unwrap();
        let inside = Extent {
            start: open.point + 1,
            end: self.next_point().0,
        };

        let statement = match open.statement {
            Unfinished::Scope => Statement::Scope(variables, Body(inside)),
            Unfinished::Branch(condition) => {
                let middle = arm_start(self, open.outer_arms);
                Statement::Branch(
                    condition,
                    Body(Extent {
                        start: inside.start,
                        end: middle,
                    }),
                    Body(Extent {
                        start: middle,
                        end: inside.end,
                    }),
                )
            }
            Unfinished::Switch(place) => {
                let last = self.arm_starts.len() - 1;
                Statement::Switch(
                    place,
                    arms_between(self, open.outer_arms, last),
                    arm_body(self, last),
                )
            }
            Unfinished::Block => Statement::Block(Body(inside)),
            Unfinished::Loop => Statement::Loop(Body(inside)),
            Unfinished::Await(it) => Statement::Await(it, Body(inside)),
        };

        self.arm_starts.truncate(open.outer_arms);
        self.tables.nodes[open.point as usize] = Node {
            statement,
            end: Point(inside.end),
        };
    }

    #[inline(always)]
    pub(crate) fn begin(&mut self, site: Site, statement: Unfinished)
        ensures progress { progress self.new ≡ beginning (progress self.old) statement }
        ensures ranged { Keeps (viewed self.old) (viewed self.new) λ it. UnfinishedIn it statement }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures seen {
            IsEntered
              (viewed self.old)
              (viewed self.new)
              λ world it. named_when_begun world it statement
        }
    {
        let open = Open {
            statement,
            point: self.next_point().0,
            outer_arms: self.arm_starts.len(),
        };

        // Keeps the statement's place until `end`.
        self.write(site, Statement::Unreachable);
        self.open.push(open);
    }

    /// The same, for the await that follows so many earlier ones.
    pub(crate) fn begin_numbered(&mut self, site: Site, it: Await, earlier: u32)
        requires { earlier ≡ length (progress self.old).awaits }
        ensures progress {
            progress self.new
            ≡ beginning (progress self.old) (Unfinished.Await (record it { state = earlier + 1 }))
        }
        ensures few { earlier + 1 ≤ 4294967295 }
        ensures ranged { Keeps (viewed self.old) (viewed self.new) λ own. AwaitIn own it }
        ensures led { IsLed (viewed self.old) → IsLed (viewed self.new) }
        ensures extends { Extends (viewed self.old).raw.tables (viewed self.new).raw.tables }
        ensures seen {
            IsEntered
              (viewed self.old)
              (viewed self.new)
              λ world own. named_when_begun world own (Unfinished.Await it)
        }
    {
        let (point, outer_arms) = (self.next_point().0, self.arm_starts.len());
        self.write(site, Statement::Unreachable);
        let state = earlier + 1;
        self.open.push(Open {
            statement: Unfinished::Await(Await { state, ..it }),
            point,
            outer_arms,
        });
    }

    pub(crate) fn variable_count(&self) -> usize
        ensures { result ≡ (seen self.now).variables }
    {
        self.tables.declarations.len()
    }

    pub(crate) fn has_ended(&self) -> bool
        ensures { result ≡ (seen self.now).has_ended }
    {
        self.body_end.is_some()
    }

    pub(crate) fn innermost(&self) -> Option<Level>
        ensures { result ≡ slice_first (seen self.now).opened }
    {
        let open = self.open.last()?;
        Some(level_of(open.statement, has_otherwise(open, &self.arm_starts)))
    }
}

/// An arm that wasn't begun starts where the statement ends.
fn arm_start(builder: &Builder, index: usize) -> u32
    ensures {
        result ≡ get_or
          (starts_of builder.now.arm_starts)
          index
          (length builder.now.tables.nodes)
    }
{
    match builder.arm_starts.get(index) {
        Some(start) => start.0,
        None => builder.next_point().0,
    }
}

fn arm_body(builder: &Builder, index: usize) -> Body
    requires { index < length builder.now.arm_starts }
    ensures {
        result.field-0 ≡ arm_span
          (starts_of builder.now.arm_starts)
          (length builder.now.tables.nodes)
          index
    }
{
    Body(Extent {
        start: arm_start(builder, index),
        end: arm_start(builder, index + 1),
    })
}

fn arms_between(builder: &mut Builder, first: usize, last: usize) -> Arms
    requires ordered { first ≤ last }
    requires begun { last < length builder.old.arm_starts }
    ensures adds {
        AddsArms
          (starts_of builder.old.arm_starts)
          (length builder.old.tables.nodes)
          first last builder.old.tables.arms builder.new.tables.arms
    }
    ensures keys {
        (keys : List ℕ)
        → All (λ its. IsInside keys its.1) builder.old.arm_starts
        → All (λ arm. IsInside keys arm.keys) builder.old.tables.arms
        → All (λ arm. IsInside keys arm.keys) builder.new.tables.arms
    }
    ensures start { result.field-0.start ≡ length builder.old.tables.arms }
    ensures end { result.field-0.end ≡ length builder.new.tables.arms }
    ensures tables {
        builder.new.tables ≡ record builder.old.tables { arms = builder.new.tables.arms }
    }
    ensures open { builder.new.open ≡ builder.old.open }
    ensures arm_starts { builder.new.arm_starts ≡ builder.old.arm_starts }
    ensures body_end { builder.new.body_end ≡ builder.old.body_end }
{
    let start = to_u32(builder.tables.arms.len());
    for index in first..last {
        let arm = Arm {
            keys: builder.arm_starts[index].1,
            body: arm_body(builder, index),
        };
        builder.tables.arms.push(arm);
    }
    Arms(Extent {
        start,
        end: to_u32(builder.tables.arms.len()),
    })
}

fn has_otherwise(open: &Open, arm_starts: &[(u32, Extent)]) -> bool
    ensures { result ≡ has_otherwise open.now arm_starts.now }
{
    open.outer_arms < arm_starts.len()
        && match arm_starts.last() {
            Some((_, keys)) => keys.start == keys.end,
            None => false,
        }
}

fn level_of(statement: Unfinished, has_otherwise: bool) -> Level
    ensures { result ≡ level_of statement has_otherwise }
{
    match statement {
        Unfinished::Scope => Level::Scope,
        Unfinished::Branch(_) => Level::Branch { has_otherwise },
        Unfinished::Switch(_) => Level::Switch { has_otherwise },
        Unfinished::Block => Level::Block,
        Unfinished::Loop => Level::Loop,
        Unfinished::Await(_) => Level::Await,
    }
}
