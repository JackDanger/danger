// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading a function.

mod rewrite;

ghost { from Rattle.body.specs.Writer.Keeping use holds_kept };
ghost { from Rattle.body.specs.Storage use awaits_in, is_built, is_planned, stored };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.List use map };

use crate::handle::Extent;
use crate::{
    Arm, Await, Body, Callee, CalleeId, Operand, Place, Places, Point, Site, Slots, Statement,
    Variable,
};
use base::checked::to_u32;
use types::{Generics, LevelArguments, Lifetime, Table, Ty};

/// Where a variable is stored.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Home {
    /// It has no address.
    InLocal,
    OnStack,
    /// In a coroutine, across an `await`.
    InFrame,
}

#[derive(Clone, Copy, Debug)]
pub struct Declaration {
    /// A temporary has no name.
    pub site: Site,
    pub ty: Ty,
    pub is_mutable: bool,
    /// Whether a pinned borrow keeps it in place from then on. That isn't so if its type is `Unpin`,
    /// or if it is declared `pin`, since elaboration has then checked each use.
    pub is_pinned: bool,
    pub home: Home,
}

#[derive(Clone, Copy)]
pub(crate) struct Node {
    pub(crate) statement: Statement,
    pub(crate) end: Point,
}

/// All that handles point into.
#[derive(Drop)]
pub(crate) struct Tables {
    pub(crate) nodes: Vec<Node>,
    pub(crate) sites: Vec<Site>,
    pub(crate) declarations: Vec<Declaration>,
    pub(crate) places: Places,
    pub(crate) arms: Vec<Arm>,
    pub(crate) keys: Vec<u64>,
    pub(crate) operands: Vec<Operand>,
    pub(crate) variables: Vec<Variable>,
    pub(crate) types: Vec<Ty>,
    pub(crate) lifetimes: Vec<Lifetime>,
    pub(crate) callees: Vec<Callee>,
    /// By callee.
    pub(crate) written_levels: LevelArguments,
    pub(crate) names: String,
    pub(crate) flagged: Vec<Place>,
    pub(crate) must_move: Vec<Place>,
    pub(crate) has_freezes: bool,
}

impl Tables {
    ghost { from Rattle.body.specs.Internal.Building use IsEmpty };

    pub(crate) fn new() -> Self
        ensures { IsEmpty result }
    {
        Tables {
            nodes: Vec::new(),
            sites: Vec::new(),
            declarations: Vec::new(),
            places: Places::new(),
            arms: Vec::new(),
            keys: Vec::new(),
            operands: Vec::new(),
            variables: Vec::new(),
            types: Vec::new(),
            lifetimes: Vec::new(),
            callees: Vec::new(),
            written_levels: LevelArguments::new(),
            names: String::new(),
            flagged: Vec::new(),
            must_move: Vec::new(),
            has_freezes: false,
        }
    }

    pub(crate) fn clear(&mut self)
        ensures { IsEmpty self.new }
    {
        self.nodes.clear();
        self.sites.clear();
        self.declarations.clear();
        self.places.clear();
        self.arms.clear();
        self.keys.clear();
        self.operands.clear();
        self.variables.clear();
        self.types.clear();
        self.lifetimes.clear();
        self.callees.clear();
        self.written_levels.truncate(0);
        self.names.clear();
        self.flagged.clear();
        self.must_move.clear();
        self.has_freezes = false;
    }
}

#[derive(Drop)]
pub struct Function {
    table: Table,
    generics: Generics,
    parameter_count: u32,
    result: Ty,
    body: Body,
    tables: Tables,
    pub ghost is_built: { IsTrue (is_built (stored tables) body) },
}

impl Function {
    pub(crate) fn new(
        table: Table,
        generics: Generics,
        parameter_count: u32,
        result_ty: Ty,
        body: Body,
        tables: Tables,
    ) -> Self
        requires { IsTrue (is_built (stored tables) body) }
        ensures table { result.table ≡ table }
        ensures generics { result.generics ≡ generics }
        ensures parameter_count { result.parameter_count ≡ parameter_count }
        ensures returns { result.result ≡ result_ty }
        ensures body { result.body ≡ body }
        ensures tables { result.tables ≡ tables }
    {
        Function {
            table,
            generics,
            parameter_count,
            result: result_ty,
            body,
            tables,
        }
    }

    /// The levels that a call's path wrote: none, or one for each of the callee's further levels.
    pub fn written_levels(&self, callee: CalleeId) -> &[Option<types::Level>] {
        self.tables.written_levels.of(callee.index())
    }

    pub(crate) fn into_tables(self) -> (Table, Tables) {
        let Function { table, tables, .. } = self;
        (table, tables)
    }

    pub fn table(&self) -> &Table
        ensures { result.now ≡ self.now.table }
    {
        &self.table
    }

    pub(crate) fn tables(&self) -> &Tables
        ensures { result.now ≡ self.now.tables }
    {
        &self.tables
    }

    pub fn generics(&self) -> &Generics
        ensures { result.now ≡ self.now.generics }
    {
        &self.generics
    }

    pub fn parameter_count(&self) -> u32
        ensures { result ≡ self.now.parameter_count }
    {
        self.parameter_count
    }

    pub fn result(&self) -> Ty
        ensures { result ≡ self.now.result }
    {
        self.result
    }

    pub fn body(&self) -> Body
        ensures { result ≡ self.now.body }
    {
        self.body
    }

    /// What drops a coroutine's parameters if it is never polled. Its points follow the body's.
    pub fn on_cancel(&self) -> Body
        ensures start { result.field-0.start ≡ self.now.body.field-0.end }
        ensures end { result.field-0.end ≡ length self.now.tables.nodes }
    {
        Body(Extent {
            start: self.body.0.end,
            end: to_u32(self.tables.nodes.len()),
        })
    }

    // Statements

    // Variables and places

    pub fn variable_count(&self) -> u32
        ensures { result ≡ length self.now.tables.declarations }
    {
        to_u32(self.tables.declarations.len())
    }

    #[inline]
    pub fn places(&self) -> &Places
        ensures { result.now ≡ self.now.tables.places }
    {
        &self.tables.places
    }

    /// The places that may be full or empty where they are dropped. Any other drop always runs.
    pub fn flagged(&self) -> &[Place]
        ensures { result.now ≡ self.now.tables.flagged }
    {
        &self.tables.flagged
    }

    /// What can't be left full. It has at least all that isn't `Copy` and is never dropped.
    pub fn must_move(&self) -> &[Place] {
        &self.tables.must_move
    }

    /// Whether it has a `Freeze`, which is the only loan that a local can be under.
    pub fn has_freezes(&self) -> bool {
        self.tables.has_freezes
    }
}

/// An `async` body. The function's parameters are the captures, and its result is the output.
#[derive(Drop)]
pub struct Coroutine {
    function: Function,
    frame: Ty,
    poll: Ty,
    shared: Vec<(Ty, Vec<Variable>)>,
    is_linear: bool,
    fields: Vec<Variable>,
    awaits: Vec<(Await, Body)>,
    pub ghost is_planned: {
        IsTrue
          (is_planned (stored function.tables) function.body function.parameter_count fields)
    },
    pub ghost lists_awaits: { awaits ≡ awaits_in function.tables.nodes },
    pub ghost holds_kept: {
        IsTrue
          (holds_kept fields (map (λ it. it.1) shared) (stored function.tables))
    },
}

impl Coroutine {
    ghost { from Rattle.body.specs.Writer.Planning use HasItsAwaits };
    ghost { from Rattle.body.specs.Ranges use variables_of };
    ghost { from Rattle.body.specs.Storage use stored };

    pub fn planned(
        function: Function,
        frame: Ty,
        poll: Ty,
        shared: Vec<(Ty, Vec<Variable>)>,
        is_linear: bool,
    ) -> Self
        requires parameters { function.parameter_count ≤ variables_of function }
        requires awaits { HasItsAwaits (stored function.tables) function.body }
        ensures function { result.function ≡ function }
        ensures frame { result.frame ≡ frame }
        ensures poll { result.poll ≡ poll }
        ensures shared { result.shared ≡ shared }
        ensures is_linear { result.is_linear ≡ is_linear }
    {
        let mut fields = Vec::new();
        for parameter in 0..function.parameter_count {
            fields.push(Variable(parameter));
        }

        // This only tells which variables have a slot. Its numbers go stale as `fields` grows.
        let mut slots = Slots::new(&fields, &shared);
        let mut awaits = Vec::new();
        for node in &function.tables.nodes {
            if let Statement::Await(it, on_cancel) = node.statement {
                awaits.push((it, on_cancel));

                let Extent { start, end } = it.kept.0;
                for variable in &function.tables.variables[start as usize..end as usize] {
                    if slots.of(*variable).is_none() {
                        slots.add(*variable, fields.len());
                        fields.push(*variable);
                    }
                }
            }
        }
        Coroutine {
            function,
            frame,
            poll,
            shared,
            is_linear,
            fields,
            awaits,
        }
    }

    pub fn function(&self) -> &Function
        ensures { result.now ≡ self.now.function }
    {
        &self.function
    }

    pub fn frame(&self) -> Ty
        ensures { result ≡ self.now.frame }
    {
        self.frame
    }

    /// `Poll<Output>`
    pub fn poll(&self) -> Ty
        ensures { result ≡ self.now.poll }
    {
        self.poll
    }

    /// Variables that take turns in one field, with a type that has room for each. If the first is a
    /// parameter, the others have its type and use its field, so the slot needs no room.
    pub fn shared(&self) -> &[(Ty, Vec<Variable>)]
        ensures value { result.now ≡ self.now.shared }
        ensures fits { 2 * length result.now < 2 ^ usize_bits }
    {
        &self.shared
    }

    /// If so it can't be dropped, and no `on_cancel` is used.
    pub fn is_linear(&self) -> bool
        ensures { result ≡ self.now.is_linear }
    {
        self.is_linear
    }

    /// The parameters, and then all else that is kept and not shared.
    pub fn fields(&self) -> &[Variable]
        ensures value { result.now ≡ self.now.fields }
        ensures fits { 2 * length result.now < 2 ^ usize_bits }
    {
        &self.fields
    }

    /// Each with what canceling it runs.
    pub fn awaits(&self) -> &[(Await, Body)]
        ensures value { result.now ≡ self.now.awaits }
        ensures fits { 2 * length result.now < 2 ^ usize_bits }
    {
        &self.awaits
    }
}

impl std::marker::Model for Function {
    ghost { use Rattle.body.specs.Types.Function as whole };

    ghost Value = { whole.Function };
    ghost Function = { λ table generics parameter_count result body tables. whole.view table generics parameter_count result body tables };
}

impl std::marker::Model for Coroutine {
    ghost { use Rattle.body.specs.Types.FunctionCoroutine as whole };

    ghost Value = { whole.Coroutine };
    ghost Coroutine = { λ function frame poll shared is_linear fields awaits. whole.view function frame poll shared is_linear fields awaits };
}
