// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writing a function. Each call takes a proof of what it needs.

ghost { from Rattle.body.specs.Writer.Fitting use Fits, IsRanged, Keeps, Nothing };
ghost { from Rattle.body.specs.Internal.Progress use IsOrderly, progress };
ghost { from Rattle.body.specs.Writer.Leading use IsLed, targets_in };
ghost {
  from Rattle.body.specs.Writer.Levels use
    CanBeginArm, CanBeginOtherwise, CanEnd, CanEndScope, has_body
};
ghost { from Rattle.body.specs.Writer.Planning use HasItsAwaits };
ghost { use Rattle.body.specs.Ranges };
ghost {
  from Rattle.body.specs.Ranges use
    CalleeIn, CanStart, HasArguments, HasCallee, HasType, IsInRange, IsInside, OperandIn,
    StatementIn, StepIn, targets_needed, variables_of
};
ghost {
  from Rattle.body.specs.Writer.Seeing use
    AreVisible, Extends, IsEntered, IsLeft, IsSeen, Scopes, Stands, StaysSeen, index_in, unscoped
};
ghost { from Rattle.body.specs.Storage use stored, within };
ghost { from Rattle.body.specs.Typing use IsScoped, in_operand, named_by, on_path };
ghost {
  from Rattle.body.specs.Writer.Writing use
    Becomes, ClosesOne, HasPlace, HasVariable, View, branching, closing, declaring, ending,
    flagging, opening, pushing, unused, viewed, with_places
};
ghost { from Rattle.body.types use builder-Level as Level, handle-Variable as Variable };
ghost { from Rattle.types.specs.Checks.Kinds use World };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Lists use first? as slice_first, is_empty as slice_is_empty };
ghost { from RattleLemmas.Quantifiers use All, Contains };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.List use IsPrefix, map };
ghost { from std.Option use get_or as unwrap_or };

use crate::builder::{Builder, Unfinished};
use crate::handle::Extent;
use crate::{
    Arguments, Await, Callee, CalleeId, Declaration, Function, Level, Operand, Operands, Place,
    Site, Statement, Step, Types, Variable, Variables,
};
use base::Span;
use std::marker::Model;
use types::{Generics, Lifetime, Table, Ty};

/// Writes a function from top to bottom.
#[derive(Drop)]
pub struct Writer {
    builder: Builder,
    await_count: u32,
    ghost invariant: {
        IsOrderly (progress builder) await_count
    },
}

impl Model for Writer {
    ghost Value = { View };

    ghost Writer = {
        λ builder await_count. viewed builder
    };
}

impl Writer {
    pub fn new() -> Self
        ensures view { Becomes unused result }
        ensures ranged { (terms : ℕ) → IsRanged result terms }
        ensures led { IsLed result }
        ensures seen { (parameters : ℕ) → IsSeen result (unscoped parameters) }
    {
        Writer {
            builder: Builder::new(),
            await_count: 0,
        }
    }

    /// The first `parameter_count` variables are the parameters. The writer can then be used again.
    pub fn finish(
        &mut self,
        table: Table,
        generics: Generics,
        parameter_count: u32,
        result_ty: Ty,
    ) -> Function
        requires { self.old.opened ≡ [] }
        ensures table { result.table ≡ table }
        ensures generics { result.generics ≡ generics }
        ensures parameter_count { result.parameter_count ≡ parameter_count }
        ensures returns { result.result ≡ result_ty }
        ensures variables { variables_of result ≡ self.old.variables }
        ensures statements {
            map (λ it. it.statement) result.tables.nodes ≡ self.old.written.statements
        }
        ensures flagged { result.tables.flagged ≡ self.old.written.flagged }
        ensures body {
            result.body.field-0.end ≡ unwrap_or self.old.written.body_end
              (length self.old.written.statements)
        }
        ensures awaits { HasItsAwaits (stored result.tables) result.body }
        ensures in_range {
            IsRanged self.old (length table.entries)
            → (parameter_count ≤ self.old.variables) × Has table result_ty
            → 0 < length self.old.written.statements
            → IsInRange result
        }
        ensures starts { IsLed self.old → CanStart result }
        ensures scoped {
            (declared : List Variable)
            → IsSeen self.old (record (unscoped parameter_count) { declared = declared })
            → (world : World) → IsScoped world result
        }
        ensures view { Becomes unused self.new }
        ensures ranged { (terms : ℕ) → IsRanged self.new terms }
        ensures led { IsLed self.new }
        ensures seen { (parameters : ℕ) → IsSeen self.new (unscoped parameters) }
    {
        self.await_count = 0;
        self.builder
            .build(table, generics, parameter_count, result_ty)
    }

    /// Drops what was written, and keeps the memory.
    pub fn restart(&mut self)
        ensures view { Becomes unused self.new }
        ensures ranged { (terms : ℕ) → IsRanged self.new terms }
        ensures led { IsLed self.new }
        ensures seen { (parameters : ℕ) → IsSeen self.new (unscoped parameters) }
    {
        self.await_count = 0;
        self.builder.restart();
    }

    /// Keeps a function's memory for a later one, and gives back its table of types.
    pub fn recycle(&mut self, function: Function) -> Table
        ensures view { Becomes self.old self.new }
        ensures keeps { Keeps self.old self.new Nothing }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
    {
        self.builder.recycle(function)
    }

    // Variables and places

    #[inline(always)]
    pub fn declare(&mut self, declaration: Declaration) -> Variable
        ensures number { result.field-0 ≡ self.old.variables }
        ensures view { Becomes (declaring self.old) self.new }
        ensures keeps { Keeps self.old self.new λ it. HasType it declaration.ty }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
    {
        self.builder.declare(declaration)
    }

    pub fn variable_count(&self) -> usize
        ensures { result ≡ self.now.variables }
    {
        self.builder.variable_count()
    }

    pub fn place_count(&self) -> usize
        ensures { result ≡ self.now.places }
    {
        self.builder.places().len() as usize
    }

    pub fn declaration(&self, variable: Variable) -> &Declaration
        requires { HasVariable self.now variable }
    {
        self.builder.declared(variable)
    }

    #[inline]
    pub fn place_of(&self, variable: Variable) -> Place
        requires { HasVariable self.now variable }
        ensures has { HasPlace self.now result }
        ensures holds {
            (parameters : ℕ)
            → Stands self.now parameters λ world it. on_path world it result ≡ [ variable ]
        }
    {
        self.builder.place_of(variable)
    }

    #[inline]
    pub fn root_of(&self, place: Place) -> Variable
        requires { HasPlace self.now place }
        ensures { HasVariable self.now result }
    {
        self.builder.root_of(place)
    }

    /// The place of type `ty` that is one step from `parent`.
    pub fn step(&mut self, parent: Place, step: Step, ty: Ty) -> Place
        requires { HasPlace self.old parent }
        ensures has { HasPlace self.new result }
        ensures grows { self.old.places ≤ self.new.places }
        ensures view { Becomes (with_places self.old self.new.places) self.new }
        ensures keeps { Keeps self.old self.new λ it. HasType it ty × StepIn it step }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
        ensures holds {
            (parameters : ℕ)
            → Stands self.new parameters
                λ world it. on_path world it result ≡ index_in step ++ on_path world it parent
        }
    {
        self.builder.part_of(parent, step, ty)
    }

    /// Makes each drop of the place depend on whether it is full.
    pub fn flag(&mut self, place: Place)
        requires { HasPlace self.old place }
        ensures has { Contains self.new.written.flagged place }
        ensures adds { IsPrefix self.old.written.flagged self.new.written.flagged }
        ensures view { Becomes (flagging self.old self.new.written.flagged) self.new }
        ensures keeps { Keeps self.old self.new Nothing }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
    {
        self.builder.add_flag(place);
    }

    pub fn require_move(&mut self, place: Place)
        ensures view { Becomes self.old self.new }
        ensures keeps { Keeps self.old self.new λ it. Ranges.HasPlace it place }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
    {
        self.builder.require_move(place);
    }

    // Handles

    pub fn named(&mut self, span: Span, name: &str) -> Site
        ensures view { Becomes self.old self.new }
        ensures keeps { Keeps self.old self.new Nothing }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
    {
        self.builder.named(span, name)
    }

    pub fn operands(&mut self, operands: &[Operand]) -> Operands
        ensures view { Becomes self.old self.new }
        ensures keeps { Keeps self.old self.new λ it. All (OperandIn it) operands.now }
        ensures led { IsLed self.old → IsLed self.new }
        ensures made {
            (terms : ℕ) → Fits self.new terms λ it. IsInside it.tables.operands result.field-0
        }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
        ensures holds {
            (parameters : ℕ)
            → Stands self.new parameters
                λ world it. within it.tables.operands result.field-0 ≡ operands.now
        }
        ensures inside { IsInside self.new.raw.tables.operands result.field-0 }
    {
        self.builder.operands(operands)
    }

    pub fn types(&mut self, types: &[Ty]) -> Types
        ensures view { Becomes self.old self.new }
        ensures keeps { Keeps self.old self.new λ it. All (HasType it) types.now }
        ensures led { IsLed self.old → IsLed self.new }
        ensures made {
            (terms : ℕ) → Fits self.new terms λ it. IsInside it.tables.types result.field-0
        }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
        ensures inside { IsInside self.new.raw.tables.types result.field-0 }
    {
        self.builder.types(types)
    }

    pub fn arguments(&mut self, lifetimes: &[Lifetime], terms: &[Ty]) -> Arguments
        ensures view { Becomes self.old self.new }
        ensures keeps { Keeps self.old self.new λ it. All (HasType it) terms.now }
        ensures led { IsLed self.old → IsLed self.new }
        ensures made { (count : ℕ) → Fits self.new count λ it. HasArguments it result }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
        ensures inside {
            IsInside self.new.raw.tables.lifetimes result.lifetimes
            × IsInside self.new.raw.tables.types result.terms
        }
    {
        self.builder.arguments(lifetimes, terms)
    }

    /// The same, with each lifetime left to the borrow checker.
    pub fn inferred_arguments(&mut self, lifetime_count: usize, terms: &[Ty]) -> Arguments
        ensures view { Becomes self.old self.new }
        ensures keeps { Keeps self.old self.new λ it. All (HasType it) terms.now }
        ensures led { IsLed self.old → IsLed self.new }
        ensures made { (count : ℕ) → Fits self.new count λ it. HasArguments it result }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
        ensures inside {
            IsInside self.new.raw.tables.lifetimes result.lifetimes
            × IsInside self.new.raw.tables.types result.terms
        }
    {
        self.builder.inferred_arguments(lifetime_count, terms)
    }

    pub fn callee(&mut self, callee: Callee) -> CalleeId
        ensures view { Becomes self.old self.new }
        ensures keeps { Keeps self.old self.new λ it. CalleeIn it callee }
        ensures led { IsLed self.old → IsLed self.new }
        ensures made { (terms : ℕ) → Fits self.new terms λ it. HasCallee it result }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
        ensures holds {
            (parameters : ℕ)
            → Stands self.new parameters
                λ world it. slice_get it.tables.callees result.field-0 ≡ Some callee
        }
        ensures inside { result.field-0 < length self.new.raw.tables.callees }
    {
        self.builder.callee(callee)
    }

    /// Those that the path of the next callee wrote.
    pub fn levels_of_next(&mut self, levels: &[Option<types::Level>])
        ensures { self.new ≡ self.old }
    {
        self.builder.levels_of_next(levels);
    }

    // Statements

    pub fn innermost(&self) -> Option<Level>
        ensures { result ≡ slice_first self.now.opened }
    {
        self.builder.innermost()
    }

    /// Whether `begin_cancel` was called.
    pub fn has_ended(&self) -> bool
        ensures { result ≡ self.now.has_ended }
    {
        self.builder.has_ended()
    }

    /// Adds a statement that has no body inside it.
    #[inline(always)]
    pub fn push(&mut self, site: Site, statement: Statement)
        requires { has_body statement ≡ false }
        ensures view { Becomes (pushing self.old statement) self.new }
        ensures keeps { Keeps self.old self.new λ it. StatementIn it statement }
        ensures led {
            IsLed self.old → targets_needed statement ≤ targets_in self.old.opened → IsLed self.new
        }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen {
            (scopes : Scopes)
            → IsSeen self.old scopes
            → AreVisible self.old scopes (λ world it. named_by world it statement)
            → IsSeen self.new scopes
        }
    {
        self.builder.write(site, statement);
    }

    /// Its variables are given to `end_scope`.
    pub fn begin_scope(&mut self, site: Site)
        ensures view { Becomes (opening self.old Level.Scope) self.new }
        ensures keeps { Keeps self.old self.new Nothing }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { IsEntered self.old self.new λ _ _. [] }
    {
        self.builder.begin(site, Unfinished::Scope);
    }

    /// Also begins the first arm. Without `begin_otherwise`, the second is empty.
    pub fn begin_branch(&mut self, site: Site, condition: Operand)
        ensures view { Becomes (opening self.old (Level.Branch false)) self.new }
        ensures keeps { Keeps self.old self.new λ it. OperandIn it condition }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { IsEntered self.old self.new λ world it. in_operand world it condition }
    {
        self.builder.begin(site, Unfinished::Branch(condition));
    }

    /// Also begins the first arm, which has these keys. With none, it is the `otherwise`.
    pub fn begin_switch(&mut self, site: Site, place: Place, keys: &[u64])
        ensures view {
            Becomes (opening self.old (Level.Switch (slice_is_empty keys.now))) self.new
        }
        ensures keeps { Keeps self.old self.new λ it. Ranges.HasPlace it place }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { IsEntered self.old self.new λ world it. on_path world it place }
    {
        self.builder.begin(site, Unfinished::Switch(place));
        self.builder.begin_arm(keys);
    }

    pub fn begin_arm(&mut self, keys: &[u64])
        requires level { CanBeginArm self.old.opened }
        requires keys { 0 < length keys.now }
        ensures view { Becomes self.old self.new }
        ensures keeps { Keeps self.old self.new Nothing }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
    {
        self.builder.begin_arm(keys);
    }

    /// The last arm, for any other key.
    pub fn begin_otherwise(&mut self)
        requires { CanBeginOtherwise self.old.opened }
        ensures view { Becomes (branching self.old true) self.new }
        ensures keeps { Keeps self.old self.new Nothing }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
    {
        self.builder.begin_arm(&[]);
    }

    pub fn begin_block(&mut self, site: Site)
        ensures view { Becomes (opening self.old Level.Block) self.new }
        ensures keeps { Keeps self.old self.new Nothing }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { IsEntered self.old self.new λ _ _. [] }
    {
        self.builder.begin(site, Unfinished::Block);
    }

    pub fn begin_loop(&mut self, site: Site)
        ensures view { Becomes (opening self.old Level.Loop) self.new }
        ensures keeps { Keeps self.old self.new Nothing }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { IsEntered self.old self.new λ _ _. [] }
    {
        self.builder.begin(site, Unfinished::Loop);
    }

    /// What follows, up to `end`, is what runs if the coroutine is canceled here.
    pub fn begin_await(
        &mut self,
        site: Site,
        destination: Variable,
        future: Variable,
        polled: Variable,
        witness: Ty,
        kept: &[Variable],
    )
        requires declared { All (HasVariable self.old) kept.now }
        requires in_body { self.old.has_ended ≡ false }
        ensures view { Becomes (opening self.old Level.Await) self.new }
        ensures keeps {
            Keeps self.old self.new λ it.
              Ranges.HasVariable it destination
              × Ranges.HasVariable it future
              × Ranges.HasVariable it polled
              × HasType it witness
        }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { IsEntered self.old self.new λ _ _. destination ∷ future ∷ kept.now }
    {
        let it = Await {
            destination,
            future,
            polled,
            witness,
            state: 0,
            kept: self.builder.variables(kept),
        };
        self.builder.begin_numbered(site, it, self.await_count);
        self.await_count += 1;
    }

    /// Ends a coroutine's body. What follows is its `Function::on_cancel`.
    pub fn begin_cancel(&mut self)
        requires closed { self.old.opened ≡ [] }
        requires in_body { self.old.has_ended ≡ false }
        ensures view { Becomes (ending self.old) self.new }
        ensures keeps { Keeps self.old self.new Nothing }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { StaysSeen self.old self.new }
    {
        self.builder.end_body();
    }

    /// Ends the innermost open statement, which isn't a scope. A switch has its `otherwise`.
    pub fn end(&mut self)
        requires { CanEnd self.old.opened }
        ensures view { Becomes (closing self.old self.new.written.statements) self.new }
        ensures closes { ClosesOne self.old.written.statements self.new.written.statements }
        ensures keeps { Keeps self.old self.new Nothing }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { IsLeft self.old self.new [] }
    {
        self.builder.complete(Variables(Extent::EMPTY));
    }

    pub fn end_scope(&mut self, variables: &[Variable])
        requires { CanEndScope self.old.opened }
        ensures view { Becomes (closing self.old self.new.written.statements) self.new }
        ensures closes { ClosesOne self.old.written.statements self.new.written.statements }
        ensures keeps { Keeps self.old self.new λ it. All (Ranges.HasVariable it) variables.now }
        ensures led { IsLed self.old → IsLed self.new }
        ensures extends { Extends self.old.raw.tables self.new.raw.tables }
        ensures seen { IsLeft self.old self.new variables.now }
    {
        let declared = self.builder.variables(variables);
        self.builder.complete(declared);
    }
}
