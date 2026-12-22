// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lowers statements, as `Lowering.antt` does.

mod calls;
mod control;
mod flags;
mod frame;
mod operators;
mod places;
mod values;
mod vectors;

ghost { from Rattle.body.specs.Lowering use local_types };
ghost { from Rattle.body.specs.Ranges use variables_of };
ghost { from Rattle.lower.specs.Internal.Ready use HasLocal, HasRoom, KnowsDeclared, flags_in };
ghost { from Rattle.lower.specs.Internal.Scene use IsErasureOf, Scene, lang, tables, typed };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.List use map };

use crate::checked::{after, append, before, to_u32};
use crate::context::LocalItems;
use crate::erasure::Erasure;
use crate::{Context, Error, Lowered};
use base::ItemId;
use body::{Body, Home, Ranged, Statement, Variable, Walk};
use flags::Flags;
use frame::Frame;
pub(crate) use frame::{STATE, create_body, drop_body, poll_body, resuming, use_frame};
use mir::{ArmBuf, BodyBuf, GenericArg, List, Local, Operand, Projection, Rvalue};
use types::Items;

pub(crate) const U32: mir::Ty = mir::Ty::Int(mir::IntTy::U32);

pub(crate) const NOTHING: Operand = Operand::Constant(mir::Ty::Unit, 0);

impl<'a> Context<'a> {
    ghost { from Rattle.body.specs.Ranges use HasPoint };
    ghost { from Rattle.lower.specs.Internal.Finding use DefinesPlain, NumbersParameters };
    ghost { from Rattle.lower.specs.Internal.Ready use AdmitsFunction, Serves, world_by };
    ghost { from Rattle.lower.specs.Known use known_of };
    ghost { from Rattle.lower.specs.Lowers use LowersFunction, OnlyGrows, RefusesFunction };
    ghost { from Rattle.lower.specs.Refusals use HasCause };
    ghost { from RattleLemmas.Results use IfErr, OnOk };

    /// The MIR of one statement, in a function that isn't a coroutine.
    pub(crate) fn statement_in(
        &self,
        function: Ranged<'_>,
        erasure: &Erasure,
        point: body::Point,
    ) -> Result<BodyBuf, Error>
        requires admitted { AdmitsFunction self.now function.function.now }
        requires serves { Serves erasure.now (world_by self.now) function.function.now }
        requires point { HasPoint function.function.now point }
        ensures cause {
            IfErr result (
              HasCause (known_of self.now.items.now self.now.local.now) function.function.now)
        }
    {
        let mut emitter = Emitter::new(self, function, erasure, 0, Work::new());
        let mut walk = Walk::new();
        emitter.statement(&mut walk, function.statement(point))?;
        emitter.finish(&mut walk)?;
        Ok(std::mem::replace(&mut emitter.work.out, BodyBuf::new()))
    }

    pub(crate) fn function_in(
        &self,
        id: ItemId,
        function: Ranged<'_>,
        scratch: &mut Scratch,
        out: &mut Lowered,
    ) -> Result<(), Error>
        requires admitted { AdmitsFunction self.now function.function.now }
        ensures lowers {
            OnOk result (
              LowersFunction
                (known_of self.now.items.now self.now.local.now)
                id function.function.now out.old out.new)
        }
        ensures grows { OnlyGrows out.old out.new }
        ensures refuses {
            IfErr result (
              RefusesFunction
                (known_of self.now.items.now self.now.local.now)
                function.function.now)
        }
        ensures plain { OnOk result (DefinesPlain id out.old out.new) }
        ensures numbers {
            OnOk result (
              NumbersParameters
                (known_of self.now.items.now self.now.local.now)
                function.function.now scratch.new.erasure)
        }
    {
        scratch.erasure.fill_for(self, function.function())?;
        let work = std::mem::replace(&mut scratch.work, Work::new());
        let mut emitter = Emitter::new(self, function, &scratch.erasure, 0, work);
        flags::start_flags(&mut emitter);
        emitter.body(function.body())?;
        emitter.report_callees(id, out);

        scratch.locals.clear();
        add_local_types(function, &scratch.erasure, &mut scratch.locals);
        let count = function.parameter_count() as usize;
        out.define(
            id,
            &mir::Function {
                generics: scratch.erasure.generics(),
                parameters: List::new(before(&scratch.locals, count)),
                result: scratch.erasure.ty(function.result()),
                variables: List::new(after(&scratch.locals, count)),
                entry: mir::Entry::Start,
                body: emitter.work.out.as_body(),
            },
        );
        let Emitter { work, .. } = emitter;
        scratch.work = work;
        Ok(())
    }
}

/// Memory that lowering reuses from one item to the next.
#[derive(Drop)]
pub struct Scratch {
    pub(crate) erasure: Erasure,
    work: Work,
    pub(crate) locals: Vec<mir::Ty>,
    pub(crate) methods: mir::MethodBuf,
    pub(crate) variants: mir::VariantBuf,
}

impl Scratch {
    pub fn new() -> Self {
        Scratch {
            erasure: Erasure::empty(),
            work: Work::new(),
            locals: Vec::new(),
            methods: mir::MethodBuf::new(),
            variants: mir::VariantBuf::new(),
        }
    }
}

#[derive(Drop)]
pub(crate) struct Work {
    /// The innermost body being written.
    out: BodyBuf,
    flags: Flags,
    generic_callees: Vec<ItemId>,

    spare: Vec<BodyBuf>,
    spare_arms: Vec<ArmBuf>,
    spare_walk: Walk<Open>,
    /// Those of the latest location in memory.
    projections: Vec<Projection>,
    operands: Vec<Operand>,
    arguments: Vec<GenericArg>,
    keys: Vec<u128>,
}

impl Work {
    pub(crate) fn new() -> Self {
        Work {
            out: BodyBuf::new(),
            flags: Flags::new(),
            generic_callees: Vec::new(),
            spare: Vec::new(),
            spare_arms: Vec::new(),
            spare_walk: Walk::new(),
            projections: Vec::new(),
            operands: Vec::new(),
            arguments: Vec::new(),
            keys: Vec::new(),
        }
    }
}

pub(crate) fn add_local_types(function: Ranged<'_>, erasure: &Erasure, types: &mut Vec<mir::Ty>)
    requires room { HasRoom function.function.now 0 }
    requires types { KnowsDeclared erasure.now function.function.now }
    ensures count {
        length types.old + function.function.now.parameter_count
        ≤ length types.new
    }
    ensures value {
        (s : Scene)
        → IsErasureOf s function.function.now erasure.now
        → map ty_of types.new
          ≡ map ty_of types.old ++ local_types (lang s) (typed s) s.convention
    }
{
    for index in 0..count_with_flags(function) {
        types.push(local_type(function, erasure, Variable::from_index(index)));
    }
    append(
        types,
        &[
            mir::Ty::NonNull,
            mir::Ty::NonNull,
            mir::Ty::Usize,
            U32,
            mir::Ty::Unit,
            mir::Ty::RawPointer,
            mir::Ty::NonNull,
            mir::Ty::NonNull,
        ],
    );
}

/// A flag is numbered as a further variable.
fn local_type(function: Ranged<'_>, erasure: &Erasure, variable: Variable) -> mir::Ty
    requires has { HasLocal function.function.now variable }
    requires types { KnowsDeclared erasure.now function.function.now }
    ensures {
        (s : Scene)
        → IsErasureOf s function.function.now erasure.now
        → variable.field-0 < length (tables s).declarations + length (tables s).flagged
        → slice_get (local_types (lang s) (typed s) s.convention) variable.field-0 ≡ Some (ty_of result)
    }
{
    if variable.index() >= function.variable_count() {
        return mir::Ty::Bool;
    }
    let declaration = function.declaration(variable);
    if declaration.home == Home::InLocal {
        erasure.ty(declaration.ty)
    } else {
        mir::Ty::NonNull
    }
}

fn count_with_flags(function: Ranged<'_>) -> u32
    requires { HasRoom function.function.now 0 }
    ensures {
        result ≡ length function.function.now.tables.declarations
          + length function.function.now.tables.flagged
    }
{
    function.variable_count() + function.flagged().len() as u32
}

/// The temporaries, and the result of `poll`.
const SCRATCH_LOCALS: usize = 9;

/// These locals follow the variables' and the flags.
#[derive(Clone, Copy)]
struct Temporaries {
    cursor: Local,
    table: Local,
    count: Local,
    tag: Local,
    unit: Local,
    /// The cursor for a raw pointer.
    raw: Local,
    /// The elements along a path take turns with these, so no later step depends on an index.
    element: Local,
    other_element: Local,
}

impl Temporaries {
    ghost { from Rattle.lower.specs.Internal.Scene use temporaries_from };

    fn new(function: Ranged<'_>, first_variable: Local) -> Self
        ensures room { HasRoom function.function.now first_variable }
        ensures value {
            result ≡ temporaries_from (
              first_variable
              + (length function.function.now.tables.declarations
                  + length function.function.now.tables.flagged))
        }
    {
        let locals = first_variable as usize + function.variable_count() as usize;
        let cursor = to_u32(locals + function.flagged().len() + SCRATCH_LOCALS)
            - SCRATCH_LOCALS as u32;
        Temporaries {
            cursor,
            table: cursor + 1,
            count: cursor + 2,
            tag: cursor + 3,
            unit: cursor + 4,
            raw: cursor + 5,
            element: cursor + 6,
            other_element: cursor + 7,
        }
    }
}

/// A body that the walk is inside.
#[derive(Drop)]
enum Open {
    /// Its statements join the body around it.
    Scope,
    /// It is part of a statement. The buffer has the body around that statement.
    Part(Part, BodyBuf),
}

#[derive(Drop)]
enum Part {
    /// All that follows this variable in its scope.
    Storage(Variable),
    Block,
    Loop,
    OnTrue {
        condition: body::Operand,
        on_false: Body,
    },
    OnFalse {
        condition: body::Operand,
        on_true: BodyBuf,
    },
    Arm(body::Arm, Switch),
    Otherwise(Switch),
}

#[derive(Drop)]
struct Switch {
    key: Local,
    arms: body::Arms,
    otherwise: Body,
    /// How many arms the walk has entered.
    entered: usize,
    lowered: ArmBuf,
}

#[derive(Drop)]
pub(crate) struct Emitter<'a, 'f, 'e> {
    items: &'a Items,
    local_items: LocalItems<'a>,
    function: Ranged<'f>,
    erasure: &'e Erasure,
    first_variable: Local,
    temporaries: Temporaries,
    frame: Option<Frame<'f>>,
    work: Work,
}

impl<'a, 'f, 'e> Emitter<'a, 'f, 'e> {
    ghost { from Rattle.body.specs.Internal.Readers use FollowInside };
    ghost { use Rattle.body.specs.Lowering as Lower };
    ghost { from Rattle.body.specs.Lowering use ◌≔◌ };
    ghost { from Rattle.body.specs.Meaning use body_at, numbers };
    ghost { from Rattle.body.specs.Ranges use HasPoint, HasVariable, StatementIn };
    ghost { from Rattle.body.specs.Storage use stored };
    ghost { from Rattle.body.specs.Structure use IsStatement };
    ghost { from Rattle.body.specs.Typing use IsTypedStatement };
    ghost { from Rattle.body.types use handle-Point as Point };
    ghost { from Rattle.lower.specs.Internal.Calling use AreSeen };
    ghost { from Rattle.lower.specs.Internal.Causes use HasCauseIn };
    ghost {
      from Rattle.lower.specs.Internal.Emitting use
        ArePlainLocals, Emits, IsAtPoint, IsNested, Keeps, KeepsBuffers, Writes
    };
    ghost { from Rattle.lower.specs.Internal.Finishing use CanFinish };
    ghost {
      from Rattle.lower.specs.Internal.Ready use
        EndsInside, FlagsNoIndexed, IsInBody, IsReady, IsStarted, Serves, body_in, lang_in_use,
        world_by, world_in
    };
    ghost {
      from Rattle.lower.specs.Internal.Scene use
        Fits, Scene, Starts, lang as lang_in, number, tables, typed
    };
    ghost { from Rattle.lower.specs.Internal.Walking use Begins, Finishes, IsWalking };
    ghost { from Rattle.lower.specs.Known use known_of };
    ghost { from Rattle.lower.specs.Order use statement_uses };
    ghost { from Rattle.mir.specs.Bodies use body_of };
    ghost { from Rattle.mir.specs.Meaning use rvalue_of };
    ghost { from RattleLemmas.Quantifiers use All };
    ghost { from RattleLemmas.Results use IfErr, OnOk };
    ghost { from RattleLemmas.Tests use IsTrue };
    ghost { from RattleLanguage.Options use is_some };
    ghost { use RattleLanguage.Syntax as Mir };
    ghost { from std.Option use some };

    pub(crate) fn new(
        cx: &Context<'a>,
        function: Ranged<'f>,
        erasure: &'e Erasure,
        first_variable: Local,
        mut work: Work,
    ) -> Self
        requires serves { Serves erasure.now (world_by cx.now) function.function.now }
        requires flags { FlagsNoIndexed cx.now function.function.now }
        ensures started { IsStarted result }
        ensures items { result.items.now ≡ cx.now.items.now }
        ensures local_items { result.local_items.all.now ≡ cx.now.local.now }
        ensures function { body_in result ≡ function.function.now }
        ensures erasure { result.erasure.now ≡ erasure.now }
        ensures frame { result.frame ≡ None }
        ensures fits {
            (s : Scene)
            → Starts s
                (known_of cx.now.items.now cx.now.local.now)
                function.function.now erasure.now first_variable
            → Fits s result
        }
        ensures out { body_of result.work.out ≡ Mir.skip }
    {
        work.out.clear();
        work.flags.fill(function);

        Emitter {
            items: cx.items,
            local_items: cx.local_items(),
            function,
            erasure,
            first_variable,
            temporaries: Temporaries::new(function, first_variable),
            frame: None,
            work,
        }
    }

    /// The MIR of the statement at this point, if nothing has been written yet.
    pub(crate) fn one_statement(&mut self, point: body::Point) -> Result<BodyBuf, Error>
        requires ready { IsReady self.old }
        requires point { HasPoint (body_in self.old) point }
    {
        let function = self.function;
        let mut walk = Walk::new();
        self.statement(&mut walk, function.statement(point))?;
        self.finish(&mut walk)?;
        Ok(std::mem::replace(&mut self.work.out, BodyBuf::new()))
    }

    fn cx(&self) -> Context<'a>
        ensures items { result.items.now ≡ self.now.items.now }
        ensures local { result.local.now ≡ self.now.local_items.all.now }
    {
        Context::new(self.items, self.local_items.all, self.local_items.index)
    }

    pub(crate) fn report_callees(&mut self, caller: ItemId, out: &mut Lowered)
        ensures keeps { Keeps self.old self.new }
        ensures body { self.new.work.out ≡ self.old.work.out }
        ensures functions { out.new.functions ≡ out.old.functions }
        ensures declarations { out.new.declarations ≡ out.old.declarations }
    {
        for &callee in &self.work.generic_callees {
            out.add_generic_call(caller, callee);
        }
        self.forget_callees();
    }

    pub(crate) fn forget_callees(&mut self)
        ensures keeps { Keeps self.old self.new }
        ensures body { self.new.work.out ≡ self.old.work.out }
    {
        self.work.generic_callees.clear();
    }

    #[inline]
    fn local(&self, variable: Variable) -> Local
        requires started { IsStarted self.now }
        requires has { HasLocal (body_in self.now) variable }
        ensures { result ≡ self.now.first_variable + variable.field-0 }
    {
        self.first_variable + variable.index()
    }

    fn set(&mut self, local: Local, rvalue: Rvalue<'_>)
        ensures writes { Writes self.old self.new (λ _. some (local ≔ rvalue_of rvalue)) }
        ensures buffers { KeepsBuffers self.old self.new }
    {
        self.work.out.push(&mir::Statement::Assign(local, rvalue));
    }

    /// Starts a nested body, and gives the outer one for `close`.
    fn open(&mut self) -> BodyBuf
        ensures keeps { Keeps self.old self.new }
        ensures outer { result ≡ self.old.work.out }
        ensures inner { body_of self.new.work.out ≡ Mir.skip }
    {
        let mut inner = match self.work.spare.pop() {
            Some(buffer) => buffer,
            None => BodyBuf::new(),
        };
        inner.clear();
        std::mem::replace(&mut self.work.out, inner)
    }

    fn close(&mut self, outer: BodyBuf) -> BodyBuf
        ensures keeps { Keeps self.old self.new }
        ensures inner { result ≡ self.old.work.out }
        ensures outer { self.new.work.out ≡ outer }
    {
        std::mem::replace(&mut self.work.out, outer)
    }

    fn body(&mut self, body: Body) -> Result<(), Error>
        requires ready { IsReady self.old }
        requires inside { EndsInside self.old body }
        ensures keeps { OnOk result (Keeps self.old self.new) }
        ensures emits {
            IsNested self.old body
            → Emits self.old self.new result (λ s.
              Lower.lower_body
                (lang_in s)
                (typed s)
                s.convention
                (body_at (number s) (tables s) body.field-0))
        }
    {
        let mut walk = std::mem::replace(&mut self.work.spare_walk, Walk::new());
        walk.start(body);
        self.finish(&mut walk)?;
        self.work.spare_walk = walk;
        Ok(())
    }

    /// Writes all that the walk has left.
    fn finish(&mut self, walk: &mut Walk<Open>) -> Result<(), Error>
        requires ready { IsReady self.old }
        requires walk { CanFinish self.old walk.old }
        ensures keeps { OnOk result (Keeps self.old self.new) }
        ensures finishes {
            IsWalking self.old walk.old → Finishes self.old self.new walk.old result
        }
        ensures cause { IfErr result (HasCauseIn self.old) }
    {
        let function = self.function;
        let has_flags = !function.flagged().is_empty();

        'points: loop {
            let Some(point) = walk.next_point() else {
                match walk.leave() {
                    Some(Open::Scope) => {}
                    Some(Open::Part(part, outer)) => {
                        let inner = self.close(outer);
                        self.after_part(walk, part, inner);
                    }
                    None => return Ok(()),
                }
                continue;
            };
            let statement = function.statement(point);

            // MIR has no scope for locals, so what is inside one joins this body.
            if let Statement::Scope(variables, inner) = *statement
                && self.are_plain_locals(function.variables(variables))
            {
                walk.go_to(inner.start());
                continue;
            }

            walk.go_to(function.end_of(point));
            if has_flags {
                flags::clear_lent_flags(self, statement);
            }
            self.statement(walk, statement)?;
            // A statement that the walk enters changes no flag, so its bodies may come later.
            if has_flags {
                flags::update_flags(self, statement);
            }
        }
    }

    /// Whether none of them needs memory or a flag.
    fn are_plain_locals(&self, variables: &[Variable]) -> bool
        requires { All (HasVariable (body_in self.now)) variables.now }
        ensures {
            IsTrue result → (s : Scene) → Fits s self.now → ArePlainLocals s (numbers variables.now)
        }
    {
        for &variable in variables {
            if self.function.declaration(variable).home != Home::InLocal
                || self.work.flags.first_of(variable).is_some()
            {
                return false;
            }
        }
        true
    }

    /// Writes the statement, or enters its first body.
    #[inline(always)]
    fn statement(&mut self, walk: &mut Walk<Open>, statement: &Statement) -> Result<(), Error>
        requires ready { IsReady self.old }
        requires stored { IsInBody self.old statement.now }
        requires in_range { StatementIn (body_in self.old) statement.now }
        requires typed { IsTypedStatement (world_in self.old) (body_in self.old) statement.now }
        requires structured {
            IsStatement
              (world_in self.old)
              (lang_in_use self.old)
              (body_in self.old)
              (is_some self.old.frame)
              statement.now
        }
        requires visited {
            AreSeen self.old (statement_uses (stored (body_in self.old).tables) statement.now)
        }
        requires inner { (point : Point) × FollowInside (body_in self.old) point statement.now }
        requires walk { CanFinish self.old walk.old }
        ensures walk { OnOk result (CanFinish self.new walk.new) }
        ensures keeps { OnOk result (Keeps self.old self.new) }
        ensures begins {
            IsAtPoint self.old statement.now
            → Begins self.old self.new walk.old walk.new statement.now result
        }
        ensures cause { IfErr result (HasCauseIn self.old) }
    {
        let function = self.function;
        match *statement {
            Statement::Assign(to, rvalue) => values::assign(self, to, rvalue)?,
            Statement::Call(to, callee, operands) => calls::call(
                self,
                self.local(to),
                function.callee(callee),
                function.operands(operands),
            )?,
            Statement::Write(place, value) => places::write(self, place, value)?,
            Statement::Replace(place, value, witness) => {
                places::replace(self, place, value, witness)?
            }
            Statement::Drop(place, witness) => flags::drop_if_full(self, place, witness)?,

            Statement::Scope(variables, body) => {
                self.scope(walk, function.variables(variables), body)
            }
            Statement::Branch(condition, on_true, on_false) => self.enter(
                walk,
                on_true,
                Part::OnTrue {
                    condition,
                    on_false,
                },
            ),
            Statement::Switch(place, arms, otherwise) => {
                self.switch(walk, place, arms, otherwise)?
            }
            Statement::Block(body) => self.enter(walk, body, Part::Block),
            Statement::Loop(body) => self.enter(walk, body, Part::Loop),

            Statement::Exit(depth) => self.work.out.push(&mir::Statement::Exit(depth)),
            Statement::Return(value) => frame::finish_with(self, values::operand(self, value)),
            Statement::Unreachable => self.work.out.push(&mir::Statement::Unreachable),
            Statement::Await(it, _) => frame::suspend(self, it)?,
            Statement::Unpack(..) => {}
            Statement::Note(it) => frame::note(self, it),
        }
        Ok(())
    }
}

/// The local for a `dyn`'s table, in a function that isn't a coroutine.
pub(crate) fn table_local_of(function: Ranged<'_>) -> Local
    ensures {
        result ≡ variables_of function.function.now + flags_in function.function.now + 1
    }
{
    to_u32(function.variable_count() as usize + function.flagged().len() + 1)
}
