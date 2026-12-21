// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bodies that open a `dyn`, as `Opening.antt` has them.
//!
//! Such a body is first lowered as if its callers chose the hidden types. Each call that opens one then
//! becomes a `with_witness` around the rest of its body.

mod numbering;
mod unopened;

use crate::built_in::BuiltIn;
use crate::checked::{after, to_u32};
use crate::emitter::table_local_of;
use crate::{Context, Erasure, Error, Lowered, Scratch};
use base::ItemId;
use body::{Callee, Point, Ranged};
use known::Function;
use mir::{
    Arm, ArmBuf, Body, BodyBuf, FunctionRef, GenericArg, List, Local, Operand, Rvalue, Statement,
    TermIndex,
};
pub use numbering::{Numbering, Scope};
use std::mem::replace;
use types::{Head, LangItem, Ty};
pub use unopened::Unopened;

/// Where an opening's parameters are in a `dyn`'s table.
#[derive(Drop)]
pub struct Opening {
    /// The hidden type's term, which is the table's first part.
    ty: TermIndex,
    trait_id: ItemId,
    /// The witness that is the table itself, or else those that are its other parts.
    whole: Option<TermIndex>,
    parts: Vec<TermIndex>,
}

impl Opening {
    pub fn trait_id(&self) -> ItemId {
        self.trait_id
    }

    /// How many witnesses the table has as parts.
    pub fn bundled(&self) -> usize {
        self.parts.len()
    }
}

impl<'a> Context<'a> {
    ghost { from Rattle.lower.specs.Known use known_of };
    ghost { from Rattle.lower.specs.Lowers use LowersFunction, OnlyGrows, RefusesFunction };
    ghost { from Rattle.lower.specs.Opens use LowersWithOpenings, RefusesToOpen, own_parameters };
    ghost { from RattleLemmas.Results use IfErr, MatchResult, OnOk };
    ghost { from RattleLemmas.Options use IfSome };

    /// Like `function`, but the body may open `dyn`s.
    pub fn function_with_openings(
        admitted: Function<'_>,
        id: ItemId,
        scratch: &mut Scratch,
        out: &mut Lowered,
    ) -> Result<(), Error>
        ensures lowers {
            let function = admitted.body.function.now in
            own_parameters admitted.items.now admitted.local.now id function ≡ None
            → OnOk result (
                LowersFunction
                  (known_of admitted.items.now admitted.local.now)
                  id function out.old out.new)
        }
        ensures encloses {
            let known = known_of admitted.items.now admitted.local.now in
            let function = admitted.body.function.now in
            IfSome
              (own_parameters admitted.items.now admitted.local.now id function)
              λ own.
                MatchResult result
                  (λ _. LowersWithOpenings known id function own out.old out.new)
                  (RefusesToOpen known function own)
        }
        ensures grows { OnlyGrows out.old out.new }
        ensures refuses {
            let function = admitted.body.function.now in
            own_parameters admitted.items.now admitted.local.now id function ≡ None
            → IfErr result (
                RefusesFunction
                  (known_of admitted.items.now admitted.local.now)
                  function)
        }
    {
        let (cx, function) = (
            Context::new(admitted.items(), admitted.local(), admitted.index()),
            admitted.body(),
        );
        let all = function.generics().parameters().len();
        let own = match cx.find(id) {
            Some(item) if item.generics().parameters().len() < all => item
                .generics()
                .parameters()
                .len(),
            _ => return Context::function(admitted, id, scratch, out),
        };

        let mut generic = Lowered::new();
        cx.function_in(id, function, scratch, &mut generic)?;
        for &(caller, callee) in generic.generic_calls() {
            if !opens(&cx, callee) {
                out.add_generic_call(caller, callee);
            }
        }
        for (_, packed) in generic.functions() {
            enclose(&cx, id, function, &scratch.erasure, own, &packed.get(), out)?;
        }
        Ok(())
    }
}

ghost { from Rattle.body.specs.Ranges use HasPoint };
ghost { from Rattle.body.specs.Types.Function use Function as stored_Function_ };
ghost { from Rattle.lower.specs.Internal.Erasures.Erasing use known_by };
ghost {
  from Rattle.lower.specs.Internal.Finding use
    AreOpeningsFor, Encloses, FailsToEnclose, HasNoOpening, HasNoOpenings, IsOpeningFor,
    NumbersParameters, all_terms
};
ghost { from Rattle.lower.specs.Internal.Renumbering use Gives };
ghost { use Rattle.lower.specs.Internal.Rewriting as spec };
ghost { use Rattle.lower.specs.Internal.Scoping as scoping };
ghost { from Rattle.lower.specs.Known use Known };
ghost { from Rattle.lower.specs.Lowers use OnlyGrows };
ghost { use Rattle.lower.specs.Opens as Openss_of };
ghost { from Rattle.mir.specs.Items use written_function_of };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome, IsSomeAnd };
ghost { from RattleLemmas.Quantifiers use Contains };
ghost { from RattleLemmas.Results use MatchResult };
ghost { from native.List use get_elem? as slice_get };

fn enclose(
    cx: &Context<'_>,
    id: ItemId,
    function: Ranged<'_>,
    erasure: &Erasure,
    own: usize,
    generic: &mir::Function<'_>,
    out: &mut Lowered,
) -> Result<(), Error>
    requires numbers { NumbersParameters (known_by cx.now) function.function.now erasure.now }
    requires own { own ≤ length function.function.now.generics.parameters }
    requires count {
        generic.now.generics.parameter_count ≡ all_terms (known_by cx.now) function.function.now
    }
    ensures encloses {
        let f = function.function.now in
        let written = written_function_of generic.now in
        MatchResult result
          (λ _. Encloses (known_by cx.now) f id own written out.old out.new)
          (FailsToEnclose (known_by cx.now) f own written)
    }
    ensures grows { OnlyGrows out.old out.new }
{
    let (outside, numbering) = Numbering::outermost(generic, terms_before(erasure, own));
    let openings = openings_in(cx, function, erasure)?;
    let parameters = numbering
        .types(generic.parameters.clone())
        .ok_or(Error::MisplacedOpening)?;
    let result = numbering.ty(generic.result).ok_or(Error::MisplacedOpening)?;
    let mut rewriter = Rewriter {
        openings,
        cursor: table_local_of(function) - 1,
        table: table_local_of(function),
        numbering,
        out: BodyBuf::new(),
        first: BodyBuf::new(),
    };
    rewriter.run(cx, generic).ok_or(Error::MisplacedOpening)?;

    out.define(
        id,
        &mir::Function {
            generics: mir::Generics {
                parameter_count: terms_before(erasure, own),
                terms: outside.terms.as_list(),
            },
            parameters: List::new(&parameters),
            result,
            variables: List::new(after(&outside.variables, generic.parameters.len())),
            entry: mir::Entry::Start,
            body: rewriter.out.as_body(),
        },
    );
    Ok(())
}

fn opens(cx: &Context<'_>, callee: ItemId) -> bool
    ensures { result ≡ Openss_of.opens (known_by cx.now) callee }
{
    cx.items.lang(LangItem::OpenRef) == Some(callee)
        || cx.items.lang(LangItem::OpenMut) == Some(callee)
        || cx.items.lang(LangItem::OpenBox) == Some(callee)
}

fn is_opened_by(cx: &Context<'_>, callee: &FunctionRef<'_>) -> bool
    ensures { result ≡ spec.is_opened_by cx.now callee.now }
{
    matches!(callee, FunctionRef::Function(id, _) if opens(cx, *id))
}

fn openings_in(
    cx: &Context<'_>,
    function: Ranged<'_>,
    erasure: &Erasure,
) -> Result<Vec<Opening>, Error>
    requires { NumbersParameters (known_by cx.now) function.function.now erasure.now }
    ensures {
        let f = function.function.now in
        MatchResult result
          (λ all. AreOpeningsFor (known_by cx.now) f (Openss_of.opened (known_by cx.now) f) all)
          (HasNoOpenings (known_by cx.now) f)
    }
{
    let mut openings = Vec::new();
    for point in 0..function.body().end().index() {
        if let Some((hidden, object)) = opened_at(cx, function, Point::from_index(point)) {
            openings.push(opening(cx, function, erasure, hidden, object)?);
        }
    }
    Ok(openings)
}

/// The generic arguments of a call that opens a `dyn`.
fn opened_at(cx: &Context<'_>, function: Ranged<'_>, point: Point) -> Option<(Ty, Ty)>
    requires { HasPoint function.function.now point }
    ensures value {
        let f = function.function.now in
        IsSomeAnd
          (slice_get f.tables.nodes point.field-0)
          λ node. result ≡ Openss_of.opened_at (known_by cx.now) f node
    }
    ensures has {
        let table = function.function.now.table in
        IfSome result λ it. Has table it.0 × Has table it.1
    }
{
    if let body::Statement::Call(_, callee, _) = *function.statement(point)
        && let Callee::Function(id, arguments) = function.callee(callee)
        && opens(cx, id)
    {
        return as_pair(function.terms(arguments));
    }
    None
}

fn as_pair(types: &[Ty]) -> Option<(Ty, Ty)>
    ensures value { result ≡ Openss_of.as_pair types.now }
    ensures listed { IfSome result λ it. Contains types.now it.0 × Contains types.now it.1 }
{
    match *types {
        [first, second] => Some((first, second)),
        _ => None,
    }
}

/// `hidden` and `object` are the call's generic arguments. A `dyn` of one trait other than `Drop`
/// points to that trait's table, and any other to a bundle with `Drop` first.
fn opening(
    cx: &Context<'_>,
    function: Ranged<'_>,
    erasure: &Erasure,
    hidden: Ty,
    object: Ty,
) -> Result<Opening, Error>
    requires hidden { Has function.function.now.table hidden }
    requires object { Has function.function.now.table object }
    requires numbers { NumbersParameters (known_by cx.now) function.function.now erasure.now }
    ensures {
        let f = function.function.now in
        MatchResult result
          (IsOpeningFor (known_by cx.now) f (hidden, object))
          (HasNoOpening (known_by cx.now) f (hidden, object))
    }
{
    let (table, drop_trait) = (function.table(), cx.lang(LangItem::Drop)?);
    let Head::Parameter(first) = table.head_at(hidden) else {
        return Err(Error::MisplacedOpening);
    };
    let ty = erasure
        .term_of_parameter(first as usize)
        .ok_or(Error::MisplacedOpening)?;

    let (mut parameter, mut parts, mut last) = (first as usize, Vec::new(), drop_trait);
    for &bound in table.children_at(object) {
        parameter += 1;
        if let (Head::Bound { trait_id, .. }, Some(term)) = (
            table.head_at(bound),
            erasure.term_of_parameter(parameter),
        ) {
            let position = if trait_id == drop_trait {
                0
            } else {
                parts.len()
            };
            parts.insert(position, term);
            last = trait_id;
        }
    }

    if parts.len() == 1 && last != drop_trait {
        return Ok(Opening {
            ty,
            trait_id: last,
            whole: parts.pop(),
            parts,
        });
    }
    let trait_id = BuiltIn::Bundle(parts.len() + 1).checked_id()?;
    Ok(Opening {
        ty,
        trait_id,
        whole: None,
        parts,
    })
}

/// How many of MIR's generic parameters the first `count` of a body's are.
fn terms_before(erasure: &Erasure, count: usize) -> u32
    ensures bounded {
        (known : Known) (f : stored_Function_)
        → NumbersParameters known f erasure.now
        → result ≤ all_terms known f
    }
    ensures value {
        (known : Known) (f : stored_Function_)
        → NumbersParameters known f erasure.now
        → count ≤ length f.generics.parameters
        → result ≡ Openss_of.terms_before known f count
    }
{
    let mut terms = 0;
    for parameter in 0..count {
        if let Some(term) = erasure.term_of_parameter(parameter) {
            terms = to_u32(term as usize + 1);
        }
    }
    terms
}

/// A statement whose body is being written.
#[derive(Drop)]
enum Around<'a> {
    Storage(Local, mir::Ty),
    /// With the numbering outside it.
    Witness(ItemId, Scope, Numbering),
    Then(Operand, Body<'a>),
    Else(Operand, BodyBuf),
    /// With this arm's keys, and the arms before and after it.
    Arm(Operand, List<'a, u128>, ArmBuf, List<'a, Arm<'a>>, Body<'a>),
    Otherwise(Operand, ArmBuf),
    Block,
    Loop,
}

/// What comes after one step of rewriting.
#[derive(Drop)]
enum Next<'a> {
    Continue,
    Enter(Around<'a>, Body<'a>),
}

#[derive(Drop)]
struct Rewriter {
    openings: Vec<Opening>,
    cursor: Local,
    table: Local,
    numbering: Numbering,
    /// The innermost body that is being written.
    out: BodyBuf,
    /// What the next body starts with.
    first: BodyBuf,
}

impl Rewriter {
    ghost {
      from Rattle.lower.specs.Internal.Rewriting use
        Begins, Ends, IsBetweenSteps, Opens, Rewrites, job_of
    };
    ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
    ghost { from Rattle.mir.specs.Items use written_function_of };
    ghost { from RattleLanguage.Syntax use skip, ◌⨾◌ };

    /// It fails if a statement names a term or a local outside its scope.
    fn run<'a>(&mut self, cx: &Context<'_>, generic: &mir::Function<'a>) -> Option<()>
        requires ready { IsBetweenSteps (written_function_of generic.now) self.old }
        requires empty { body_of self.old.out ≡ skip }
        ensures { Rewrites (job_of cx.now self.old generic.now) self.old self.new result }
    {
        // Each open statement, with what has been written before it and what is left after it.
        let mut open = Vec::new();
        let mut rest = generic.body.clone();
        loop {
            let next = if let Some(statement) = rest.next() {
                self.begin(cx, generic, statement, &mut rest)?
            } else if let Some((around, before, after)) = open.pop() {
                rest = after;
                let inside = replace(&mut self.out, before);
                self.end(around, inside)
            } else {
                return Some(());
            };

            if let Next::Enter(around, body) = next {
                let first = replace(&mut self.first, BodyBuf::new());
                open.push((
                    around,
                    replace(&mut self.out, first),
                    replace(&mut rest, body),
                ));
            }
        }
    }

    fn begin<'a>(
        &mut self,
        cx: &Context<'_>,
        generic: &mir::Function<'a>,
        statement: Statement<'a>,
        rest: &mut Body<'a>,
    ) -> Option<Next<'a>>
        requires { IsBetweenSteps (written_function_of generic.now) self.old }
        ensures {
            Begins
              (job_of cx.now self.old generic.now)
              self.old self.new
              (statement_of statement ⨾ body_of rest.old)
              result
              (body_of rest.new)
        }
    {
        Some(match statement {
            Statement::Call(pointer, callee, operands) if is_opened_by(cx, &callee) => {
                let values = self.numbering.operands(operands)?;
                let around = self.open(generic, pointer, first_argument(callee)?, &values)?;
                Next::Enter(around, replace(rest, Body::empty()))
            }
            Statement::WithStorage(local, ty, body) => Next::Enter(
                Around::Storage(self.numbering.local(local)?, self.numbering.ty(ty)?),
                body,
            ),
            Statement::Cond(test, on_true, on_false) => Next::Enter(
                Around::Then(self.numbering.operand(test)?, on_false),
                on_true,
            ),
            Statement::Switch(subject, arms, otherwise) => next_arm(
                self.numbering.operand(subject)?,
                ArmBuf::new(),
                arms,
                otherwise,
            ),
            Statement::Block(body) => Next::Enter(Around::Block, body),
            Statement::Loop(body) => Next::Enter(Around::Loop, body),
            simple => {
                self.numbering.add_statement(simple, &mut self.out)?;
                Next::Continue
            }
        })
    }

    fn open<'a>(
        &mut self,
        generic: &mir::Function<'a>,
        pointer: Local,
        hidden: GenericArg,
        operands: &[Operand],
    ) -> Option<Around<'a>>
        requires { IsBetweenSteps (written_function_of generic.now) self.old }
        ensures {
            Opens
              (written_function_of generic.now)
              self.old self.new pointer hidden operands.now result
        }
    {
        let opening = opening_of(&self.openings, hidden)?;
        if self.numbering.term(opening.ty).is_some() {
            return None;
        }
        let (trait_id, (scope, inside)) = (
            opening.trait_id,
            self.numbering.enter(generic, opening),
        );

        let (&words, others) = operands.split_first()?;
        let data = if others.is_empty() {
            self.numbering.local(pointer)?
        } else {
            inside.add_owner(generic, pointer, self.cursor, others, &mut self.first)?;
            self.cursor
        };
        self.out
            .push(&Statement::Assign(data, Rvalue::Extract(words, 0, 0)));
        self.out.push(&Statement::Assign(self.table, Rvalue::Extract(words, 0, 1)));
        Some(Around::Witness(trait_id, scope, replace(&mut self.numbering, inside)))
    }

    fn end<'a>(&mut self, around: Around<'a>, inside: BodyBuf) -> Next<'a>
        ensures { Ends self.old self.new around (body_of inside) result }
    {
        match around {
            Around::Storage(local, ty) => {
                self.out
                    .push(&Statement::WithStorage(local, ty, inside.as_body()))
            }
            Around::Witness(trait_id, scope, outside) => {
                self.numbering = outside;
                self.out.push(&Statement::WithWitness(
                    Operand::Copy(self.table),
                    trait_id,
                    scope.terms.as_list(),
                    List::new(&scope.variables),
                    inside.as_body(),
                ));
            }
            Around::Then(test, on_false) => {
                return Next::Enter(Around::Else(test, inside), on_false);
            }
            Around::Else(test, on_true) => {
                self.out.push(&Statement::Cond(test, on_true.as_body(), inside.as_body()))
            }
            Around::Arm(subject, keys, mut done, arms, otherwise) => {
                done.push(&Arm {
                    keys,
                    body: inside.as_body(),
                });
                return next_arm(subject, done, arms, otherwise);
            }
            Around::Otherwise(subject, done) => self.out.push(&Statement::Switch(
                subject,
                done.as_list(),
                inside.as_body(),
            )),
            Around::Block => self.out.push(&Statement::Block(inside.as_body())),
            Around::Loop => self.out.push(&Statement::Loop(inside.as_body())),
        }
        Next::Continue
    }
}

fn first_argument(callee: FunctionRef<'_>) -> Option<GenericArg>
    ensures { result ≡ spec.first_argument callee }
{
    match callee {
        FunctionRef::Function(_, mut arguments) => arguments.next(),
        _ => None,
    }
}

fn opening_of(openings: &[Opening], hidden: GenericArg) -> Option<&Opening>
    ensures value {
        Gives
          (spec.opening_of_argument openings.now hidden)
          (λ it. scoping.opening_of it.now)
          result
    }
    ensures listed { IfSome result λ it. Contains openings.now it.now }
{
    for opening in openings {
        if matches!(hidden, GenericArg::Known(term) if term == opening.ty) {
            return Some(opening);
        }
    }
    None
}

fn next_arm<'a>(
    subject: Operand,
    done: ArmBuf,
    mut arms: List<'a, Arm<'a>>,
    otherwise: Body<'a>,
) -> Next<'a>
    ensures { result ≡ spec.next_arm subject done arms otherwise }
{
    match arms.next() {
        Some(Arm { keys, body }) => Next::Enter(
            Around::Arm(subject, keys, done, arms, otherwise),
            body,
        ),
        None => Next::Enter(Around::Otherwise(subject, done), otherwise),
    }
}
