// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes one round of the loop.

ghost { from Rattle.mir.specs.Bodies use append, body_of, statement_of };
ghost { from Rattle.mir.specs.Items use function_of, written_function_of };
ghost { from Rattle.mir.specs.Meaning use function_ref_of, operand_of, option_of, ty_of };
ghost { from Rattle.mir.types use rvalue-Operand as Operand };
ghost { from Rattle.recursion.specs.Moving use GathersInVariable };
ghost {
  from Rattle.recursion.specs.Nesting use IsBefore, IsPartway, IsTurned, IsWritten, Leads, turning
};
ghost {
  from Rattle.recursion.specs.Steps use
    Ended, HasValue, IsDeclared, Paid, Passes, Stays, WroteFirst, beside
};
ghost {
  from Rattle.recursion.specs.Views use
    Describes, IsRound, OfFunction, join_of, maybe_join, move_of, word_of
};
ghost { from Rattle.recursion.types use owed-Owed as Owed };
ghost { from Rattle.stack.specs.Machine use GoesOn, lifted };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Syntax use skip, ◌⨾◌ };
ghost { from RattleLemmas.Options use IsSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleRecursion.Moves use moving };
ghost { from RattleRecursion.Owed use is_constant_of, type_of };
ghost {
  from RattleRecursion.Turning use
    can_gather, can_join, destination_of, every_inside, gathering, returning, starting
};
ghost { from std.List use map, reverse };

use crate::moves::{self, Move};
use crate::nesting::{Inner, Partway, first_body};
use crate::owed::{Join, Level, Owed, Walk, Word};
use crate::plan::Header;
use mir::{
    Body, BodyBuf, Element, Entry, Function, FunctionRef, Generics, IntTy, List, Local, Operand,
    PackedFunction, Preorder, Rvalue, Statement, Ty,
};
use stack::{Machine, Step, run};

#[derive(Drop)]
pub struct Turned {
    join: Option<Join>,
    round: BodyBuf,
    /// How many calls were turned.
    pub calls: u32,
}

/// Fails if the join doesn't suit the function, or no call is turned.
pub fn turn(header: &Header, join: Option<Join>, body: Body<'_>) -> Option<Turned>
    ensures { IsRound header.now (body_of body) result }
{
    if !can_join(header, join) {
        return None;
    }
    let mut turner = Turner {
        header,
        walk: Walk {
            join,
            result: header.result,
            levels: Vec::new(),
        },
        assigned: Vec::new(),
        calls: 0,
    };
    let round = run(&mut turner, (body, 0))?;
    if turner.calls == 0 {
        return None;
    }
    Some(Turned {
        join,
        round,
        calls: turner.calls,
    })
}

pub fn pack(function: &Function<'_>, turned: &Turned) -> PackedFunction
    ensures {
        function_of result ≡ record (written_function_of function.now) {
          body =
              starting (maybe_join turned.now.join) (Syntax.loop (body_of turned.now.round) ⨾ skip);
        }
    }
{
    let mut body = BodyBuf::new();
    if let Some(join) = turned.join {
        let start = Operand::Constant(join.word.ty(), join.operation.neutral());
        body.push(&Statement::Assign(join.gatherer, Rvalue::Operand(start)));
    }
    body.push(&Statement::Loop(turned.round.as_body()));
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: function.generics.parameter_count,
            terms: function.generics.terms.copy(),
        },
        parameters: function.parameters.copy(),
        result: function.result,
        variables: function.variables.copy(),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn can_join(header: &Header, join: Option<Join>) -> bool
    ensures gathers { IsTrue result → GathersInVariable header.now join }
    ensures theory {
        IsTrue result
        → (f : Syntax.Function) → Describes header.now f
        → can_join f (maybe_join join) ≡ true
    }
{
    let Some(join) = join else {
        return true;
    };
    if join.gatherer < header.parameter_count || !is_word(header.result, join.word) {
        return false;
    }
    is_declared(header, join.gatherer, join.word)
}

fn is_word(ty: Ty, word: Word) -> bool
    ensures { IsTrue result → ty_of ty ≡ type_of (word_of word) }
{
    ty == word.ty()
}

fn is_declared(header: &Header, local: Local, word: Word) -> bool
    ensures { IsTrue result → IsDeclared header.now local word }
{
    match header.declared_type(local) {
        Some(ty) => is_word(ty, word),
        None => false,
    }
}

fn gathering<'a>(join: Join, other: Operand) -> Statement<'a>
    ensures { statement_of result ≡ gathering (join_of join) (operand_of other) }
{
    let so_far = Operand::Copy(join.gatherer);
    let value = Rvalue::Binary(
        join.operation.wrapping_form(),
        join.word.ty(),
        so_far,
        other,
    );
    Statement::Assign(join.gatherer, value)
}

fn destination_of(statement: &Statement<'_>) -> Option<Local>
    ensures { option_of result ≡ destination_of (statement_of statement.now) }
{
    match statement {
        Statement::Assign(target, ..)
        | Statement::Vector(target, ..)
        | Statement::Bulk(target, ..)
        | Statement::Call(target, ..)
        | Statement::ReadConstant(target, ..)
        | Statement::WithStorage(target, ..) => Some(*target),
        _ => None,
    }
}

fn may_stay(join: Join, statement: &Statement<'_>) -> bool
    ensures { IsTrue result → Passes (beside join) λ may. may (statement_of statement.now) }
{
    !matches!(statement, Statement::Return(_)) && destination_of(statement) != Some(join.gatherer)
}

fn may_stay_inside(join: Join, statement: &Statement<'_>) -> bool
    ensures {
        IsTrue result → Passes (beside join) λ may. every_inside may (statement_of statement.now)
    }
{
    let mut walk = Preorder::new(Body::empty(), ());
    walk.enter(statement, ());
    'statements: while let Some(inner) = &walk.next_untagged() {
        if !may_stay(join, inner) {
            return false;
        }
        walk.enter(inner, ());
    }
    true
}

/// On every target.
fn is_constant_of(word: Word, bits: u128) -> bool
    ensures { IsTrue result → is_constant_of (word_of word) bits ≡ true }
{
    match word {
        Word::Sized(IntTy::U8 | IntTy::I8) => bits <= u8::MAX as u128,
        Word::Sized(IntTy::U16 | IntTy::I16) => bits <= u16::MAX as u128,
        Word::Sized(IntTy::U32 | IntTy::I32) => bits <= u32::MAX as u128,
        Word::Sized(IntTy::U64 | IntTy::I64) => bits <= u64::MAX as u128,
        Word::Sized(IntTy::U128 | IntTy::I128) => true,
        Word::Usize | Word::Isize => bits <= i32::MAX as u128,
    }
}

fn operands(mut list: List<'_, Operand>) -> Vec<Operand>
    ensures { result ≡ list }
{
    let mut found = Vec::new();
    'operands: while let Some(operand) = list.next() {
        found.push(operand);
    }
    found
}

fn write_moves(moves: &[Move], depth: u32, out: &mut BodyBuf)
    ensures {
        body_of out.new
        ≡ append (body_of out.old) (moving (map move_of moves.now) (Syntax.exit depth ⨾ skip))
    }
{
    'moves: for entry in moves {
        out.push(&Statement::Assign(entry.0, Rvalue::Operand(entry.1)));
    }
    out.push(&Statement::Exit(depth));
}

#[derive(Drop)]
pub(crate) struct Turner<'h, 'a> {
    header: &'h Header,
    walk: Walk<'a>,
    /// Variables that are sure to have values.
    assigned: Vec<Local>,
    calls: u32,
}

type Next<'a> = Step<(Body<'a>, u32), (Inner<'a>, Partway<'a>), Option<BodyBuf>>;

/// A task is a body to rewrite, with its depth.
impl<'h, 'a> Machine<(Body<'a>, u32)> for Turner<'h, 'a> {
    type Frame = (Inner<'a>, Partway<'a>);

    type Value = Option<BodyBuf>;

    ghost contract = { lifted turning };

    fn start(&mut self, task: (Body<'a>, u32)) -> Next<'a> {
        let (rest, depth) = task;
        self.statements(Partway {
            rest,
            out: BodyBuf::new(),
            depth,
            known: self.assigned.len(),
        })
    }

    fn resume(&mut self, frame: Self::Frame, value: Option<BodyBuf>) -> Next<'a> {
        let (inner, outer) = frame;
        match value {
            Some(written) => self.close(written, inner, outer),
            None => Step::Done(None),
        }
    }
}

// In these methods, `depth` counts the blocks and loops around the code.
impl<'h, 'a> Turner<'h, 'a> {
    /// Writes as far as the next statement that has bodies to rewrite.
    fn statements(&mut self, mut it: Partway<'a>) -> Next<'a>
        requires { GathersInVariable self.old.header.now self.old.walk.join }
        ensures { Leads (IsPartway self.old it) self.new result }
    {
        'statements: while let Some(statement) = it.rest.next() {
            if self.ends_round(&statement, it.rest.clone(), it.depth, &mut it.out) {
                return self.finish(it);
            }
            if let Some((body, inner)) = first_body(&statement) {
                self.walk.levels.push(Level::Rest(it.rest.clone()));
                return self.enter(body, inner, it);
            }
            if !self.keep(&statement, &mut it.out) {
                return Step::Done(None);
            }
        }
        self.finish(it)
    }

    fn finish(&mut self, it: Partway<'a>) -> Next<'a>
        ensures { Leads (IsWritten self.old it) self.new result }
    {
        self.assigned.truncate(it.known);
        Step::Done(Some(it.out))
    }

    fn enter(&mut self, body: Body<'a>, inner: Inner<'a>, outer: Partway<'a>) -> Next<'a>
        requires { GathersInVariable self.old.header.now self.old.walk.join }
        ensures { Leads (IsBefore self.old body inner outer) self.new result }
    {
        let level = match &inner {
            Inner::Block => Level::Block,
            Inner::Loop => Level::Loop,
            _ => return Step::Call((body, outer.depth), (inner, outer)),
        };
        let Some(deeper) = outer.depth.checked_add(1) else {
            return Step::Done(None);
        };
        self.walk.levels.push(level);
        Step::Call((body, deeper), (inner, outer))
    }

    /// Writes the statement whose body has ended, or enters its next arm.
    fn close(&mut self, mut written: BodyBuf, inner: Inner<'a>, mut outer: Partway<'a>) -> Next<'a>
        requires { GathersInVariable self.old.header.now self.old.walk.join }
        ensures {
            GoesOn turning (inner, outer) self.old (Some written) self.new result
        }
    {
        match inner {
            Inner::Block => {
                self.walk.levels.pop();
                outer.out.push_block(&mut written);
                self.after(outer)
            }
            Inner::Loop => {
                self.walk.levels.pop();
                outer.out.push_loop(&mut written);
                self.after(outer)
            }
            Inner::OnTrue(test, on_false) => {
                self.enter(on_false, Inner::OnFalse(test, written), outer)
            }
            Inner::OnFalse(test, mut on_true) => {
                outer.out.push_cond(test, &mut on_true, &mut written);
                self.after(outer)
            }
            Inner::Arm(mut switch, keys) => {
                switch.written.push_arm(keys, &mut written);
                let (body, next) = switch.next_arm();
                self.enter(body, next, outer)
            }
            Inner::Otherwise(test, mut arms) => {
                outer.out.push_switch(test, &mut arms, &mut written);
                self.after(outer)
            }
        }
    }

    /// Goes on after a statement whose bodies are all written.
    fn after(&mut self, outer: Partway<'a>) -> Next<'a>
        requires { GathersInVariable self.old.header.now self.old.walk.join }
        ensures { Leads (IsTurned self.old outer) self.new result }
    {
        self.walk.levels.pop();
        self.statements(outer)
    }

    fn keep(&mut self, statement: &Statement<'_>, out: &mut BodyBuf) -> bool
        ensures {
            IsTrue result
            → (depth : ℕ) (rest : Syntax.Body)
            → WroteFirst self.old self.new depth
                (statement_of statement.now)
                rest
                (body_of out.old)
                (body_of out.new)
        }
    {
        if !self.stays(statement) {
            return false;
        }
        out.push(statement);
        if let Some(local) = destination_of(statement) {
            self.assigned.push(local);
        }
        true
    }

    fn stays(&self, statement: &Statement<'_>) -> bool
        ensures {
            IsTrue result → Stays (maybe_join self.now.walk.join) (statement_of statement.now)
        }
    {
        match self.walk.join {
            Some(join) => may_stay(join, statement) && may_stay_inside(join, statement),
            None => true,
        }
    }

    /// Writes what replaces a return or a last call, and says whether it was one.
    fn ends_round(
        &mut self,
        statement: &Statement<'a>,
        rest: Body<'a>,
        depth: u32,
        out: &mut BodyBuf,
    ) -> bool
        requires { GathersInVariable self.old.header.now self.old.walk.join }
        ensures {
            Ended self.old self.new depth
              (statement_of statement.now)
              (body_of rest)
              (body_of out.old)
              (body_of out.new)
              result
        }
    {
        match statement {
            Statement::Return(source) => {
                self.returning(*source, out);
                true
            }
            Statement::Call(destination, callee, arguments) => {
                self.restart(*destination, callee, arguments.copy(), rest, depth, out)
            }
            _ => false,
        }
    }

    fn returning(&self, source: Operand, out: &mut BodyBuf)
        ensures {
            body_of out.new
            ≡ append
                (body_of out.old)
                (returning (maybe_join self.now.walk.join) (operand_of source))
        }
    {
        let Some(join) = self.walk.join else {
            out.push(&Statement::Return(source));
            return;
        };
        out.push(&gathering(join, source));
        out.push(&Statement::Return(Operand::Copy(join.gatherer)));
    }

    fn restart(
        &mut self,
        destination: Local,
        callee: &FunctionRef<'_>,
        arguments: List<'_, Operand>,
        rest: Body<'a>,
        depth: u32,
        out: &mut BodyBuf,
    ) -> bool
        requires { GathersInVariable self.old.header.now self.old.walk.join }
        ensures {
            Ended self.old self.new depth
              (Syntax.call destination
                (function_ref_of callee.now)
                (map operand_of arguments))
              (body_of rest)
              (body_of out.old)
              (body_of out.new)
              result
        }
    {
        if !self.header.is_itself(callee)
            || arguments.len() != self.header.parameter_count as usize
        {
            return false;
        }
        let Some(calls) = self.calls.checked_add(1) else {
            return false;
        };
        let Some(owed) = self.walk.after_call(destination, rest) else {
            return false;
        };

        let arguments = operands(arguments);
        let Some(moves) = moves::schedule(self.header, self.walk.join, arguments.as_slice()) else {
            return false;
        };
        if !self.pay(owed, out) {
            return false;
        }

        write_moves(moves.as_slice(), depth, out);
        self.calls = calls;
        true
    }

    /// Writes nothing if it fails.
    fn pay(&self, owed: Owed, out: &mut BodyBuf) -> bool
        requires { (other : Operand) → owed ≡ Owed.JoinedWith other → IsSome self.now.walk.join }
        ensures { Paid self.now owed (body_of out.old) (body_of out.new) result }
    {
        let Owed::JoinedWith(other) = owed else {
            return true;
        };
        let join = self.walk.join.unwrap();
        if !self.can_gather(join, other) {
            return false;
        }
        out.push(&gathering(join, other));
        true
    }

    /// It is joined before the call and not after, so reading it must not fault.
    fn can_gather(&self, join: Join, other: Operand) -> bool
        ensures {
            IsTrue result
            → OfFunction self.now λ f.
              can_gather
                (maybe_join self.now.walk.join)
                self.now.header.now.id f
                (reverse self.now.assigned)
                (join_of join)
                (operand_of other)
              ≡ true
        }
    {
        match other {
            Operand::Copy(local) => {
                self.has_value(local) && is_declared(self.header, local, join.word)
            }
            Operand::Constant(ty, bits) => {
                is_word(ty, join.word) && is_constant_of(join.word, bits as u128)
            }
            Operand::WideConstant(ty, bits) => {
                is_word(ty, join.word) && is_constant_of(join.word, bits)
            }
        }
    }

    fn has_value(&self, local: Local) -> bool
        ensures { IsTrue result → HasValue self.now local }
    {
        if local < self.header.parameter_count {
            return true;
        }
        self.assigned.contains(&local)
    }
}
