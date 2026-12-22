// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes terms back as MIR, numbered from zero.

ghost { from Rattle.mir.specs.Bodies use body_of };
ghost { from Rattle.mir.specs.Items use function_of };
ghost { from Rattle.mir.specs.Meaning use generic_arg_of, term_of, ty_of };
ghost { from Rattle.mir_library.specs.Ordered use AreBefore, TypeNamesBefore };
ghost { from Rattle.mir_optimizer.specs.Numbering use AreNumbered, Extends, number_of };
ghost {
  from Rattle.mir_optimizer.specs.Steps.Mentioning use HasMentioned, IsMentioning, mentioning
};
ghost {
  from Rattle.mir_optimizer.specs.Terms use
    AddsTerm, AddsTermOf, AreBelow, AreWritten, HasArguments, IsHead, Knows, StandsFor, count_of,
    first_value, made, value_of
};
ghost { from Rattle.rewrite.specs.Internal.Rewrite use Describes, only_call };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from Rattle.stack.specs.Pieces use Ends, in_pieces };
ghost { from RattleDenotation.Context use Context, concrete };
ghost { from RattleLanguage.Options use traverse };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Target use x86_64 };
ghost { from RattleLanguage.Types use Concrete, Environment, a_const, to_args, witness_of };
ghost { from RattleLanguage.Value use Callee };
ghost { from std.List use List as Items, map };
ghost { from std.Option use none, some };

use super::{Head, Instance, Node, TermId, Terms};
use crate::numbering::Numbering;
use crate::table::at;
use base::{ItemId, SmallVec};
use mir::{
    BodyBuf, Entry, Function, FunctionRef, GenericArg, Generics, List, PackedFunction, Statement,
    Term, TermBuf, TermIndex, Ty,
};
use stack::{Machine, Step, run};

/// Some of a table's terms, as those of a function with no generic parameters.
#[derive(Drop)]
pub struct Mentioned {
    numbering: Numbering,
    written: TermBuf,
}

impl Mentioned {
    pub fn new() -> Self
        ensures { (result.numbering.items ≡ []) × (result.written ≡ []) }
    {
        Mentioned {
            numbering: Numbering::new(),
            written: TermBuf::new(),
        }
    }

    pub fn clear(&mut self)
        ensures { (self.new.numbering.items ≡ []) × (self.new.written ≡ []) }
    {
        self.numbering.clear();
        self.written.clear();
    }

    pub fn written(&self) -> &TermBuf
        ensures { result.now ≡ self.now.written }
    {
        &self.written
    }

    #[inline(always)]
    fn mention_rest<'x, 'a>(&mut self, it: Mentioning<'x, 'a>) -> Next<'x, 'a>
        requires { IsMentioning self.old it }
        ensures { Ends mentioning (HasMentioned self.old it.whole) self.new result }
    {
        let (wanted, done) = (it.node.arguments.as_slice(), it.numbers.len());
        if done < wanted.len() {
            let term = wanted[done];
            return Step::Call(Mention { term, ..it.whole }, it);
        }
        write_head(it.node.head, it.numbers.as_slice(), &mut self.written);
        Step::Done(self.numbering.add(it.whole.term))
    }
}

#[derive(Clone, Copy)]
pub struct Mention<'x, 'a> {
    table: &'x Terms<'a>,
    term: TermId,
}

/// A term, and the numbers of its arguments so far.
#[derive(Drop)]
pub struct Mentioning<'x, 'a> {
    whole: Mention<'x, 'a>,
    node: &'x Node,
    numbers: SmallVec<TermIndex>,
}

type Next<'x, 'a> = Step<Mention<'x, 'a>, Mentioning<'x, 'a>, TermIndex>;

impl<'x, 'a> Machine<Mention<'x, 'a>> for Mentioned {
    type Frame = Mentioning<'x, 'a>;

    type Value = TermIndex;

    ghost contract = { lifted (in_pieces mentioning) };

    #[inline(always)]
    fn start(&mut self, whole: Mention<'x, 'a>) -> Next<'x, 'a> {
        if let Some(number) = self.numbering.find(whole.term) {
            return Step::Done(number);
        }
        self.mention_rest(Mentioning {
            whole,
            node: whole.table.node(whole.term),
            numbers: SmallVec::new(),
        })
    }

    #[inline(always)]
    fn resume(&mut self, mut it: Mentioning<'x, 'a>, number: TermIndex) -> Next<'x, 'a> {
        it.numbers.push(number);
        self.mention_rest(it)
    }
}

impl<'a> Terms<'a> {
    /// Numbers and writes a term, after those that it is made of.
    pub fn mention(&self, term: TermId, to: &mut Mentioned) -> TermIndex
        requires { term < count_of self.now }
        ensures number { number_of to.new.numbering term ≡ some result }
        ensures others { Extends to.old.numbering to.new.numbering }
        ensures grows { length to.old.numbering.items ≤ length to.new.numbering.items }
        ensures listed { result < length to.new.numbering.items }
        ensures later {
            (other : ℕ)
            → term < other
            → number_of to.old.numbering other ≡ none
            → number_of to.new.numbering other ≡ none
        }
        ensures written {
            AreWritten self.now to.old.numbering.items to.old.written
            → AreWritten self.now to.new.numbering.items to.new.written
        }
    {
        match to.numbering.find(term) {
            Some(number) => number,
            None => run(to, Mention { table: self, term }),
        }
    }

    fn mention_each(&self, terms: &[TermId], to: &mut Mentioned) -> SmallVec<TermIndex>
        requires { AreBelow (count_of self.now) terms.now }
        ensures numbers { AreNumbered to.new.numbering terms.now result }
        ensures others { Extends to.old.numbering to.new.numbering }
        ensures grows { length to.old.numbering.items ≤ length to.new.numbering.items }
        ensures later {
            (other : ℕ)
            → AreBelow other terms.now
            → number_of to.old.numbering other ≡ none
            → number_of to.new.numbering other ≡ none
        }
        ensures written {
            AreWritten self.now to.old.numbering.items to.old.written
            → AreWritten self.now to.new.numbering.items to.new.written
        }
    {
        let mut numbers = SmallVec::new();
        for term in terms {
            numbers.push(self.mention(*term, to));
        }
        numbers
    }
}

/// A function that only calls this instance, and so says which it is.
pub fn describe(table: &Terms<'_>, instance: Instance, mentioned: &mut Mentioned) -> PackedFunction
    requires { instance.term < count_of table.now }
    ensures {
        Knows table.now λ c. (callee : Callee)
          → StandsFor c instance callee
          → Describes c.declarations (function_of result) callee
    }
{
    let (_, arguments) = table.unpack(instance.term);
    mentioned.clear();
    let indices = table.mention_each(arguments.as_slice(), mentioned);
    with_body(
        mentioned.written(),
        &only_call(instance.function, indices.as_slice()),
    )
}

fn only_call(id: ItemId, indices: &[TermIndex]) -> BodyBuf
    ensures { body_of result ≡ only_call id indices.now }
{
    let (mut arguments, mut body) = (Vec::new(), BodyBuf::new());
    as_known(indices, &mut arguments);
    let callee = FunctionRef::Function(id, List::new(arguments.as_slice()));
    body.push(&Statement::Call(0, callee, List::empty()));
    body
}

pub fn as_known(terms: &[TermId], buffer: &mut Vec<GenericArg>)
    ensures { map generic_arg_of buffer.new ≡ map Syntax.known terms.now }
{
    buffer.clear();
    for term in terms {
        buffer.push(GenericArg::Known(*term));
    }
}

fn with_body(terms: &TermBuf, body: &BodyBuf) -> PackedFunction
    ensures generics {
        (function_of result).generics
        ≡ record { parameter_count = 0; terms = map term_of terms.now }
    }
    ensures body { (function_of result).body ≡ body_of body.now }
{
    PackedFunction::new(&Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::empty(),
        result: Ty::Unit,
        variables: List::empty(),
        entry: Entry::Start,
        body: body.as_body(),
    })
}

fn write_head(head: Head, arguments: &[TermIndex], out: &mut TermBuf)
    requires head { IsHead head }
    requires arguments { HasArguments head (length arguments.now) }
    ensures term {
        (c : Context) (values : Items Concrete)
        → c.declarations.target ≡ x86_64
        → traverse (value_of c) arguments.now ≡ some values
        → (terms : Environment)
        → AddsTerm c out.old out.new (made (record c { environment = terms }) head values)
    }
    ensures count { length out.new ≡ length out.old + 1 }
    ensures names { AddsTermOf arguments.now out.old out.new }
{
    match head {
        Head::Scalar(ty) => {
            out.push(&Term::Type(ty));
        }
        Head::Const(number) => write_constant(number, out),
        Head::MaybeUninit => {
            out.push(&Term::MaybeUninit(first_type(arguments)));
        }
        Head::Array(length) => {
            out.push(&Term::FixedArray(first_type(arguments), length));
        }
        Head::Simd(lanes) => {
            out.push(&Term::FixedSimd(first_type(arguments), lanes));
        }
        Head::Named(id) => {
            out.push(&Term::Named(id, List::new(arguments)));
        }
        Head::Applied(id) => write_witness(id, arguments, out),
    }
}

fn write_constant(number: u64, out: &mut TermBuf)
    ensures term {
        (c : Context)
        → c.declarations.target ≡ x86_64
        → AddsTerm c out.old out.new (some (a_const number))
    }
    ensures count { length out.new ≡ length out.old + 1 }
    ensures names { (arguments : Items ℕ) → AddsTermOf arguments out.old out.new }
{
    out.push(&Term::Const(number));
}

fn write_witness(id: ItemId, arguments: &[TermIndex], out: &mut TermBuf)
    ensures term {
        (c : Context) (values : Items Concrete)
        → traverse (value_of c) arguments.now ≡ some values
        → AddsTerm c out.old out.new (some (witness_of id (to_args values)))
    }
    ensures count { length out.new ≡ length out.old + 1 }
    ensures names { AddsTermOf arguments.now out.old out.new }
{
    out.push(&Term::Impl(id, List::new(arguments)));
}

fn first_type(arguments: &[TermIndex]) -> Ty
    requires { 0 < length arguments.now }
    ensures value {
        (c : Context) (values : Items Concrete)
        → traverse (value_of c) arguments.now ≡ some values
        → concrete c (ty_of result) ≡ some (first_value values)
    }
    ensures names { (count : ℕ) → AreBefore count arguments.now → TypeNamesBefore count result }
{
    Ty::Term(*at(arguments, 0))
}
