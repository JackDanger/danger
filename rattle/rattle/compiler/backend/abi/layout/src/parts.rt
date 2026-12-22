// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Looks up a witness's parts, which may be defined by other witnesses' parts.
//!
//! Each is remembered until the outermost lookup ends. Otherwise two parts that each use both of an
//! inner witness's would take exponential time. `depth` is how many impls deep a part may be looked
//! up.

ghost { from Rattle.layout.specs.Errors use Gives, Relates };
ghost { from Rattle.layout.specs.Handles use Agrees, Meaning, value_of };
ghost { from Rattle.layout.specs.Internal.Nodes use Grows };
ghost { from Rattle.layout.specs.Internal.Parts use IsPart, PartsStep, part_for };
ghost { from Rattle.layout.specs.Internal.Ranges use Knows, KnowsAll, KnowsParts, unknowns_in };
ghost { use Rattle.layout.specs.Internal.Steps as steps };
ghost { from Rattle.layout.specs.Internal.Steps use term_value };
ghost { from Rattle.layout.types use concrete-Node as Node };
ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from RattleLanguage.Target use x86_64 };
ghost { use RattleLanguage.Types };
ghost { from RattleLanguage.Types use environment_by, part_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleUsable.Conditions use Each };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::concrete::Concrete;
use crate::environment::Environment;
use crate::error::Error;
use crate::evaluate::{build, is_marked, nth};
use crate::interner::Interner;
use crate::item::Item;
use crate::lookup::Lookup;
use crate::unused::unused_terms;
use base::{Id, IdVec};
use mir::{Element, Generics, Term, TermIndex};
use stack::{Machine, Step, run};
use std::marker::PhantomData;

#[derive(Drop)]
pub(crate) struct KnownPart {
    wanted: Wanted,
    value: Result<Concrete, Error>,
}

pub(crate) type KnownParts = IdVec<KnownPart, KnownPart>;

#[derive(Clone, Copy)]
pub(crate) struct Wanted {
    witness: Concrete,
    index: u32,
    depth: u32,
}

/// Adds the values of an item's terms to those of its parameters.
#[partial]
pub(crate) fn instantiate<'a, S: Lookup<'a>>(
    items: &mut S,
    nodes: &mut Interner,
    known: &mut KnownParts,
    generics: &Generics<'_>,
    arguments: Environment,
    depth: u32,
) -> Result<Environment, Error>
    requires known { KnowsAll nodes.old arguments }
    requires parts { KnowsParts nodes.old known.old }
    ensures step {
        PartsStep S-Lookup.source items.old items.new nodes.old nodes.new known.old known.new λ m.
          (values : List Types.Concrete)
          → Agrees m arguments (map some values)
          → Relates result
              (Agrees m)
              (environment_by x86_64 (part_of m.program depth) (generics_of generics.now) values)
    }
    ensures parts { KnowsParts nodes.new known.new }
    ensures known { IfOk result (KnowsAll nodes.new) }
    ensures closed { unknowns_in nodes.new ≡ unknowns_in nodes.old }
{
    let mut terms = Terms::new(generics, arguments, depth)?;
    while let Some((witness, index)) = terms.advance(nodes, &[]) {
        let value = part(items, nodes, known, witness, index, depth);
        terms.environment.push(value);
    }
    Ok(terms.environment)
}

#[inline]
#[partial]
pub(crate) fn evaluate<'a, S: Lookup<'a>>(
    items: &mut S,
    nodes: &mut Interner,
    known: &mut KnownParts,
    earlier: &Environment,
    term: &Term<'_>,
    depth: u32,
) -> Result<Concrete, Error>
    requires known { KnowsAll nodes.old earlier.now }
    requires parts { KnowsParts nodes.old known.old }
    ensures step {
        PartsStep S-Lookup.source items.old items.new nodes.old nodes.new known.old known.new λ m.
          (environment : Types.Environment)
          → Agrees m earlier.now environment
          → Gives result (value_of m) (term_value m depth environment term.now)
    }
    ensures parts { KnowsParts nodes.new known.new }
    ensures known { IfOk result (Knows nodes.new) }
    ensures closed { unknowns_in nodes.new ≡ unknowns_in nodes.old }
{
    match term {
        Term::Part(witness, index) => part(
            items,
            nodes,
            known,
            earlier.lookup(*witness)?,
            *index,
            depth,
        ),
        _ => build(nodes, earlier, term),
    }
}

#[partial]
pub(crate) fn part<'a, S: Lookup<'a>>(
    items: &mut S,
    nodes: &mut Interner,
    known: &mut KnownParts,
    witness: Concrete,
    index: u32,
    depth: u32,
) -> Result<Concrete, Error>
    requires known { Knows nodes.old witness }
    requires parts { KnowsParts nodes.old known.old }
    ensures step {
        PartsStep S-Lookup.source items.old items.new nodes.old nodes.new known.old known.new
          λ m. Gives result (value_of m) (part_of m.program depth (value_of m witness) index)
    }
    ensures parts { KnowsParts nodes.new known.new }
    ensures known { IfOk result (Knows nodes.new) }
    ensures closed { unknowns_in nodes.new ≡ unknowns_in nodes.old }
{
    let mut search = Search {
        items,
        nodes,
        known,
        found: PhantomData,
    };
    let wanted = Wanted {
        witness,
        index,
        depth,
    };
    run(&mut search, wanted)
}

/// Looks up a part, and first the parts that its value needs.
struct Search<'s, 'a, S> {
    items: &'s mut S,
    nodes: &'s mut Interner,
    known: &'s mut KnownParts,
    found: PhantomData<&'a Item>,
}

/// A derive would bound every parameter.
impl<'s, 'a, level m, S> Drop<m> for Search<'s, 'a, S> {
    ghost dropped = { λ it. Lift {0, m} ((it.items.new ≡ it.items.old) × (it.nodes.new ≡ it.nodes.old) × (it.known.new ≡ it.known.old)) };

    fn drop(&mut self);
}

impl<'s, 'a, S: Lookup<'a>> Machine<Wanted> for Search<'s, 'a, S> {
    ghost { from Rattle.layout.specs.Internal.Searching use searching };
    ghost { from Rattle.stack.specs.Machine use borrowed, lifted };

    type Frame = Open<'a>;

    type Value = Result<Concrete, Error>;

    ghost contract = {
        borrowed {Names = _ × _ × _}
          (λ it. record { items = it.items.old; nodes = it.nodes.old; known = it.known.old })
          (λ it. (it.items.new, it.nodes.new, it.known.new))
          (lifted (searching S-Lookup.source))
    };

    #[partial]
    fn start(&mut self, task: Wanted) -> Step<Wanted, Open<'a>, Result<Concrete, Error>> {
        if self.known.len() >= self.items.max_parts() {
            return Step::Done(Err(Error::TooComplex));
        }
        if let Some(value) = recall(self.known, task) {
            return Step::Done(value);
        }
        match Open::new(self.items, self.nodes, task) {
            Ok(waiting) => waiting.go_on(self.nodes, self.known),
            Err(error) => Step::Done(remember(self.known, task, Err(error))),
        }
    }

    #[partial]
    fn resume(
        &mut self,
        mut frame: Open<'a>,
        value: Result<Concrete, Error>,
    ) -> Step<Wanted, Open<'a>, Result<Concrete, Error>> {
        frame.terms.environment.push(value);
        frame.go_on(self.nodes, self.known)
    }
}

/// A part whose impl's terms are being evaluated.
#[derive(Drop)]
struct Open<'a> {
    wanted: Wanted,
    /// The one that defines the part.
    term: TermIndex,
    terms: Terms<'a>,
    /// The impl's other terms, which may lead to endlessly many impls.
    skipped: Vec<bool>,
}

impl<'a> Open<'a> {
    ghost { from Rattle.layout.specs.Internal.Searching use GoesOn, Opens };

    #[partial]
    fn new<S: Lookup<'a>>(items: &mut S, nodes: &Interner, wanted: Wanted) -> Result<Self, Error>
        requires { Knows nodes.now wanted.witness }
        ensures step {
            steps.Step S-Lookup.source items.old items.new nodes.now nodes.now λ m. Opens m wanted result
        }
        ensures wanted { IfOk result λ it. it.wanted ≡ wanted }
        ensures known { IfOk result λ it. KnowsAll nodes.now it.terms.environment }
    {
        if wanted.depth == 0 {
            return Err(Error::TooDeep);
        }

        let (id, arguments) = nodes.as_witness(wanted.witness)?;
        let Some(found) = items.get(id) else {
            return Err(Error::Missing(id));
        };
        let declaration = found.as_impl()?;
        let Some(term) = nth(&declaration.parts, wanted.index) else {
            return Err(Error::Malformed);
        };

        let skipped = unused_terms(&declaration.generics, term);
        let arguments = nodes.unpack(arguments, Environment::new());
        let terms = Terms::new(&declaration.generics, arguments, wanted.depth - 1)?;
        Ok(Open {
            wanted,
            term,
            terms,
            skipped,
        })
    }

    #[partial]
    fn go_on(
        mut self,
        nodes: &mut Interner,
        known: &mut KnownParts,
    ) -> Step<Wanted, Self, Result<Concrete, Error>>
        requires known { KnowsAll nodes.old self.terms.environment }
        requires parts { KnowsParts nodes.old known.old }
        ensures { GoesOn nodes.old nodes.new known.old known.new self result }
    {
        let Some((witness, index)) = self.terms.advance(nodes, &self.skipped) else {
            let value = self.terms.environment.lookup(self.term);
            return Step::Done(remember(known, self.wanted, value));
        };
        let inner = Wanted {
            witness,
            index,
            depth: self.terms.depth,
        };
        Step::Call(inner, self)
    }
}

/// The values of an item's parameters and of the terms done so far, and the terms that are left.
#[derive(Drop)]
struct Terms<'b> {
    environment: Environment,
    left: mir::List<'b, Term<'b>>,
    depth: u32,
}

impl<'b> Terms<'b> {
    ghost { from Rattle.layout.specs.Internal.Searching use LeadTo, StopAt };

    #[inline]
    fn new(generics: &Generics<'b>, arguments: Environment, depth: u32) -> Result<Self, Error>
        ensures values {
            (m : Meaning) (values : List Types.Concrete)
            → Agrees m arguments (map some values)
            → Relates result
                (LeadTo m)
                (environment_by x86_64 (part_of m.program depth) (generics_of generics.now) values)
        }
        ensures fields { IfOk result λ it. (it.environment ≡ arguments) × (it.depth ≡ depth) }
    {
        if arguments.len() != generics.parameter_count {
            return Err(Error::Malformed);
        }
        Ok(Terms {
            environment: arguments,
            left: generics.terms.copy(),
            depth,
        })
    }

    /// Evaluates terms up to the next part, whose value the caller adds. Gives its witness and index.
    #[inline(always)]
    #[partial]
    fn advance(&mut self, nodes: &mut Interner, skipped: &[bool]) -> Option<(Concrete, u32)>
        requires { KnowsAll nodes.old self.old.environment }
        ensures step {
            Grows nodes.old nodes.new λ m. (values : Types.Environment)
              → LeadTo m self.old values
              → StopAt m self.new result values
        }
        ensures depth { self.new.depth ≡ self.old.depth }
        ensures known { KnowsAll nodes.new self.new.environment }
        ensures witness { IfSome result λ it. Knows nodes.new it.0 }
        ensures closed { unknowns_in nodes.new ≡ unknowns_in nodes.old }
    {
        while let Some(term) = self.left.next() {
            if is_marked(skipped, self.environment.len()) {
                self.environment.push(Err(Error::Open));
                continue;
            }
            let Term::Part(witness, index) = term else {
                let value = build(nodes, &self.environment, &term);
                self.environment.push(value);
                continue;
            };
            match self.environment.lookup(witness) {
                Ok(found) => return Some((found, index)),
                Err(error) => self.environment.push(Err(error)),
            }
        }
        None
    }
}

fn recall(known: &KnownParts, wanted: Wanted) -> Option<Result<Concrete, Error>>
    ensures value {
        IfSome result λ value.
          (m : Meaning) → Each (IsPart m) known.now → Gives value (value_of m) (part_for m wanted)
    }
    ensures known {
        (nodes : List Node)
        → KnowsParts nodes known.now
        → IfSome result λ value. IfOk value (Knows nodes)
    }
{
    for position in 0..known.len() {
        let it = known.at(Id::new(position));
        if is_same(it.wanted, wanted) {
            return Some(it.value);
        }
    }
    None
}

#[inline]
fn is_same(one: Wanted, other: Wanted) -> bool
    ensures {
        IsTrue result
        → (one.witness.index ≡ other.witness.index)
          × (one.index ≡ other.index)
          × (one.depth ≡ other.depth)
    }
{
    one.witness.index == other.witness.index && one.index == other.index && one.depth == other.depth
}

fn remember(
    known: &mut KnownParts,
    wanted: Wanted,
    value: Result<Concrete, Error>,
) -> Result<Concrete, Error>
    ensures value { result ≡ value }
    ensures known { known.new ≡ known.old ++ [ record { wanted = wanted; value = value } ] }
{
    known.push(KnownPart { wanted, value });
    value
}
