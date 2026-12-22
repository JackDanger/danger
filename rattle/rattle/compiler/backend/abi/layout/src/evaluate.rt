// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Evaluates terms, as `Types.antt` does.

ghost { from Rattle.layout.specs.Errors use Gives, Relates, to_maybe };
ghost { from Rattle.layout.specs.Handles use Agrees, Meaning, value_of };
ghost { from Rattle.layout.specs.Internal.Nodes use Grows };
ghost {
  from Rattle.layout.specs.Internal.Ranges use IsList, IsValue, Knows, KnowsAll, unknowns_in
};
ghost { from Rattle.layout.specs.Internal.Steps use Step, node_value, term_value };
ghost { from Rattle.layout.specs.Interpreting use IsMethod };
ghost { from Rattle.layout.types use concrete-Node as Node };
ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from RattleLanguage.Options use traverse };
ghost { from RattleLanguage.Target use x86_64 };
ghost { use RattleLanguage.Types };
ghost { from RattleLanguage.Types use environment_by, lookup, part_of };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleUsable.Conditions use Each };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::concrete::{Arguments, Concrete, NO_ARGUMENTS, Node};
use crate::environment::Environment;
use crate::error::Error;
use crate::interner::Interner;
use crate::lookup::{Lookup, max_type_depth};
use crate::parts::{self, KnownParts};
use base::ItemId;
use mir::{Element, Generics, List, Term, TermIndex};

/// Adds the values of an item's terms to those of its parameters.
#[partial]
pub(crate) fn instantiate<'a, S: Lookup<'a>>(
    items: &mut S,
    nodes: &mut Interner,
    generics: &Generics<'_>,
    arguments: Environment,
) -> Result<Environment, Error>
    requires { KnowsAll nodes.old arguments }
    ensures step {
        Step S-Lookup.source items.old items.new nodes.old nodes.new λ m. (values : List Types.Concrete)
          → Agrees m arguments (map some values)
          → Relates result (Agrees m) (
              environment_by x86_64
                (part_of m.program m.program.limits.max_type_depth)
                (generics_of generics.now)
                values)
    }
    ensures closed { unknowns_in nodes.new ≡ unknowns_in nodes.old }
    ensures known { IfOk result (KnowsAll nodes.new) }
{
    let depth = max_type_depth(items);
    let mut known = KnownParts::new();
    parts::instantiate(items, nodes, &mut known, generics, arguments, depth)
}

#[inline]
#[partial]
pub(crate) fn evaluate<'a, S: Lookup<'a>>(
    items: &mut S,
    nodes: &mut Interner,
    earlier: &Environment,
    term: &Term<'_>,
) -> Result<Concrete, Error>
    requires { KnowsAll nodes.old earlier.now }
    ensures step {
        Step S-Lookup.source items.old items.new nodes.old nodes.new λ m. (environment : Types.Environment)
          → Agrees m earlier.now environment
          → Gives result
              (value_of m)
              (term_value m m.program.limits.max_type_depth environment term.now)
    }
    ensures known { IfOk result (Knows nodes.new) }
    ensures closed { unknowns_in nodes.new ≡ unknowns_in nodes.old }
{
    let depth = max_type_depth(items);
    let mut known = KnownParts::new();
    parts::evaluate(items, nodes, &mut known, earlier, term, depth)
}

/// A witness's associated type, or the witness of one of its supertraits.
#[partial]
pub(crate) fn part<'a, S: Lookup<'a>>(
    items: &mut S,
    nodes: &mut Interner,
    witness: Concrete,
    index: u32,
) -> Result<Concrete, Error>
    requires { Knows nodes.old witness }
    ensures step {
        Step S-Lookup.source items.old items.new nodes.old nodes.new λ m.
          Gives result
            (value_of m)
            (part_of m.program m.program.limits.max_type_depth (value_of m witness) index)
    }
    ensures known { IfOk result (Knows nodes.new) }
    ensures closed { unknowns_in nodes.new ≡ unknowns_in nodes.old }
{
    let depth = max_type_depth(items);
    let mut known = KnownParts::new();
    parts::part(items, nodes, &mut known, witness, index, depth)
}

#[inline]
pub(crate) fn is_marked(marks: &[bool], index: TermIndex) -> bool {
    (index as usize) < marks.len() && marks[index as usize]
}

/// A witness's method, as a function and its first generic arguments.
#[partial]
pub(crate) fn method<'a, S: Lookup<'a>>(
    items: &mut S,
    nodes: &mut Interner,
    witness: Concrete,
    trait_id: ItemId,
    index: u32,
) -> Result<(ItemId, Vec<Concrete>), Error>
    requires { Knows nodes.old witness }
    ensures step {
        Step S-Lookup.source items.old items.new nodes.old nodes.new
          λ m. IsMethod m (value_of m witness) trait_id index result
    }
    ensures known { IfOk result λ found. Each (Knows nodes.new) found.1 }
    ensures closed { unknowns_in nodes.new ≡ unknowns_in nodes.old }
{
    let (id, arguments) = nodes.as_witness(witness)?;
    let Some(found) = items.get(id) else {
        return Err(Error::Missing(id));
    };
    let declaration = found.as_impl()?;
    let Some(method) = nth(&declaration.methods, index) else {
        return Err(Error::Malformed);
    };
    if declaration.trait_id != trait_id {
        return Err(Error::Malformed);
    }

    let arguments = nodes.unpack(arguments, Environment::new());
    let environment = instantiate(items, nodes, &declaration.generics, arguments)?;
    Ok((
        method.function,
        lookup_all(&environment, &method.arguments)?,
    ))
}

fn lookup_all(
    environment: &Environment,
    indices: &List<'_, TermIndex>,
) -> Result<Vec<Concrete>, Error>
    ensures values {
        (m : Meaning) (values : Types.Environment)
        → Agrees m environment.now values
        → Gives result
            (λ found. map (value_of m) found)
            (traverse (lookup values) indices.now)
    }
    ensures known {
        (nodes : List Node)
        → KnowsAll nodes environment.now
        → IfOk result λ found. Each (Knows nodes) found
    }
{
    let mut values = Vec::with_capacity(indices.len());
    for index in indices.copy() {
        values.push(environment.lookup(index)?);
    }
    Ok(values)
}

/// Evaluates a term that needs no declarations.
pub(crate) fn build(
    nodes: &mut Interner,
    earlier: &Environment,
    term: &Term<'_>,
) -> Result<Concrete, Error>
    requires { KnowsAll nodes.old earlier.now }
    ensures step {
        Grows nodes.old nodes.new λ m. (depth : ℕ) (environment : Types.Environment)
          → Agrees m earlier.now environment
          → Gives result (value_of m) (term_value m depth environment term.now)
    }
    ensures known { IfOk result (Knows nodes.new) }
    ensures closed { unknowns_in nodes.new ≡ unknowns_in nodes.old }
{
    match term {
        Term::Type(ty) => earlier.resolve(*ty),
        _ => {
            let node = node_for(nodes, earlier, term)?;
            Ok(nodes.handle(node))
        }
    }
}

#[inline]
fn node_for(nodes: &mut Interner, earlier: &Environment, term: &Term<'_>) -> Result<Node, Error>
    requires { KnowsAll nodes.old earlier.now }
    ensures step {
        Grows nodes.old nodes.new λ m. (depth : ℕ) (environment : Types.Environment)
          → Agrees m earlier.now environment
          → Relates result
              (λ node value. node_value m node ≡ some value)
              (term_value m depth environment term.now)
    }
    ensures closed { unknowns_in nodes.new ≡ unknowns_in nodes.old }
    ensures parts { IfOk result (IsValue nodes.new) }
{
    match term {
        Term::FixedArray(element, length) => Ok(Node::Array(earlier.resolve(*element)?, *length)),
        Term::FixedSimd(lane, count) => Ok(Node::Simd(earlier.resolve(*lane)?, *count as u64)),
        Term::MaybeUninit(inner) => Ok(Node::MaybeUninit(earlier.resolve(*inner)?)),
        Term::Const(number) => Ok(Node::Const(*number)),
        Term::Array(element, length) => Ok(Node::Array(
            earlier.lookup(*element)?,
            nodes.as_const(earlier.lookup(*length)?)?,
        )),
        Term::Simd(lane, count) => Ok(Node::Simd(
            earlier.lookup(*lane)?,
            nodes.as_const(earlier.lookup(*count)?)?,
        )),
        Term::Named(id, indices) => Ok(Node::Instance(
            append(nodes, NO_ARGUMENTS, earlier, indices)?,
            *id,
        )),
        Term::Impl(id, indices) => Ok(Node::Witness(
            append(nodes, NO_ARGUMENTS, earlier, indices)?,
            *id,
        )),
        Term::Apply(witness, indices) => {
            let (id, arguments) = nodes.as_witness(earlier.lookup(*witness)?)?;
            Ok(Node::Witness(append(nodes, arguments, earlier, indices)?, id))
        }
        Term::Type(_) | Term::Part(..) => Err(Error::Open),
    }
}

/// A list of arguments, followed by the values of these terms.
#[inline]
fn append(
    nodes: &mut Interner,
    first: Arguments,
    earlier: &Environment,
    indices: &List<'_, TermIndex>,
) -> Result<Arguments, Error>
    requires known { KnowsAll nodes.old earlier.now }
    requires list { IsList nodes.old first }
    ensures step {
        Grows nodes.old nodes.new λ m. (environment : Types.Environment)
          → Agrees m earlier.now environment
          → Relates result
              (λ list more. m.lists list ≡ m.lists first ++ more)
              (traverse (lookup environment) indices.now)
    }
    ensures closed { unknowns_in nodes.new ≡ unknowns_in nodes.old }
    ensures list { IfOk result (IsList nodes.new) }
{
    let mut list = first;
    for index in indices.copy() {
        let argument = earlier.lookup(index)?;
        list = nodes.intern(Node::Argument(list, argument));
    }
    Ok(list)
}

pub(crate) fn nth<'a, T: Element<'a>>(list: &List<'a, T>, index: u32) -> Option<T>
    ensures { to_maybe result ≡ get_elem__ list.now index }
{
    let mut rest = list.copy();
    for _skipped in 0..index {
        rest.next();
    }
    rest.next()
}
