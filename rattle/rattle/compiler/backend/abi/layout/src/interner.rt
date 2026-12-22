// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives equal types the same handle.

ghost { from Rattle.layout.specs.Errors use Gives, IsDefinite };
ghost { from Rattle.layout.specs.Handles use Agrees, Meaning, value_of };
ghost { from Rattle.layout.specs.Internal.Forming use CanForm, formed };
ghost { from Rattle.layout.specs.Internal.Lookups use scalar_at };
ghost { from Rattle.layout.specs.Internal.Nodes use Explains, Grows, Means, first_node };
ghost {
  from Rattle.layout.specs.Internal.Ranges use
    HasParts, HaveParts, IsAt, IsList, Knows, KnowsAll, elements_of, is_list, is_unknown,
    unknowns_in
};
ghost { from Rattle.layout.specs.Internal.Slots use HasRoom, taken };
ghost {
  from Rattle.layout.specs.Internal.Steps use IsAcyclic, IsWitness, first_unknowns, last_part_of
};
ghost { from Rattle.layout.specs.TheConstants use concrete-FIRST_NODE as FIRST_NODE };
ghost { from Rattle.layout.types use concrete-Node as Node };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.mir.types use ty-Ty as Ty };
ghost { from RattleLanguage.Layout use is_vector };
ghost { from RattleLanguage.Options use all as list_all };
ghost { from RattleLanguage.Proofs.Usable.Conditions use IsPowerOfTwo };
ghost { from RattleLanguage.Types use as_const, scalar };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Results use IfErr, IfOk, MatchResult, OnOk, is_ok };
ghost { from RattleUsable.Conditions use Each };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.List use map };
ghost { from std.Option use some };

use crate::concrete::{Arguments, Concrete, FIRST_NODE, Former, NO_ARGUMENTS, Node};
use crate::environment::Environment;
use crate::error::Error;
use crate::item::Stop;
use base::{Id, IdVec, ItemId};
use mir::{TermIndex, Ty};
use stack::Stack;
use std::marker::Model;

#[derive(Drop)]
pub(crate) struct Interner {
    nodes: IdVec<Node, Node>,
    /// An open hash table of positions in `nodes`, which is at most half full.
    slots: Vec<u32>,
    ghost invariant: {
        IsAcyclic nodes
          × HaveParts nodes
          × HasRoom slots (length nodes)
    },
}

impl Model for Interner {
    ghost Value = { List Node };

    ghost Interner = {
        λ nodes slots. nodes
    };

    ghost facts = { IsAcyclic };
}

impl Interner {
    pub(crate) fn with_capacity(capacity: usize) -> Self
        ensures { result ≡ [] }
    {
        Interner {
            nodes: IdVec::with_capacity(capacity),
            slots: Vec::new(),
        }
    }

    pub(crate) fn clear(&mut self)
        ensures { self.new ≡ [] }
    {
        self.nodes.clear();
        self.slots.clear();
    }

    /// Does nothing, but tells the caller's proof the invariant.
    #[inline]
    pub(crate) fn note_acyclic(&self)
        ensures { IsAcyclic self.now }
    {}

    /// Whether the handle names a scalar, or a node that is no list.
    #[inline]
    pub(crate) fn knows(&self, handle: Concrete) -> bool
        ensures known { result ≡ true → Knows self.now handle }
        ensures unknown { Knows self.now handle → result ≡ true }
    {
        if handle.is_scalar() {
            return true;
        }
        let Some(node) = self.nodes.get(Id::new(handle.index - FIRST_NODE)) else {
            return false;
        };
        !node.is_list()
    }

    #[inline]
    pub(crate) fn get(&self, index: u32) -> Node
        requires high { FIRST_NODE ≤ index }
        requires inside { index < length self.now + FIRST_NODE }
        ensures means { (m : Meaning) → Explains m self.now → Means m index result }
        ensures at { IsAt self.now index result }
        ensures parts { HasParts self.now result }
        ensures earlier { last_part_of result < index }
    {
        *self.nodes.at(Id::new(index - FIRST_NODE))
    }

    /// Gives `None` for a scalar, and for an index that is out of range.
    #[inline]
    pub(crate) fn try_get(&self, index: u32) -> Option<Node>
        ensures { (m : Meaning) → Explains m self.now → IfSome result (Means m index) }
    {
        if index < FIRST_NODE {
            return None;
        }

        let Some(node) = self.nodes.get(Id::new(index - FIRST_NODE)) else {
            return None;
        };
        Some(*node)
    }

    #[inline(always)]
    pub(crate) fn intern(&mut self, node: Node) -> u32
        requires { HasParts self.old node }
        ensures step { Grows self.old self.new (λ m. Means m result node) }
        ensures at { IsAt self.new result node }
        ensures closed { is_unknown node ≡ false → unknowns_in self.new ≡ unknowns_in self.old }
    {
        if let Some(position) = self.find(&node) {
            return index_of(position);
        }

        let index = index_of(self.nodes.len());
        self.nodes.push(node);
        add_slot(&mut self.slots, self.nodes.as_slice());
        index
    }

    #[inline(always)]
    fn find(&self, node: &Node) -> Option<u32>
        ensures { IfSome result (λ position. slice_get self.now position ≡ Some node.now) }
    {
        let mut probe = node.hash();
        for _step in 0..self.slots.len() {
            let position = slot_at(&self.slots, probe);
            if *self.nodes.get(Id::new(position))? == *node {
                return Some(position);
            }
            probe = probe.wrapping_add(1);
        }
        None
    }

    #[inline]
    pub(crate) fn handle(&mut self, node: Node) -> Concrete
        requires parts { HasParts self.old node }
        requires value { is_list node ≡ false }
        ensures step { Grows self.old self.new (λ m. Means m result.index node) }
        ensures known { Knows self.new result }
        ensures node { first_node ≤ result.index }
        ensures at { IsAt self.new result.index node }
        ensures closed { is_unknown node ≡ false → unknowns_in self.new ≡ unknowns_in self.old }
    {
        Concrete {
            index: self.intern(node),
        }
    }

    /// An item's own parameters, as a list of arguments.
    pub(crate) fn unknowns(&mut self, count: u32) -> Arguments
        ensures step { Grows self.old self.new (λ m. m.lists result ≡ first_unknowns m count) }
        ensures list { IsList self.new result }
    {
        let mut list = NO_ARGUMENTS;
        for index in 0..count {
            let parameter = self.handle(Node::Unknown(index));
            list = self.intern(Node::Argument(list, parameter));
        }
        list
    }

    #[inline]
    pub(crate) fn form(&mut self, former: Former, arguments: &[Concrete]) -> Concrete
        requires { CanForm self.old former arguments.now }
        ensures step {
            Grows self.old self.new λ m. value_of m result ≡ formed m former arguments.now
        }
        ensures known { Knows self.new result }
    {
        match former {
            Former::Array(element, count) => self.handle(Node::Array(element, count)),
            Former::Simd(lane, count) => self.handle(Node::Simd(lane, count)),
            Former::MaybeUninit(inner) => self.handle(Node::MaybeUninit(inner)),
            Former::Const(number) => self.handle(Node::Const(number)),
            Former::Instance(id) => {
                let list = self.list(arguments);
                self.handle(Node::Instance(list, id))
            }
            Former::Witness(id) => {
                let list = self.list(arguments);
                self.handle(Node::Witness(list, id))
            }
        }
    }

    fn list(&mut self, arguments: &[Concrete]) -> Arguments
        requires { Each (Knows self.old) arguments.now }
        ensures step {
            Grows self.old self.new λ m. m.lists result ≡ map (value_of m) arguments.now
        }
        ensures list { IsList self.new result }
    {
        let mut list = NO_ARGUMENTS;
        for argument in arguments {
            list = self.intern(Node::Argument(list, *argument));
        }
        list
    }

    pub(crate) fn as_const(&self, handle: Concrete) -> Result<u64, Error>
        requires { Knows self.now handle }
        ensures {
            (m : Meaning)
            → Explains m self.now
            → Gives result (λ number. number) (as_const (value_of m handle))
        }
    {
        if handle.is_scalar() {
            return Err(Error::Malformed);
        }
        match self.get(handle.index) {
            Node::Const(number) => Ok(number),
            Node::Unknown(_) | Node::Argument(..) => Err(Error::Open),
            _ => Err(Error::Malformed),
        }
    }

    pub(crate) fn as_witness(&self, handle: Concrete) -> Result<(ItemId, Arguments), Error>
        requires { Knows self.now handle }
        ensures witness {
            (m : Meaning) → Explains m self.now → IsWitness m (value_of m handle) result
        }
        ensures list { IfOk result λ it. IsList self.now it.1 }
        ensures definite { unknowns_in self.now ≡ 0 → IfErr result IsDefinite }
    {
        if handle.is_scalar() {
            return Err(Error::Malformed);
        }
        match self.get(handle.index) {
            Node::Witness(arguments, id) => Ok((id, arguments)),
            Node::Unknown(_) | Node::Argument(..) => Err(Error::Open),
            _ => Err(Error::Malformed),
        }
    }

    pub(crate) fn check_vector(&self, lane: Concrete, count: u64) -> Result<(), Error>
        requires { Knows self.now lane }
        ensures lane {
            OnOk result (
              (ty : Ty) × (scalar_at lane ≡ Some ty) × (is_vector (scalar (ty_of ty)) count ≡ true))
        }
        ensures vector {
            (m : Meaning)
            → Explains m self.now
            → MatchResult result
                (λ _. is_vector (value_of m lane) count ≡ true)
                (λ error. IsDefinite error → is_vector (value_of m lane) count ≡ false)
        }
    {
        if let Some(ty) = lane.as_scalar() {
            return if makes_vector(ty, count) {
                Ok(())
            } else {
                Err(Error::Malformed)
            };
        }
        match self.get(lane.index) {
            Node::Unknown(_) | Node::Argument(..) => Err(Error::Open),
            _ => Err(Error::Malformed),
        }
    }

    #[partial]
    pub(crate) fn count(&self, arguments: Arguments) -> u32
        requires { IsList self.now arguments }
        ensures count { (m : Meaning) → Explains m self.now → length (m.lists arguments) ≡ result }
        ensures small { result ≤ arguments }
    {
        let (mut left, mut count) = (arguments, 0);
        while let Some((earlier, _)) = self.split_last(left) {
            left = earlier;
            count += 1;
        }
        count
    }

    /// The argument for `stop`'s parameter, if it is an unknown. `count` is the list's length.
    pub(crate) fn unknown_at(
        &self,
        arguments: Arguments,
        count: u32,
        stop: Stop,
    ) -> Option<TermIndex> {
        if count != stop.parameter_count {
            return None;
        }
        let (mut left, mut last) = (arguments, 0);
        for _position in stop.parameter..count {
            let Node::Argument(earlier, argument) = self.try_get(left)? else {
                return None;
            };
            left = earlier;
            last = argument.index;
        }
        match self.try_get(last)? {
            Node::Unknown(index) => Some(index),
            _ => None,
        }
    }

    #[inline]
    fn split_last(&self, arguments: Arguments) -> Option<(Arguments, Concrete)>
        requires { IsList self.now arguments }
        ensures parts {
            IfSome result λ it. IsList self.now it.0 × Knows self.now it.1 × (it.0 < arguments)
        }
        ensures values {
            (m : Meaning)
            → Explains m self.now
            → MatchOption result
                (m.lists arguments ≡ [])
                λ it. m.lists arguments ≡ m.lists it.0 ++ [ value_of m it.1 ]
        }
    {
        if arguments == NO_ARGUMENTS {
            return None;
        }
        let Node::Argument(earlier, last) = self.get(arguments) else {
            unreachable!()
        };
        Some((earlier, last))
    }

    /// The first argument is on top.
    #[inline]
    #[partial]
    fn stacked(&self, arguments: Arguments) -> Stack<Concrete>
        requires { IsList self.now arguments }
        ensures known { Each (Knows self.now) result }
        ensures values {
            (m : Meaning) → Explains m self.now → m.lists arguments ≡ map (value_of m) result
        }
    {
        let (mut left, mut stack) = (arguments, Stack::new());
        while let Some((earlier, last)) = self.split_last(left) {
            left = earlier;
            stack.push(last);
        }
        stack
    }

    /// An environment with these arguments, and no terms yet.
    #[partial]
    pub(crate) fn unpack(&self, arguments: Arguments, spare: Environment) -> Environment
        requires { IsList self.now arguments }
        ensures agrees {
            (m : Meaning) → Explains m self.now → Agrees m result (map some (m.lists arguments))
        }
        ensures known { KnowsAll self.now result }
        ensures values { list_all is_ok result ≡ true }
    {
        let (mut left, mut environment) = (self.stacked(arguments), spare);
        environment.clear();
        while let Some(argument) = left.pop() {
            environment.push(Ok(argument));
        }
        environment
    }

    /// The generic arguments of a type or a witness, or the element of an array.
    #[partial]
    pub(crate) fn arguments_of(&self, handle: Concrete) -> Vec<Concrete>
        requires { Knows self.now handle }
        ensures known { Each (Knows self.now) result }
        ensures element {
            (node : Node) → IsAt self.now handle.index node → elements_of node ≤ length result
        }
    {
        if handle.is_scalar() {
            return Vec::new();
        }
        match self.get(handle.index) {
            Node::Instance(list, _) | Node::Witness(list, _) => self.listed(list),
            Node::Array(inner, _) | Node::Simd(inner, _) | Node::MaybeUninit(inner) => vec![inner],
            Node::Const(_) | Node::Unknown(_) | Node::Argument(..) => Vec::new(),
        }
    }

    #[partial]
    fn listed(&self, arguments: Arguments) -> Vec<Concrete>
        requires { IsList self.now arguments }
        ensures { Each (Knows self.now) result }
    {
        let (mut left, mut found) = (self.stacked(arguments), Vec::new());
        while let Some(argument) = left.pop() {
            found.push(argument);
        }
        found
    }
}

/// Aborts if the table is full.
#[inline]
fn index_of(position: u32) -> u32
    ensures { result ≡ position + FIRST_NODE }
{
    if position > u32::MAX - FIRST_NODE {
        base::table_is_full();
    }
    position + FIRST_NODE
}

/// No node has this position.
const VACANT: u32 = u32::MAX;

/// The number of slots is a power of two.
#[inline]
fn slot_at(slots: &[u32], probe: usize) -> u32
    requires { 0 < length slots.now }
{
    slots[probe & (slots.len() - 1)]
}

/// Gives the last node a slot.
fn add_slot(slots: &mut Vec<u32>, nodes: &[Node])
    requires count { (0 < length nodes.now) × (length nodes.now ≤ 2 ^ 32) }
    requires room { HasRoom slots.old (length nodes.now - 1) }
    ensures { HasRoom slots.new (length nodes.now) }
{
    for position in make_room(slots, nodes.len())..nodes.len() {
        occupy(slots, nodes[position].hash(), position as u32);
    }
}

/// Gives the position of the first node that has no slot.
#[inline]
fn make_room(slots: &mut Vec<u32>, nodes: usize) -> usize
    requires count { (0 < nodes) × (nodes ≤ 2 ^ 32) }
    requires room { HasRoom slots.old (nodes - 1) }
    ensures size { IsPowerOfTwo (length slots.new) }
    ensures half { 2 * nodes ≤ length slots.new }
    ensures first { (taken slots.new ≤ result) × (result < nodes) }
{
    if nodes <= slots.len() / 2 {
        return nodes - 1;
    }
    let count = (slots.len() * 4).max(64);
    slots.clear();
    slots.resize(count, VACANT);
    0
}

#[inline]
fn occupy(slots: &mut Vec<u32>, hash: usize, position: u32)
    requires size { IsPowerOfTwo (length slots.old) }
    requires room { taken slots.old < length slots.old }
    ensures size { length slots.new ≡ length slots.old }
    ensures count { taken slots.new ≤ taken slots.old + 1 }
{
    for step in 0..slots.len() {
        let slot = hash.wrapping_add(step) & (slots.len() - 1);
        if slots[slot] == VACANT {
            slots[slot] = position;
            return;
        }
    }
    unreachable!()
}

fn makes_vector(lane: Ty, count: u64) -> bool
    ensures { result ≡ is_vector (scalar (ty_of lane)) count }
{
    match lane {
        Ty::Unit => false,
        _ => is_lane_count(count),
    }
}

fn is_lane_count(count: u64) -> bool
    ensures { result ≡ is_vector (scalar (ty_of Ty.Bool)) count }
{
    count > 0 && count & (count - 1) == 0
}
