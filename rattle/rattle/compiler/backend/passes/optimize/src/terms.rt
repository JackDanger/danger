// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closed types, witnesses and instances, evaluated as in the semantics' `Types.antt`.
//!
//! Each thread has one table of them. While a function is being optimized its terms are indices into
//! that table, so two of its types are the same if they are `==`.

ghost { from Rattle.layout.specs.Internal.Functions use IsRightIn };
ghost { from Rattle.layout.specs.Sources use Declares };
ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.mir_library.specs.Ordered use IsDeclaredInOrder };
ghost {
  from Rattle.mir_optimizer.specs.Terms use
    AreBelow, AreTrueIn, HasArguments, HasContext, HasSize, HasTerms, IsAccepting, IsFactBelow,
    IsHead, IsInOrder, IsTrueIn, IsTypeBelow, KeepsItems, Known, Knows, Learns, MapsBelow, Means,
    SameItems, StaysAccepting, count_of, value_of, with_terms
};
ghost { from RattleDenotation.Context use concrete };
ghost { from RattleLanguage.Syntax use generic };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
ghost { from native.List use get_elem? as slice_get };

mod compare;
mod constants;
mod embedding;
mod evaluate;
mod exposed;
mod fact;
mod fields;
mod import;
mod interner;
mod kinds;
mod node;
mod output;
mod shape;

use crate::table::Table;
use base::{ItemId, SmallVec, checked};
pub use compare::is_same_term;
pub use constants::{Held, Wanted, find_constant};
pub use embedding::Embeddings;
pub use exposed::{exposed_by, handed_by};
use fact::Fact;
pub use fact::Size;
pub use fields::holds_too_many;
use interner::Interner;
pub use kinds::{
    array_length, inside_uninit, is_maybe_uninit, is_restricted, is_vector, lanes_of, length_of,
    part_of_table,
};
use layout::Layouts;
use limits::CompilationConfig;
use mir::{Declaration, Generics, TermIndex, Ty};
use mir_library::Declarations;
pub use node::{Head, Instance, mix};
use node::{Node, function_hash};
pub use output::{Mentioned, as_known, describe};
pub use shape::Sizes;
use std::collections::HashMap;
use std::marker::Model;
use std::mem::replace;

pub type TermId = u32;

/// The values of a function's parameters and terms.
pub type Environment = Table<TermId>;

#[derive(Drop)]
pub struct Terms<'a> {
    declarations: &'a Declarations,
    interner: Interner,
    layouts: Layouts<'a>,

    facts: Table<Fact>,
    /// Where to look for a fact, by a hash of what it is about.
    by_key: HashMap<u64, u32>,

    /// Kept between uses, since its table is as long as the table of terms.
    spare: Mentioned,

    has_refused: bool,
    ghost invariant: {
        All (IsFactBelow (length interner)) facts
          × MapsBelow (length facts) by_key
          × Knows
              (declarations.now.items, interner, has_refused)
              λ c. AreTrueIn c facts × IsRightIn layouts c.declarations
    },
    ghost in_order: { IsInOrder interner },
}

impl<'a> Model for Terms<'a> {
    ghost Value = { Known };

    ghost Terms = {
        λ declarations interner layouts facts by_key spare has_refused. (declarations.now.items, interner, has_refused)
    };
}

impl<'a> Terms<'a> {
    pub fn new(declarations: &'a Declarations) -> Self
        ensures items { result.0 ≡ declarations.now.items }
        ensures accepting { IsAccepting result }
    {
        Terms {
            declarations,
            interner: Interner::new(),
            layouts: Layouts::with_capacity(0),
            facts: Table::new(),
            by_key: HashMap::new(),
            spare: Mentioned::new(),
            has_refused: false,
        }
    }

    /// Another table, with the same declarations and no terms. It doesn't allocate.
    pub fn blank(&self) -> Self
        ensures { SameItems self.now result }
    {
        Terms::new(self.declarations)
    }

    pub fn declarations(&self) -> &'a Declarations
        ensures { result.now.items ≡ self.now.0 }
    {
        self.declarations
    }

    /// Gives up on the function at hand, which then stays as it is. What follows promises nothing.
    #[cold]
    pub fn refuse(&mut self)
        ensures learns { Learns self.old self.new λ _. ⊥ }
        ensures items { KeepsItems self.old self.new }
    {
        self.has_refused = true;
    }

    #[inline]
    pub fn require(&mut self, holds: bool)
        ensures learns { Learns self.old self.new λ _. IsTrue holds }
        ensures items { KeepsItems self.old self.new }
    {
        if !holds {
            self.refuse();
        }
    }

    /// Whether nothing has been refused.
    pub fn accepts(&self) -> bool
        ensures context { IsTrue result → HasContext self.now }
        ensures refused { IsFalse result → Knows self.now λ _. ⊥ }
    {
        !self.has_refused
    }

    pub fn limits(&self) -> CompilationConfig
        ensures limits { result ≡ self.now.0.0 }
        ensures context { IsAccepting self.now → HasContext self.now }
    {
        self.declarations.limits()
    }

    #[inline]
    fn max_type_depth(&self) -> u32
        ensures { Knows self.now λ c. c.declarations.limits.max_type_depth ≡ result }
    {
        self.limits().max_type_depth()
    }

    pub fn count(&self) -> u32
        ensures { result ≡ count_of self.now }
    {
        checked::to_u32(self.interner.len())
    }

    /// All look-ups go through this.
    #[inline]
    fn node(&self, term: TermId) -> &Node
        requires { term < count_of self.now }
        ensures item { slice_get self.now.1 term ≡ Some result.now }
        ensures head { IsHead result.now.head }
        ensures arguments { AreBelow term result.now.arguments }
        ensures count { HasArguments result.now.head (length result.now.arguments) }
        ensures means {
            Knows self.now λ c. Means c term result.now.head result.now.arguments
        }
    {
        self.interner.get(term)
    }

    /// A term's head, and a copy of its arguments.
    pub fn unpack(&self, term: TermId) -> (Head, SmallVec<TermId>)
        requires { term < count_of self.now }
        ensures head { IsHead result.0 }
        ensures arguments { AreBelow (count_of self.now) result.1 }
        ensures count { HasArguments result.0 (length result.1) }
        ensures means { Knows self.now λ c. Means c term result.0 result.1 }
    {
        let node = self.node(term);
        (node.head, SmallVec::from_slice(node.arguments.as_slice()))
    }

    #[inline]
    pub fn head(&self, term: TermId) -> Head
        requires { term < count_of self.now }
        ensures head { IsHead result }
        ensures means { Knows self.now λ c. (arguments : List ℕ) × Means c term result arguments }
    {
        self.node(term).head
    }

    /// It is the same on every thread and in every crate.
    pub fn instance_hash(&self, instance: Instance) -> u64
        requires { instance.term < count_of self.now }
    {
        let mut hash = function_hash(instance.function);
        for argument in self.arguments(instance.term) {
            hash = mix(hash, self.node(*argument).hash);
        }
        hash
    }

    /// How deeply its arguments nest.
    pub fn depth(&self, term: TermId) -> u32
        requires { term < count_of self.now }
    {
        self.node(term).depth
    }

    pub fn arguments(&self, term: TermId) -> &[TermId]
        requires { term < count_of self.now }
        ensures { AreBelow (count_of self.now) result.now }
    {
        self.node(term).arguments.as_slice()
    }

    #[inline]
    pub fn to_ty(&self, term: TermId) -> Ty
        requires { term < count_of self.now }
        ensures has { IsTypeBelow (count_of self.now) result }
        ensures value { Knows self.now λ c. concrete c (ty_of result) ≡ value_of c term }
    {
        match self.head(term) {
            Head::Scalar(ty) => ty,
            _ => Ty::Term(term),
        }
    }

    fn find(&self, hash: u64) -> Option<TermId>
        ensures { IfSome result λ term. term < count_of self.now }
    {
        self.interner.find(hash)
    }

    fn intern(&mut self, head: Head, arguments: &[TermId]) -> TermId
        requires head { IsHead head }
        requires arguments { AreBelow (count_of self.old) arguments.now }
        requires count { HasArguments head (length arguments.now) }
        ensures learns { Learns self.old self.new λ c. Means c result head arguments.now }
        ensures items { KeepsItems self.old self.new }
        ensures accepting { StaysAccepting self.old self.new }
        ensures has { result < count_of self.new }
    {
        self.interner.intern(head, arguments)
    }

    fn declaration(&self, id: ItemId) -> Option<Declaration<'a>>
        ensures declared { Knows self.now λ c. IfSome result (Declares c.declarations id) }
        ensures in_order { IfSome result IsDeclaredInOrder }
    {
        Some(self.declarations.items().find(id)?.declaration())
    }

    #[inline]
    fn recall(&self, key: u64) -> Option<Fact>
        ensures has { IfSome result (IsFactBelow (count_of self.now)) }
        ensures holds { Knows self.now λ c. IfSome result (IsTrueIn c) }
    {
        let index = *self.by_key.get(&key)?;
        Some(self.facts.item(index))
    }

    fn remember(&mut self, key: u64, fact: Fact)
        requires has { IsFactBelow (count_of self.old) fact }
        requires holds { Knows self.old λ c. IsTrueIn c fact }
        ensures { self.new ≡ self.old }
    {
        let index = self.facts.push(fact);
        self.by_key.insert(key, index);
    }

    fn take_spare(&mut self) -> Mentioned
        ensures terms { self.new ≡ self.old }
        ensures empty { (result.numbering.items ≡ []) × (result.written ≡ []) }
    {
        let mut spare = replace(&mut self.spare, Mentioned::new());
        spare.clear();
        spare
    }

    fn keep_spare(&mut self, spare: Mentioned)
        ensures { self.new ≡ self.old }
    {
        self.spare = spare;
    }

    /// Whether a layout has given up. The next one starts afresh.
    fn forget_if_spent(&mut self) -> bool
        ensures { self.new ≡ self.old }
    {
        if !self.layouts.gave_up() {
            return false;
        }
        self.layouts.clear();
        true
    }

    /// The size of one of a function's terms.
    fn lay_out(&mut self, generics: &Generics<'_>, index: TermIndex) -> Option<Size>
        ensures terms { self.new ≡ self.old }
        ensures size {
            Knows self.old λ c. (terms : List ℕ)
              → HasTerms c (generics_of generics.now) [] terms
              → IfSome result (HasSize (with_terms c terms) (generic index))
        }
    {
        fields::load_size(
            &mut self.layouts,
            self.declarations.items(),
            generics,
            index,
        )
    }
}
