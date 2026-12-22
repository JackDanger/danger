// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types whose generic arguments are all known.

ghost { from Rattle.layout.specs.Errors use Gives, IsDefinite, Relates };
ghost { from Rattle.layout.specs.Handles use Agrees, Meaning, value_of };
ghost { from Rattle.layout.specs.Internal.Memos use HasShape, IsValid, behind };
ghost { from Rattle.layout.specs.Internal.Owning use IsClosed };
ghost { from Rattle.layout.specs.Internal.Ranges use Knows, KnowsAll };
ghost {
  from Rattle.layout.specs.Interpreting use
    HasMeanings, IsLaidOut, IsMeaningOf, IsMethod, IsTidy, IsViewOf, Known, Learns, Owns, OwnsAll,
    OwnsParts, Shows, argument_count_of, argument_of, known_of, least_arguments, shape_in, size_in
};
ghost { from Rattle.layout.specs.Shape use as_extent, types_in };
ghost { from Rattle.layout.specs.Sources use Declares };
ghost { from Rattle.layout.types use concrete-Concrete as Concrete, types-View as View };
ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from Rattle.mir.specs.Types.Items.ItemTypeDefinition use TypeDefinition };
ghost { from Rattle.mir.types use item-Declaration as Declaration_variants_ };
ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
ghost { from RattleLanguage.Layout use extent_of, layout_of, shape_of };
ghost { from RattleLanguage.Options use is_some };
ghost { from RattleLanguage.Types use array_of, instantiate, part_of, simd_of };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Results use IfErr, IfOk, MatchResult, OnOk };
ghost { from RattleUsable.Conditions use Each };
ghost { from std.List use map };
ghost { from std.Option use none, some };

use crate::concrete::{Concrete, Node};
use crate::environment::Environment;
use crate::error::Error;
use crate::evaluate;
use crate::item::{Item, ItemMap};
use crate::layout::Layout;
use crate::lookup::Unshared;
use crate::shape::Shape;
use crate::table::{Budget, Table};
use base::ItemId;
use mir::{Declaration, Element, Generics, Ty};
use std::marker::Model;

/// The types, const arguments and witnesses that a run of a program has met. Each has one handle,
/// and is laid out once.
#[derive(Drop)]
pub struct Types<'a> {
    items: &'a ItemMap,
    table: Table<'a>,
    ghost invariant: {
        HasMeanings (known_of items.now table)
          × ((m : Meaning)
              → IsMeaningOf m (known_of items.now table)
              → IsValid behind m table.kept.memo.entries table.kept.shared)
          × IsClosed table
    },
}

impl<'a> Model for Types<'a> {
    ghost Value = { Known };

    ghost Types = {
        λ items table. known_of items.now table
    };

    ghost facts = { HasMeanings };
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum View {
    Scalar(Ty),
    Array(Concrete, u64),
    Simd(Concrete, u64),
    MaybeUninit(Concrete),
    Instance(ItemId),
    Const(u64),
    Witness(ItemId),
}

impl<'a> Types<'a> {
    pub fn new(items: &'a ItemMap) -> Self
        ensures { result.items ≡ items.now }
    {
        Types {
            items,
            table: Table::with_capacity(0),
        }
    }

    pub fn declaration(&self, id: ItemId) -> Option<Declaration<'a>>
        ensures value {
            (m : Meaning) → IsMeaningOf m self.now → IfSome result (Declares m.program id)
        }
        ensures found {
            (ty : Concrete)
            → Shows self.now ty (View.Instance id)
            → is_some (size_in self.now ty) ≡ true
            → (definition : TypeDefinition) × (result ≡ Some (Declaration_variants_.«Type» definition))
        }
    {
        self.items.note_unshared();
        Some(self.items.find(id)?.declaration())
    }

    /// Whether the handle can have come from this table.
    pub fn owns(&self, handle: Concrete) -> bool
        ensures owned { result ≡ true → Owns self.now handle }
        ensures foreign { Owns self.now handle → result ≡ true }
    {
        self.table.nodes.knows(handle)
    }

    pub fn owns_all(&self, handles: &[Concrete]) -> bool
        ensures owned { result ≡ true → Each (Owns self.now) handles.now }
        ensures foreign { Each (Owns self.now) handles.now → result ≡ true }
    {
        for handle in handles {
            if !self.owns(*handle) {
                return false;
            }
        }
        true
    }

    pub fn view(&self, handle: Concrete) -> View
        requires { Owns self.now handle }
        ensures value {
            (m : Meaning) → IsMeaningOf m self.now → IsViewOf m (value_of m handle) result
        }
        ensures owned { OwnsParts self.now result }
        ensures shows { Shows self.now handle result }
    {
        if let Some(scalar) = handle.as_scalar() {
            return View::Scalar(scalar);
        }
        match self.table.nodes.get(handle.index) {
            Node::Array(element, length) => View::Array(element, length),
            Node::Simd(lane, count) => View::Simd(lane, count),
            Node::MaybeUninit(inner) => View::MaybeUninit(inner),
            Node::Instance(_, id) => View::Instance(id),
            Node::Const(number) => View::Const(number),
            Node::Witness(_, id) => View::Witness(id),
            Node::Unknown(_) | Node::Argument(..) => unreachable!(),
        }
    }

    /// Gives `None` only for a handle that is from another table.
    pub fn try_view(&self, handle: Concrete) -> Option<View>
        ensures {
            (m : Meaning) → IsMeaningOf m self.now → IfSome result (IsViewOf m (value_of m handle))
        }
    {
        if let Some(scalar) = handle.as_scalar() {
            return Some(View::Scalar(scalar));
        }
        let Some(node) = self.table.nodes.try_get(handle.index) else {
            return None;
        };

        match node {
            Node::Array(element, length) => Some(View::Array(element, length)),
            Node::Simd(lane, count) => Some(View::Simd(lane, count)),
            Node::MaybeUninit(inner) => Some(View::MaybeUninit(inner)),
            Node::Instance(_, id) => Some(View::Instance(id)),
            Node::Const(number) => Some(View::Const(number)),
            Node::Witness(_, id) => Some(View::Witness(id)),
            Node::Unknown(_) | Node::Argument(..) => None,
        }
    }

    /// How many generic arguments a witness has been given.
    #[partial]
    pub fn argument_count(&self, witness: Concrete) -> Result<usize, Error>
        requires { Owns self.now witness }
        ensures value {
            (m : Meaning)
            → IsMeaningOf m self.now
            → Gives result (λ count. count) (argument_count_of (value_of m witness))
        }
        ensures definite { IfErr result IsDefinite }
    {
        match self.table.nodes.as_witness(witness) {
            Ok(found) => Ok(self.table.nodes.count(found.1) as usize),
            Err(error) => Err(error),
        }
    }

    /// One of a witness's generic arguments.
    #[partial]
    pub fn argument(&self, witness: Concrete, index: u32) -> Result<Concrete, Error>
        requires { Owns self.now witness }
        ensures value {
            (m : Meaning)
            → IsMeaningOf m self.now
            → Gives result (value_of m) (argument_of (value_of m witness) index)
        }
        ensures owned { MatchResult result (Owns self.now) IsDefinite }
    {
        match self.table.nodes.as_witness(witness) {
            Ok(found) => {
                let arguments = self.table.nodes.unpack(found.1, Environment::new());
                arguments.lookup(index)
            }
            Err(error) => Err(error),
        }
    }

    /// The generic arguments of a type or a witness, or the element of an array.
    #[partial]
    pub fn arguments_of(&self, handle: Concrete) -> Vec<Concrete>
        requires { Owns self.now handle }
        ensures owned { Each (Owns self.now) result }
        ensures element {
            (view : View) → Shows self.now handle view → least_arguments view ≤ length result
        }
    {
        self.table.nodes.arguments_of(handle)
    }

    pub fn array(&mut self, element: Concrete, length: u64) -> Concrete
        requires { Owns self.old element }
        ensures value {
            Learns self.old self.new λ m. value_of m result ≡ array_of (value_of m element) length
        }
        ensures shows { Shows self.new result (View.Array element length) }
        ensures owned { Owns self.new result }
    {
        self.table.nodes.handle(Node::Array(element, length))
    }

    pub fn simd(&mut self, lane: Concrete, count: u64) -> Concrete
        requires { Owns self.old lane }
        ensures value {
            Learns self.old self.new λ m. value_of m result ≡ simd_of (value_of m lane) count
        }
        ensures shows { Shows self.new result (View.Simd lane count) }
        ensures owned { Owns self.new result }
    {
        self.table.nodes.handle(Node::Simd(lane, count))
    }

    #[partial]
    pub fn instantiate(
        &mut self,
        generics: &Generics<'_>,
        arguments: &[Concrete],
    ) -> Result<Environment, Error>
        requires { Each (Owns self.old) arguments.now }
        ensures value {
            Learns self.old self.new λ m.
              Relates result
                (Agrees m)
                (instantiate m.program (generics_of generics.now) (map (value_of m) arguments.now))
        }
        ensures owned { IfOk result (OwnsAll self.new) }
    {
        let environment = environment_of(
            arguments,
            arguments.len().saturating_add(generics.terms.len()),
        );

        let mut items = Unshared { map: self.items };
        evaluate::instantiate(&mut items, &mut self.table.nodes, generics, environment)
    }

    /// A witness's associated type, or the witness of one of its supertraits.
    #[partial]
    pub fn part(&mut self, witness: Concrete, index: u32) -> Result<Concrete, Error>
        requires { Owns self.old witness }
        ensures value {
            Learns self.old self.new λ m.
              Gives result
                (value_of m)
                (part_of m.program m.program.limits.max_type_depth (value_of m witness) index)
        }
        ensures owned { IfOk result (Owns self.new) }
    {
        let mut items = Unshared { map: self.items };
        evaluate::part(&mut items, &mut self.table.nodes, witness, index)
    }

    /// A witness's method, as a function and its first generic arguments.
    #[partial]
    pub fn method(
        &mut self,
        witness: Concrete,
        trait_id: ItemId,
        index: u32,
    ) -> Result<(ItemId, Vec<Concrete>), Error>
        requires { Owns self.old witness }
        ensures value {
            Learns self.old self.new λ m. IsMethod m (value_of m witness) trait_id index result
        }
        ensures owned { IfOk result λ it. Each (Owns self.new) it.1 }
    {
        let mut items = Unshared { map: self.items };
        evaluate::method(&mut items, &mut self.table.nodes, witness, trait_id, index)
    }

    #[partial]
    pub fn layout(&mut self, ty: Concrete) -> Result<Layout, Error>
        requires { Owns self.old ty }
        ensures value {
            Learns self.old self.new λ m.
              Relates result
                (λ own layout. extent_of layout ≡ as_extent own)
                (layout_of m.program (value_of m ty))
        }
        ensures laid_out { OnOk result (IsLaidOut self.new ty) }
        ensures size { IfOk result λ it. size_in self.new ty ≡ Some it.size }
    {
        self.items.note_unshared();
        let mut items = Unshared { map: self.items };
        self.table.budget = Budget::new();
        self.table.held.restart();
        let outcome = self.table.lay_out_fully(&mut items, ty);
        self.table.nodes.note_acyclic();
        match outcome {
            Ok(measured) => Ok(measured.layout()),
            Err(error) => Err(error),
        }
    }

    /// The shape of a struct, an enum, an array or a vector. It is there once `layout` has succeeded
    /// on the type, or on one that holds it.
    #[inline]
    pub fn try_shape(&self, ty: Concrete) -> Option<&Shape>
        ensures value {
            (m : Meaning)
            → IsMeaningOf m self.now
            → MatchOption result
                (IsLaidOut self.now ty → shape_of m.program (value_of m ty) ≡ none)
                (λ shape. HasShape m (value_of m ty) shape.now)
        }
        ensures owned {
            IfSome result λ shape.
              Each (Each λ it. Owns self.now it × IsLaidOut self.now it) (types_in shape.now.parts)
        }
        ensures kept { option_copied result ≡ shape_in self.now ty }
    {
        self.table.kept.memo().get(ty)?.shape()
    }

    /// The shape of any type that has one by now.
    #[inline]
    pub fn kept_shape(&self, ty: Concrete) -> &Shape
        requires { is_some (shape_in self.now ty) ≡ true }
        ensures { shape_in self.now ty ≡ Some result.now }
    {
        self.try_shape(ty).unwrap()
    }

    /// Does nothing, but tells the caller's proof how shapes and sizes fit.
    #[inline]
    pub fn show(&self)
        ensures { IsTidy self.now }
    {
        let _ = &self.table;
    }
}

/// An environment with these arguments, and room for this many values.
fn environment_of(arguments: &[Concrete], capacity: usize) -> Environment
    ensures agrees { (m : Meaning) → Agrees m result (map some (map (value_of m) arguments.now)) }
    ensures known { (nodes : _) → Each (Knows nodes) arguments.now → KnowsAll nodes result }
{
    let mut environment = Environment::with_capacity(capacity);
    for argument in arguments {
        environment.push(Ok(*argument));
    }
    environment
}
