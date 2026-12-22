// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What MIR's type checker needs to know of each item, as in its `Headers.antt`.

ghost { from Rattle.known.specs.Declaring use IsDescribed };
ghost {
  from Rattle.lower.specs.Internal.Declaring use
    CanDeclare, CanDescribe, HasArgumentTerms, HasTable, HaveArgumentTerms, IsOfItem
};
ghost { from Rattle.lower.specs.Internal.Erasures.Describing use Erases, Numbers };
ghost { from Rattle.lower.specs.Internal.Erasures.Erasable use HasView, IsInTrait, IsWhole };
ghost { from Rattle.lower.specs.Internal.Erasures.Erasing use known_by };
ghost { from Rattle.lower.specs.Internal.Ready use KnowsType, world_by };
ghost { from Rattle.lower.specs.Making use Made, all_found, term_in };
ghost {
  from Rattle.lower.specs.Traits use
    GivesTraitTyping, HasSeats, LacksSeats, RefusesTraitTyping, method_of, part_kind, plain_trait
};
ghost {
  from Rattle.lower.specs.Typing use
    GivesTyping, RefusesTyping, has_table, kind_of, kinds_for, of_trait, part_for_argument,
    signature_of, typing_of, witness_of
};
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.types.specs.Checks.Declarable use NamesItsBounds };
ghost { from Rattle.types.specs.Items use find };
ghost { from Rattle.types.specs.Checks.Kinds use trait_in };
ghost { from Rattle.types.specs.Known use IsTrait };
ghost { from Rattle.types.specs.Closure.Mentions use parts_of, sort_of };
ghost { from Rattle.types.specs.Table use Has };
ghost {
  from Rattle.types.types use
    closed-Sort as Sort, item-ItemKind as ItemKind, item-Trait as Trait, table-Ty as source_Ty_
};
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Lists use flat_map };
ghost { from RattleLemmas.Options use IfSome, IsSome, IsSomeAnd };
ghost { from RattleLemmas.Quantifiers use All, Any };
ghost { from RattleLemmas.Results use IfErr, IfOk, MatchResult };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_or };
ghost { from std.List use map };

use crate::checked::{after, before, nth, to_u32};
use crate::erasure::{Erasure, trait_in, trait_item};
use crate::families::family_kind;
use crate::{Context, Error};
use base::ItemId;
use mir::{List, PackedFunction, TermIndex};
use types::{FAMILY_TYPE, Head, Implementation, Item, ItemKind, Parameter, Part, Table, Trait, Ty};

#[derive(Drop)]
pub enum Header {
    /// These two name the terms of the item's declaration.
    Type(Vec<Kind>),
    Impl(Vec<Kind>),
    Function(Signature),
    /// The first has the trait's terms, and the kinds of its parts. The rest are its methods.
    Trait(Signature, Vec<Signature>),
}

#[derive(Drop)]
pub enum Kind {
    Type,
    Constant,
    /// With each part that is fixed, by its path.
    Witness(ItemId, Vec<(Vec<u32>, TermIndex)>),
    AnyWitness,
    /// With how many arguments it takes, and what is fixed once it has them.
    Family(ItemId, u32, Vec<(Vec<u32>, TermIndex)>),
}

#[derive(Drop)]
pub struct Signature {
    function: PackedFunction,
    kinds: Vec<Kind>,
}

impl Signature {
    pub(crate) fn new<'t>(
        generics: mir::Generics<'t>,
        kinds: Vec<Kind>,
        parameters: &'t [mir::Ty],
        returned: mir::Ty,
    ) -> Self
        ensures generics { result.function.generics ≡ generics }
        ensures kinds { result.kinds ≡ kinds }
        ensures parameters { result.function.parameters ≡ parameters.now }
        ensures returns { result.function.result ≡ returned }
    {
        let function = PackedFunction::new(&mir::Function {
            generics,
            parameters: List::new(parameters),
            result: returned,
            variables: List::empty(),
            entry: mir::Entry::Start,
            body: mir::Body::empty(),
        });
        Signature { function, kinds }
    }

    /// The generics, parameters and result. It has no body.
    pub fn function(&self) -> mir::Function<'_> {
        self.function.get()
    }

    pub fn kinds(&self) -> &[Kind] {
        &self.kinds
    }
}

impl<'a> Context<'a> {
    /// This reads only the item, so it gives the same header in every crate.
    pub(crate) fn typing_header_in(&self, item: &Item) -> Result<Option<Header>, Error>
        requires item { CanDescribe self.now item.now }
        requires bounds { IsDescribed (world_by self.now) item.now }
        ensures gives { IfOk result (GivesTyping self.now.items.now self.now.local.now item.now) }
        ensures refuses {
            IfErr result (RefusesTyping self.now.items.now self.now.local.now item.now)
        }
        ensures of_trait {
            (it : Trait)
            → item.now.kind ≡ ItemKind.Trait it
            → MatchResult result
                (GivesTraitTyping self.now.items.now self.now.local.now item.now it)
                (RefusesTraitTyping self.now.items.now self.now.local.now item.now it)
        }
    {
        if let Some(family) = self.view().as_family(item.id()) {
            return Ok(Some(self.family_header(family)?));
        }

        let (table, parameters) = (item.table(), item.generics().parameters());
        let erasure = Erasure::of_item(self, item)?;
        if let ItemKind::Trait(it) = item.kind() {
            return if it.is_marker() {
                Ok(None)
            } else {
                Ok(Some(self.trait_header(item, it)?))
            };
        }

        let kinds = self.kinds_of(parameters, table, &erasure, Vec::new());
        match item.kind() {
            ItemKind::Type(_) => Ok(Some(Header::Type(kinds))),
            ItemKind::Impl(it) => match it.implements() {
                Some(bound) if self.has_table(table, bound) => Ok(Some(Header::Impl(kinds))),
                _ => Ok(None),
            },
            ItemKind::Function(it)
                if matches!(
                    it.implementation(),
                    Implementation::Written
                        | Implementation::Derived
                        | Implementation::Upcast
                        | Implementation::Linked
                ) || it.is_foreign() => {
                Ok(Some(Header::Function(signature(&erasure, kinds, table.children_at(it.ty())))))
            }
            ItemKind::Const(ty) => Ok(Some(Header::Function(signature(&erasure, kinds, &[*ty])))),
            _ => Ok(None),
        }
    }

    fn trait_header(&self, item: &Item, it: &Trait) -> Result<Header, Error>
        requires item { CanDescribe self.now item.now }
        requires bounds { IsDescribed (world_by self.now) item.now }
        requires kind { item.now.kind ≡ ItemKind.Trait it.now }
        requires plain { item.now.generics.inherited ≡ 0 }
        requires has_table { it.now.is_marker ≡ false }
        ensures seats {
            let known = known_by self.now in
            let last = length item.now.generics.parameters - 1 in
            MatchResult result
              (λ _.
                All
                  (λ id. IsSomeAnd (world_by self.now id) λ method. HasSeats known method last)
                  it.now.methods)
              (λ error.
                LacksSeats known item.now last error
                ⊎ Any
                    (λ id.
                      IsSomeAnd (world_by self.now id) λ method. LacksSeats known method last error)
                    it.now.methods)
        }
        ensures value {
            IfOk result λ header. (spare : ℕ)
              → IsSomeAnd
                  (plain_trait
                    (find self.now.items.now)
                    (known_by self.now)
                    spare
                    (world_by self.now)
                    item.now it.now)
                  λ its. typing_of header ≡ of_trait its
        }
    {
        let (inherited, part_count) = (
            item.generics().parameters().len(),
            to_u32(it.parts().len()),
        );
        let erasure = Erasure::in_trait(self, item, inherited, part_count)?;

        let mut parts = Vec::new();
        self.push_part_kinds(item, &erasure, &mut parts);
        let arguments = before(item.generics().parameters(), inherited - 1);
        let parts = self.kinds_of(after(arguments, 1), item.table(), &erasure, parts);

        let mut methods = Vec::new();
        for &id in it.methods() {
            let method = self.view().find(id).unwrap();
            methods.push(self.method_signature(item.id(), method, inherited, part_count)?);
        }

        let none: [mir::Ty; 0] = [];
        Ok(Header::Trait(
            Signature::new(erasure.generics(), parts, &none, mir::Ty::Unit),
            methods,
        ))
    }

    fn method_signature(
        &self,
        trait_id: ItemId,
        method: &Item,
        inherited: usize,
        part_count: u32,
    ) -> Result<Signature, Error>
        requires method { CanDeclare self.now method.now }
        requires bounds { NamesItsBounds (world_by self.now) method.now }
        requires kind { sort_of method.now.kind ≡ Sort.Function }
        requires in_trait { IsInTrait self.now method.now inherited }
        ensures seats {
            MatchResult result
              (λ _. HasSeats (known_by self.now) method.now (inherited - 1))
              (LacksSeats (known_by self.now) method.now (inherited - 1))
        }
        ensures value {
            IfOk result λ it. (spare : ℕ)
              → method_of
                  (find self.now.items.now)
                  (known_by self.now)
                  spare trait_id inherited part_count method.now
                ≡ Some (signature_of it)
        }
    {
        let ItemKind::Function(header) = method.kind() else {
            unreachable!()
        };
        let (table, parameters) = (method.table(), method.generics().parameters());
        let erasure = Erasure::in_trait(self, method, inherited, part_count)?;
        let first = vec![Kind::Witness(trait_id, Vec::new())];
        let kinds = self.kinds_of(after(parameters, inherited), table, &erasure, first);
        Ok(signature(&erasure, kinds, table.children_at(header.ty())))
    }

    pub(crate) fn push_part_kinds(&self, item: &Item, erasure: &Erasure, kinds: &mut Vec<Kind>)
        requires item { CanDeclare self.now item.now }
        requires kind { sort_of item.now.kind ≡ Sort.Trait }
        requires whole { IsWhole self.now item.now.table item.now.generics erasure.now }
        ensures {
            let known = known_by self.now in
            (made : Made) (spare : ℕ)
            → Numbers erasure.now (term_in known item.now made)
            → IsSomeAnd
                (all_found (
                  map
                    (part_kind (find self.now.items.now) known spare item.now made)
                    (parts_of item.now.kind)))
                λ declared. map kind_of kinds.new ≡ map kind_of kinds.old ++ declared
        }
    {
        let ItemKind::Trait(it) = item.kind() else {
            unreachable!()
        };
        for part in it.parts() {
            kinds.push(match *part {
                Part::Witness(bound) if self.has_table(item.table(), bound) => self.kind_of(
                    item.table(),
                    erasure,
                    bound,
                ),
                Part::Family(id) => family_kind(self, id),
                _ => Kind::Type,
            });
        }
    }

    pub(crate) fn kinds_of(
        &self,
        parameters: &[Parameter],
        table: &Table,
        erasure: &Erasure,
        mut kinds: Vec<Kind>,
    ) -> Vec<Kind>
        requires whole { IsOfItem self.now table.now erasure.now }
        requires bounds { HaveArgumentTerms self.now table.now erasure.now parameters.now }
        ensures {
            (term : source_Ty_ → ℕ)
            → Numbers erasure.now term
            → map kind_of result
              ≡ map kind_of kinds
                ++ flat_map
                    (kinds_for (find self.now.items.now) (known_by self.now) table.now term)
                    parameters.now
        }
    {
        for parameter in parameters {
            match *parameter {
                Parameter::Type(_) => kinds.push(Kind::Type),
                Parameter::Const(_) => kinds.push(Kind::Constant),
                Parameter::Witness(bound) if self.has_table(table, bound) => {
                    kinds.push(self.kind_of(table, erasure, bound))
                }
                Parameter::Witness(_) => {}
            }
        }
        kinds
    }

    pub(crate) fn has_table(&self, table: &Table, bound: Ty) -> bool
        requires has { Has table.now bound }
        requires is_trait { IfSome (trait_in table.now bound) (IsTrait self.now.items.now) }
        ensures settled { HasView self.now → IsTrue result → HasTable self.now table.now bound }
        ensures value { result ≡ has_table (known_by self.now) table.now bound }
    {
        match trait_in(table, bound) {
            Some(id) => !trait_item(self, id).1.is_marker(),
            None => false,
        }
    }

    fn kind_of(&self, table: &Table, erasure: &Erasure, bound: Ty) -> Kind
        requires whole { IsOfItem self.now table.now erasure.now }
        requires bound { IsSome (trait_in table.now bound) }
        requires arguments { HasArgumentTerms self.now table.now erasure.now bound }
        ensures {
            (term : source_Ty_ → ℕ)
            → Numbers erasure.now term
            → IfSome (trait_in table.now bound) λ trait.
              kind_of result
              ≡ witness_of (find self.now.items.now) (known_by self.now) table.now term trait bound
        }
    {
        let id = trait_in(table, bound).unwrap();
        let part_count = to_u32(trait_item(self, id).1.parts().len());

        let mut fixed = Vec::new();
        for index in 0..table.children_at(bound).len() {
            let (mut path, mut value) = (Vec::new(), nth(table.children_at(bound), index));
            while let Head::Binding(part) = table.head_at(value) {
                path.push(part);
                // Its family has no arguments, so only the outer witness comes before the declared parts.
                if table.is_generic_binding_at(value) {
                    path.push(1 + FAMILY_TYPE);
                }
                value = nth(table.children_at(value), 0);
            }
            if path.is_empty() {
                path.push(part_for_argument(part_count, to_u32(index)));
            }
            fixed.push((path, erasure.term(value)));
        }
        Kind::Witness(id, fixed)
    }
}

/// `Self` is part 0. A trait's other arguments follow the parts that it declares.
pub(crate) fn part_for_argument(part_count: u32, index: u32) -> u32
    ensures { result ≡ part_for_argument part_count index }
{
    if index == 0 {
        0
    } else {
        to_u32(part_count as usize + index as usize - 1)
    }
}

/// From the result and then the parameters.
fn signature(erasure: &Erasure, kinds: Vec<Kind>, types: &[Ty]) -> Signature
    requires some { 0 < length types.now }
    requires known { All (KnowsType erasure.now) types.now }
    ensures count { result.function.generics.parameter_count ≡ erasure.now.parameter_count }
    ensures terms { result.function.generics.terms ≡ erasure.now.terms }
    ensures kinds { result.kinds ≡ kinds }
    ensures types {
        (erased : source_Ty_ → Mir.Ty)
        → Erases erasure.now erased
        → (map ty_of result.function.parameters ≡ map erased (drop 1 types.now))
          × (ty_of result.function.result ≡ get_or (map erased types.now) 0 Mir.unit)
    }
{
    let mut parameters = Vec::new();
    for &ty in after(types, 1) {
        parameters.push(erasure.ty(ty));
    }
    Signature::new(
        erasure.generics(),
        kinds,
        &parameters,
        erasure.ty(nth(types, 0)),
    )
}
