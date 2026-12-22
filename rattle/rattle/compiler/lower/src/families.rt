// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The hidden traits and impls of generic associated types.
//!
//! In MIR, a family's parts are its own arguments, then the outer witness, and then those that it declares.

ghost { from Rattle.lower.specs.Internal.Declaring use CanDeclare, IsImplOf };
ghost { from Rattle.lower.specs.Internal.Erasures.Erasable use IsCounted, IsInFamily };
ghost { from Rattle.lower.specs.Internal.Erasures.Erasing use known_by };
ghost { from Rattle.lower.specs.Internal.Ready use world_by };
ghost { from Rattle.lower.specs.Internal.Running use GivesImpl };
ghost { from Rattle.lower.specs.Known use as_trait };
ghost { from Rattle.lower.specs.Lowers use OnlyGrows };
ghost {
  from Rattle.lower.specs.Traits use HasSeats, LacksSeats, family_kind, family_trait, own_arguments
};
ghost { from Rattle.lower.specs.Typing use kind_of, of_trait, typing_of };
ghost { from Rattle.types.specs.Items use find };
ghost { from Rattle.types.specs.Known use IsTrait };
ghost { from Rattle.types.specs.Closure.Mentions use sort_of };
ghost {
  from Rattle.types.types use closed-Sort as Sort, item-ItemKind as ItemKind, item-Trait as Trait
};
ghost { from RattleLemmas.Options use IfSome, IsSomeAnd };
ghost { from RattleLemmas.Results use IfOk, MatchResult };
ghost { from std.Option use map as option_map };

use crate::checked::{after, before, to_u32};
use crate::erasure::{Erasure, is_marker, shown_by, trait_item};
use crate::headers::{Header, Kind, Signature};
use crate::{Context, Error, Lowered, Scratch};
use base::{ItemId, SmallVec};
use mir::{Declaration, List};
use types::{Family, Impl, Item, Ty};

/// Markers aren't passed. This is also the index of the outer witness.
pub(crate) fn argument_count(cx: &Context<'_>, family: &Item) -> u32
    requires { IsCounted cx.now family.now }
    ensures { result ≡ length (own_arguments (known_by cx.now) family.now) }
{
    let (table, generics) = (family.table(), family.generics());
    let mut count: u32 = 0;
    for index in generics.inherited() as usize..generics.parameters().len() - 1 {
        if !is_marker(cx, shown_by(table, &generics.parameters()[index])) {
            count = to_u32(count as usize + 1);
        }
    }
    count
}

/// As a part of the outer trait, whose own witness is term 0.
pub(crate) fn family_kind(cx: &Context<'_>, id: ItemId) -> Kind
    requires is_trait { IsTrait cx.now.items.now id }
    requires counted { IfSome (find cx.now.items.now id) (IsCounted cx.now) }
    ensures {
        (spare : ℕ)
        → Some (kind_of result)
          ≡ option_map
              (family_kind (find cx.now.items.now) (known_by cx.now) spare)
              (find cx.now.items.now id)
    }
{
    let count = argument_count(cx, trait_item(cx, id).0);
    let outer = vec![(vec![count], 0)];
    if count == 0 {
        Kind::Witness(id, outer)
    } else {
        Kind::Family(id, count, outer)
    }
}

impl<'a> Context<'a> {
    pub(crate) fn family_header(&self, family: Family<'_>) -> Result<Header, Error>
        requires family { IsInFamily self.now family }
        requires item { CanDeclare self.now family.item.now }
        requires kind { sort_of family.item.now.kind ≡ Sort.Trait }
        ensures seats {
            let item = family.item.now in
            let last = length item.generics.parameters - 1 in
            MatchResult result
              (λ _. HasSeats (known_by self.now) item last)
              (LacksSeats (known_by self.now) item last)
        }
        ensures value {
            let item = family.item.now in
            IfOk result λ header. (it : Trait) (spare : ℕ)
              → item.kind ≡ ItemKind.Trait it
              → IsSomeAnd
                  (family_trait (find self.now.items.now) (known_by self.now) spare item it)
                  λ its. typing_of header ≡ of_trait its
        }
    {
        let erasure = Erasure::in_family(self, family)?;
        let generics = family.item().generics();
        let arguments = before(generics.parameters(), generics.parameters().len() - 1);
        let mut kinds = self.kinds_of(
            after(arguments, generics.inherited() as usize),
            family.item().table(),
            &erasure,
            Vec::new(),
        );
        kinds.push(Kind::Witness(family.outer().id(), Vec::new()));
        self.push_part_kinds(family.item(), &erasure, &mut kinds);

        let none: [mir::Ty; 0] = [];
        Ok(Header::Trait(
            Signature::new(erasure.generics(), kinds, &none, mir::Ty::Unit),
            Vec::new(),
        ))
    }

    pub(crate) fn family_impl(
        &self,
        item: &Item,
        it: &Impl,
        header: Ty,
        family: Family<'_>,
        scratch: &mut Scratch,
        out: &mut Lowered,
    ) -> Result<(), Error>
        requires item { IsImplOf self.now item.now it.now header family.item.now.path.id }
        requires family { world_by self.now family.item.now.path.id ≡ Some family.item.now }
        requires listed { find self.now.items.now family.item.now.path.id ≡ Some family.item.now }
        requires table { IsSomeAnd (as_trait family.item.now) λ its. its.is_marker ≡ false }
        requires inherits { 0 < family.item.now.generics.inherited }
        ensures grows { OnlyGrows out.old out.new }
        ensures lowers { GivesImpl self.now item.now it.now out.old out.new result }
    {
        let Some([outer, own @ ..]) = family.arguments_of(item) else {
            return Err(Error::IncompleteImpl);
        };
        let (table, erasure) = (item.table(), &mut scratch.erasure);
        erasure.start_declaration(self, item.generics().parameters(), table)?;

        let mut parts = SmallVec::new();
        erasure.add_terms(self, table, own, &mut parts)?;
        parts.push(erasure.add_term(self, table, *outer)?);
        parts.extend_from_slice(
            self.impl_parts(item, it, family.id(), header, erasure)?
                .as_slice(),
        );

        out.declare(
            item.id(),
            &Declaration::Impl(mir::Impl {
                trait_id: family.id(),
                generics: erasure.generics(),
                parts: List::new(parts.as_slice()),
                methods: List::empty(),
                constants: List::empty(),
            }),
        );
        Ok(())
    }
}
