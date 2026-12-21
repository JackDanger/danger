// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What lowering reads, and what it gives.

ghost { from Rattle.lower.types use context-Error as Error };
ghost { from Rattle.types.specs.Internal.LocalIndex use IsIndexOf };

use base::ItemId;
use mir::{Declaration, Function, PackedDeclaration, PackedFunction};
use types::{Implementation, Item, ItemKind, Items, LangItem, LocalIndex, View};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    MissingLangItem(LangItem),
    /// A `dyn`'s table has over `MAX_BUILT_IN_PARTS` parts.
    TooManyParts,
    /// An item has over `MAX_TERMS` parameters in MIR.
    TooManyGenerics,
    /// There is no such intrinsic, or it has another signature.
    UnknownIntrinsic(ItemId),
    /// An intrinsic or a system call has no body to point to.
    PointerToIntrinsic(ItemId),
    /// One of an impl's parts has no witness.
    IncompleteImpl,
    /// A static's value isn't made of literals.
    NotConstant,
    /// A static's value copies over `max_copied_static_bytes`.
    StaticTooLarge,
    /// A static's value names a generic parameter.
    GenericStatic,
    /// A thread local's value isn't plainly all zeros.
    NotZero,
    /// C doesn't know the layout of a field that is passed to or from it by value.
    FieldCannotCross,
    /// The values that cross to C contain over `max_foreign_types` types.
    TooManyForeignTypes,
    /// A type needs a constant that isn't computed yet.
    Uncomputed,
    /// An enum's discriminants repeat, or one doesn't fit its type.
    InvalidDiscriminant,
    /// An item's path has the hash of a built-in type's or impl's.
    IdTaken(ItemId),
    /// A body names a `dyn`'s hidden type outside the scope that opens it.
    MisplacedOpening,
    /// An upcast's result isn't a pointer to a `dyn` with only bounds that its parameter has.
    InvalidUpcast,
}

/// Some of a program's MIR.
#[derive(Drop)]
pub struct Lowered {
    functions: Vec<(ItemId, PackedFunction)>,
    declarations: Vec<(ItemId, PackedDeclaration)>,
    generic_calls: Vec<(ItemId, ItemId)>,
}

impl Lowered {
    ghost { from Rattle.lower.specs.Items use Declares };
    ghost { from Rattle.lower.specs.Lowers use OnlyGrows };

    pub fn new() -> Self
        ensures functions { result.functions ≡ [] }
        ensures declarations { result.declarations ≡ [] }
    {
        Lowered {
            functions: Vec::new(),
            declarations: Vec::new(),
            generic_calls: Vec::new(),
        }
    }

    pub fn functions(&self) -> &[(ItemId, PackedFunction)]
        ensures { result.now ≡ self.now.functions }
    {
        &self.functions
    }

    pub fn declarations(&self) -> &[(ItemId, PackedDeclaration)]
        ensures { result.now ≡ self.now.declarations }
    {
        &self.declarations
    }

    /// Each function, with each generic function that it calls directly.
    pub fn generic_calls(&self) -> &[(ItemId, ItemId)] {
        &self.generic_calls
    }

    pub fn into_parts(
        self,
    ) -> (
        Vec<(ItemId, PackedFunction)>,
        Vec<(ItemId, PackedDeclaration)>,
    )
        ensures functions { result.0 ≡ self.functions }
        ensures declarations { result.1 ≡ self.declarations }
    {
        let Lowered {
            functions,
            declarations,
            ..
        } = self;
        (functions, declarations)
    }

    pub(crate) fn add_generic_call(&mut self, caller: ItemId, callee: ItemId)
        ensures functions { self.new.functions ≡ self.old.functions }
        ensures declarations { self.new.declarations ≡ self.old.declarations }
    {
        self.generic_calls.push((caller, callee));
    }

    pub(crate) fn define(&mut self, id: ItemId, function: &Function<'_>)
        ensures functions {
            self.new.functions ≡ self.old.functions ++ [ (id, function.now) ]
        }
        ensures declarations { self.new.declarations ≡ self.old.declarations }
    {
        self.functions.push((id, PackedFunction::new(function)));
    }

    pub fn declare_packed(&mut self, id: ItemId, declaration: PackedDeclaration)
        ensures grows { OnlyGrows self.old self.new }
        ensures declares { Declares self.old self.new [ (id, declaration) ] }
    {
        self.declarations.push((id, declaration));
    }

    pub(crate) fn declare(&mut self, id: ItemId, declaration: &Declaration<'_>)
        ensures functions { self.new.functions ≡ self.old.functions }
        ensures declarations {
            self.new.declarations ≡ self.old.declarations ++ [ (id, declaration.now) ]
        }
    {
        self.declarations
            .push((id, PackedDeclaration::new(declaration)));
    }
}

/// Its methods are `function`, `coroutine`, `static_item`, `item` and `built_ins`, which add to a
/// [`Lowered`], and `header` and `check_zeros`.
#[derive(Clone, Copy)]
pub struct Context<'a> {
    pub(crate) items: &'a Items,
    pub(crate) local: &'a [Item],
    pub(crate) index: LocalIndex<'a>,
    pub(crate) ghost is_indexed: { IsIndexOf index local.now },
}

/// The part of a context that a function adds.
#[derive(Clone, Copy)]
pub(crate) struct LocalItems<'a> {
    pub(crate) all: &'a [Item],
    pub(crate) index: LocalIndex<'a>,
    pub(crate) ghost is_indexed: { IsIndexOf index all.now },
}

impl<'a> Context<'a> {
    ghost { from Rattle.lower.specs.Known use find_item, known_of };
    ghost { from Rattle.lower.specs.Refusals use HasNoBody };
    ghost { from Rattle.lower.types use context-Error as Error };
    ghost { from RattleLemmas.Results use IfErr };
    ghost { from RattleLemmas.Options use IsSomeAnd };
    ghost { from RattleLemmas.Results use ok_or };
    ghost { from Rattle.std.specs.Collections.Hashed use referent as option_copied };
    ghost { from Rattle.types.specs.Items use find, lang_id };
    ghost { from Rattle.types.specs.Known use IsItem };

    /// `local` has the items that elaborating one body made, such as its closures' types and impls.
    pub(crate) fn new(items: &'a Items, local: &'a [Item], index: LocalIndex<'a>) -> Self
        requires { IsIndexOf index local.now }
        ensures items { result.items.now ≡ items.now }
        ensures local { result.local.now ≡ local.now }
    {
        Context {
            items,
            local,
            index,
        }
    }

    pub(crate) fn lang(&self, item: LangItem) -> Result<ItemId, Error>
        ensures { result ≡ ok_or (lang_id self.now.items.now item) (Error.MissingLangItem item) }
    {
        self.items.lang(item).ok_or(Error::MissingLangItem(item))
    }

    pub(crate) fn check_pointer_to(&self, id: ItemId) -> Result<(), Error>
        ensures refuses {
            IsSomeAnd ((known_of self.now.items.now self.now.local.now).implementation id) HasNoBody
            → result ≡ Err (Error.PointerToIntrinsic id)
        }
        ensures explains {
            IfErr result (λ error.
              (error ≡ Error.PointerToIntrinsic id)
              × IsSomeAnd
                  ((known_of self.now.items.now self.now.local.now).implementation id)
                  HasNoBody)
        }
    {
        if let Some(item) = self.items.find(id)
            && let ItemKind::Function(signature) = item.kind()
            && matches!(
                signature.implementation(),
                Implementation::Intrinsic(_) | Implementation::SystemCall(_)
            )
        {
            return Err(Error::PointerToIntrinsic(id));
        }
        Ok(())
    }

    pub(crate) fn local_items(&self) -> LocalItems<'a>
        ensures { result.all.now ≡ self.now.local.now }
    {
        LocalItems {
            all: self.local,
            index: self.index,
        }
    }

    pub(crate) fn view(&self) -> View<'a>
        ensures items { result.items.now ≡ self.now.items.now }
        ensures local { result.local.now ≡ self.now.local.now }
    {
        View::new(self.items, self.local).indexed(self.index)
    }

    pub(crate) fn listed(&self, id: ItemId) -> &'a Item
        requires { IsItem self.now.items.now id }
        ensures { find self.now.items.now id ≡ Some result.now }
    {
        self.items.find(id).unwrap()
    }

    pub(crate) fn find(&self, id: ItemId) -> Option<&'a Item>
        ensures { option_copied result ≡ find_item (find self.now.items.now) self.now.local.now id }
    {
        match self.view().find_local(id) {
            Some(item) => Some(item),
            None => self.items.find(id),
        }
    }
}
