// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lends a library's declarations as they are needed, and lists them.

ghost { from Rattle.specializer.specs.Library use IsItemFor };
ghost { from Rattle.specializer.specs.Shelves use item_in };
ghost { from RattleUsable.Conditions use Each };

use crate::library::{Declared, Defined, Library};
use crate::table::Table;
use crate::terms::{Item, Terms};
use base::ItemId;
use limits::CompilationConfig;
use mir::{Declaration, Element, Generics, PackedFunction, Term};

/// What has been compiled rests on the declarations in `lent` only.
#[derive(Drop)]
pub struct Lender<'l, 's, 'a> {
    library: &'l Library<'s, 'a>,
    lent: Vec<(ItemId, &'s layout::Item)>,
    named: Vec<ItemId>,
    ghost are_plain: { Each (λ entry. IsItemFor entry.0 entry.1.now) lent },
    ghost are_first: { Each (λ entry. item_in library.now entry.0 ≡ Some entry.1.now) lent },
}

impl<'l, 's, 'a> Lender<'l, 's, 'a> {
    ghost { from Rattle.specializer.specs.Valid.Lender use IsValidLender };
    ghost { from Rattle.layout.specs.Internal.Memos use Has };
    ghost { from Rattle.mir.specs.Items use function_of };
    ghost { from Rattle.resume.specs.Running use RunsAs };
    ghost { from Rattle.specializer.specs.Lending use HasLent, IsLender, LendsMore, OnlyBorrows };
    ghost { from Rattle.specializer.specs.Library use IsLibrary };
    ghost { from RattleLemmas.Options use IfSome };
    ghost { from RattleLanguage.Types use Declarations };

    #[never_panics]
    pub fn new(library: &'l Library<'s, 'a>) -> Self
        ensures is_lender { IsLibrary library.now → IsLender result }
        ensures is_new { (result.library.now ≡ library.now) × (result.lent ≡ []) }
    {
        Lender {
            library,
            lent: Vec::with_capacity(64),
            named: Vec::with_capacity(64),
        }
    }

    #[total]
    pub fn lent(&self) -> &[(ItemId, &'s layout::Item)]
        ensures { result.now ≡ self.now.lent }
    {
        self.lent.as_slice()
    }

    #[total]
    pub fn lend(&mut self, id: ItemId) -> Option<&'s layout::Item>
        ensures more { LendsMore self.old self.new }
        ensures item {
            (declarations : Declarations)
            → HasLent self.new declarations
            → IfSome result λ it. (it.now.id ≡ id) × Has declarations it.now
        }
    {
        let item = self.library.item(id)?;
        self.lent.push((id, item));
        Some(item)
    }

    #[never_panics]
    pub(crate) fn function(&self, id: ItemId) -> Option<Defined<'a>> {
        self.library.function(id)
    }

    #[never_panics]
    pub(crate) fn declaration(&self, id: ItemId) -> Option<Declared<'a>> {
        self.library.declaration(id)
    }

    /// A function as it was written, and in the form to decode.
    #[never_panics]
    pub(crate) fn forms(
        &self,
        id: ItemId,
        body: &'s PackedFunction,
    ) -> (&'s PackedFunction, &'s PackedFunction)
        ensures { RunsAs (function_of result.1.now) (function_of result.0.now) }
    {
        match self.library.coroutine(id) {
            Some(coroutine) => coroutine.forms(),
            None => (body, body),
        }
    }

    #[never_panics]
    pub(crate) fn is_own(&self, id: ItemId) -> bool {
        self.library.is_own(id)
    }

    /// Lends the types and impls among the items from `first` on, and those that they name in turn.
    #[never_panics]
    pub(crate) fn lend_items(&mut self, terms: &mut Terms<'s>, first: Item)
        ensures more { LendsMore self.old self.new }
        ensures valid { IsValidLender self.new }
        ensures borrows { OnlyBorrows terms.old terms.new self.new }
    {
        note_items(&mut self.named, &terms.items, first);
        while let Some(id) = self.named.pop() {
            self.lend_item(terms, id);
        }
    }

    #[never_panics]
    fn lend_item(&mut self, terms: &mut Terms<'s>, id: ItemId)
        ensures more { LendsMore self.old self.new }
        ensures borrows { OnlyBorrows terms.old terms.new self.new }
    {
        if terms.noted.library.item(id).is_some() {
            return;
        }
        let Some(item) = self.lend(id) else {
            return;
        };
        terms.borrow(id, item);
        note_declared(&mut self.named, item);
    }
}

impl<'l, 's, 'a> layout::Items<'s> for Lender<'l, 's, 'a> {
    ghost { from Rattle.specializer.specs.Lending use lender_source };

    ghost source = { lender_source };

    #[total]
    fn get(&mut self, id: ItemId) -> Option<&'s layout::Item> {
        self.lend(id)
    }

    #[total]
    fn limits(&self) -> CompilationConfig {
        self.library.limits()
    }
}

#[never_panics]
fn note_items(named: &mut Vec<ItemId>, items: &Table<ItemId>, first: Item) {
    for item in first..items.len() {
        named.push(items.item(item));
    }
}

#[never_panics]
fn note_declared(named: &mut Vec<ItemId>, item: &layout::Item) {
    match item.declaration() {
        Declaration::Type(it) => note_named(named, &it.generics),
        Declaration::Impl(it) => note_named(named, &it.generics),
        _ => {}
    }
}

#[never_panics]
fn note_named(named: &mut Vec<ItemId>, generics: &Generics<'_>) {
    for term in generics.terms.copy() {
        match term {
            Term::Named(id, _) | Term::Impl(id, _) => named.push(id),
            _ => {}
        }
    }
}
