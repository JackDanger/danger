// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Testing each item when a check first reaches it.

ghost { from Rattle.types.specs.Internal.Library use MarksLibrary, MarksLibraryIf };
ghost { from Rattle.types.specs.Internal.Marking use HasRoom };
ghost { from Rattle.types.specs.Checks.Kinds use IsScope };
ghost { from Rattle.types.specs.Layout.Lookup use item_at };
ghost { from Rattle.types.specs.Checks.Reachable use AreShared, HasLibrary, IsGood, or_local };
ghost {
  from Rattle.types.specs.Checks.Tested use AreTested, NamesSeen, StayMarked, is_marked, is_seen
};
ghost { from Rattle.types.specs.Views use world_of };
ghost { from RattleLemmas.Options use IfSome, IsSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Tests use IsTrue };

use super::kept::KeptMarks;
use super::local_index::LocalIndex;
use super::search::Search;
use super::view::{View, id_in};
use crate::{Generics, Item, Items, LangItem, Table, Ty};
use base::{ItemId, Snapshot};
use std::sync::Arc;

/// A crate's items, with a mark on each that has passed along with all that it leads to.
#[derive(Drop)]
pub struct Tested<'a> {
    items: &'a Items,
    search: Search<'a>,
    has_library: bool,
    ghost has_room: { HasRoom items.now search },
    ghost are_tested: { AreTested items.now search.marks },
    ghost library: { MarksLibraryIf has_library items.now search.marks },
}

impl<'a> Tested<'a> {
    ghost { from Rattle.types.specs.Internal.LocalIndex use IsIndexOf };
    ghost { from Rattle.types.specs.Internal.Marks use marks_of };

    pub fn new(items: &'a Items) -> Self
        ensures { result.items.now ≡ items.now }
    {
        Tested {
            items,
            search: Search::new(items),
            has_library: false,
        }
    }

    /// It starts from those marks, if the items haven't changed since.
    pub fn resume(items: &'a Items, kept: &KeptMarks) -> Self
        ensures { result.items.now ≡ items.now }
    {
        match items.stamp() {
            Some(stamp) if Arc::ptr_eq(stamp, &kept.stamp) => Tested {
                items,
                search: Search::with_marks(items, &kept.marks),
                has_library: kept.has_library,
            },
            _ => Tested::new(items),
        }
    }

    pub fn keep(&self) -> Option<KeptMarks> {
        Some(KeptMarks {
            stamp: self.items.stamp()?.clone(),
            marks: self.search.copy_marks(),
            has_library: self.has_library,
        })
    }

    #[inline]
    pub fn items(&self) -> &'a Items
        ensures same { result.now ≡ self.now.items.now }
        ensures tested { AreTested result.now (marks_of self.now) }
    {
        self.items
    }

    /// It finds sooner what was tested last.
    #[inline]
    pub fn view<'b>(&'b self, local: &'b [Item]) -> View<'b>
        ensures items { result.items.now ≡ self.now.items.now }
        ensures local { result.local.now ≡ local.now }
    {
        self.search.view(self.items, local)
    }

    pub fn marks(&self) -> Snapshot<Vec<bool>>
        ensures { result.value ≡ marks_of self.now }
    {
        self.search.marks()
    }

    /// Whether there is such an item, and it passes with all that it leads to. The answer doesn't
    /// depend on earlier calls.
    pub fn reach(&mut self, id: ItemId) -> bool
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures marked {
            IsTrue result → IsTrue (is_marked self.old.items.now (marks_of self.new) id)
        }
        ensures found { IsTrue result → IsSome (item_at self.old.items.now id) }
        ensures complete {
            (good : _) → IsGood self.old.items.now good → IsTrue (good id) → IsTrue result
        }
    {
        self.search.reach(self.items, id)
    }

    /// The same, but it may also be one of a function's own items, which this doesn't test.
    #[inline]
    pub fn see(&mut self, local: &[Item], id: ItemId) -> bool
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures seen {
            IsTrue result → IsTrue (is_seen self.old.items.now (marks_of self.new) local.now id)
        }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → IsTrue (or_local good local.now id)
            → IsTrue result
        }
        ensures found { IsTrue result → IsSome (world_of self.old.items.now local.now id) }
    {
        self.see_indexed(local, LocalIndex::none(), id)
    }

    /// The same, but it finds those by the index.
    #[inline]
    pub fn see_indexed(&mut self, local: &[Item], by_id: LocalIndex<'_>, id: ItemId) -> bool
        requires { IsIndexOf by_id local.now }
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures seen {
            IsTrue result → IsTrue (is_seen self.old.items.now (marks_of self.new) local.now id)
        }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → IsTrue (or_local good local.now id)
            → IsTrue result
        }
        ensures found { IsTrue result → IsSome (world_of self.old.items.now local.now id) }
    {
        self.search.recalls_mark(self.items, id)
            || View::new(self.items, local)
                .indexed(by_id)
                .find_local(id)
                .is_some()
            || self.reach(id)
    }

    pub fn reach_table(&mut self, local: &[Item], table: &Table) -> bool
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures seen {
            IsTrue result
            → NamesSeen (is_seen self.old.items.now (marks_of self.new) local.now) table.now
        }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → NamesSeen (or_local good local.now) table.now
            → IsTrue result
        }
    {
        for index in 0..table.len() {
            if !self.see_any(local, id_in(table.head_at(Ty::from_index(index)))) {
                return false;
            }
        }
        true
    }

    /// The same, along with the test of the table itself, which looks up the same items.
    pub fn reach_scope<'b>(
        &mut self,
        local: &'b [Item],
        by_id: LocalIndex<'b>,
        table: &Table,
        generics: &Generics,
    ) -> bool
    where
        'a: 'b,
        requires { IsIndexOf by_id local.now }
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures seen {
            IsTrue result
            → NamesSeen (is_seen self.old.items.now (marks_of self.new) local.now) table.now
        }
        ensures scope {
            IsTrue result → IsScope (world_of self.old.items.now local.now) table.now generics.now
        }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → AreShared self.old.items.now good local.now
            → NamesSeen (or_local good local.now) table.now
            → IsScope (world_of self.old.items.now local.now) table.now generics.now
            → IsTrue result
        }
    {
        self.search
            .reach_scope(self.items, local, by_id, table, generics)
    }

    /// What lowering calls by name. Only the first success costs anything.
    #[inline]
    pub fn reach_library(&mut self) -> bool
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures marked { IsTrue result → MarksLibrary self.old.items.now (marks_of self.new) }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → HasLibrary self.old.items.now good
            → IsTrue result
        }
    {
        if !self.has_library && self.test_library() {
            self.has_library = true;
        }
        self.has_library
    }

    fn test_library(&mut self) -> bool
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures marked { IsTrue result → MarksLibrary self.old.items.now (marks_of self.new) }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → HasLibrary self.old.items.now good
            → IsTrue result
        }
    {
        let items = self.items;
        let impls = View::new(items, &[]).drop_impls();
        if !self.reach_any(items.lang(LangItem::Drop)) {
            return false;
        }
        if !self.reach_any(items.lang(LangItem::Future)) {
            return false;
        }
        self.reach_present(&impls)
    }

    fn reach_any(&mut self, id: Option<ItemId>) -> bool
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures marked {
            IsTrue result
            → IfSome id λ it. IsTrue (is_marked self.old.items.now (marks_of self.new) it)
        }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → IfSome id (λ it. IsTrue (good it))
            → IsTrue result
        }
    {
        match id {
            Some(id) => self.reach(id),
            None => true,
        }
    }

    fn reach_present(&mut self, ids: &[ItemId]) -> bool
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures marked {
            IsTrue result
            → All
                (λ id.
                  IsSome (item_at self.old.items.now id)
                  → IsTrue (is_marked self.old.items.now (marks_of self.new) id))
                ids.now
        }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → All (λ id. IsSome (item_at self.old.items.now id) → IsTrue (good id)) ids.now
            → IsTrue result
        }
    {
        for &id in ids {
            if self.items.find(id).is_some() && !self.reach(id) {
                return false;
            }
        }
        true
    }

    #[inline]
    fn see_any(&mut self, local: &[Item], id: Option<ItemId>) -> bool
        ensures items { self.new.items.now ≡ self.old.items.now }
        ensures kept { StayMarked self.old.items.now (marks_of self.old) (marks_of self.new) }
        ensures seen {
            IsTrue result
            → IfSome id λ it. IsTrue (is_seen self.old.items.now (marks_of self.new) local.now it)
        }
        ensures complete {
            (good : _)
            → IsGood self.old.items.now good
            → IfSome id (λ it. IsTrue (or_local good local.now it))
            → IsTrue result
        }
    {
        match id {
            Some(id) => self.see(local, id),
            None => true,
        }
    }
}
