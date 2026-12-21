// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Makes a table, and the terms that need no evaluating.

ghost { from Rattle.specializer.specs.Internal.Terms.Ids use AreBelow };
ghost { from Rattle.specializer.types use terms-Kind as Kind };

use crate::library::Lent;
use crate::table::Table;
use crate::terms::effort::Meter;
use crate::terms::{Item, Kind, Node, ROOM, TermId, Terms, fields, intern, output};
use base::ItemId;
use layout::Layouts;
use limits::CompilationConfig;
use std::collections::HashMap;

impl<'a> Terms<'a> {
    ghost {
      from Rattle.specializer.specs.Internal.Terms.Steps use
        HasMore, IsLookedUp, IsNode, Leaves, SetsRecord, Steps
    };
    ghost { from Rattle.specializer.specs.Internal.Terms.Ids use IsBare };
    ghost { from Rattle.specializer.specs.Internal.Terms.Table use HasNoCallee, IsTable, value_of };
    ghost { from Rattle.layout.specs.Internal.Memos use Has };
    ghost { from native.List use get_elem? as slice_get };
    ghost { from RattleLanguage.Target use x86_64 };
    ghost { from RattleLanguage.Types use Declarations, a_const };
    ghost { from native.List use get_elem? as get_elem__ };
    ghost { from std.Option use some };

    #[never_panics]
    pub fn new(limits: CompilationConfig) -> Self
        ensures table {
            (declarations : Declarations)
            → declarations.target ≡ x86_64
            → declarations.limits ≡ limits
            → IsTable declarations result
        }
        ensures fresh { HasNoCallee result }
    {
        let nodes = intern::first_nodes();
        let slots = intern::slots_for(&nodes, 4096);
        Terms {
            nodes,
            arguments: Table::with_capacity(2 * ROOM),
            slots,
            pending: Table::new(),
            meter: Meter::new(),
            items: Table::new(),
            item_numbers: HashMap::with_capacity(ROOM / 2),
            recipes: Table::new(),
            variants: Table::new(),
            own: Table::new(),
            aside: Table::new(),
            shapes: fields::Shapes::new(),
            layouts: Layouts::with_capacity(ROOM / 8),
            handles: Table::new(),
            gathered: Table::new(),
            noted: fields::Noted {
                library: Lent::new(limits),
                ids: Vec::new(),
            },
            output: output::Output::new(),
            laid: fields::Found::new(),
        }
    }

    #[never_panics]
    pub(crate) fn borrow(&mut self, id: ItemId, item: &'a layout::Item)
        ensures is { self.new ≡ record self.old { noted = self.new.noted } }
        ensures table {
            (declarations : Declarations)
            → (item.now.id ≡ id) × Has declarations item.now
            → IsTable declarations self.old
            → IsTable declarations self.new
        }
    {
        self.noted.library.add(id, item);
    }

    #[inline]
    #[total]
    pub(crate) fn max_type_depth(&self) -> u32
        ensures {
            (declarations : Declarations)
            → IsTable declarations self.now
            → result ≡ declarations.limits.max_type_depth
        }
    {
        self.noted.library.limits().max_type_depth()
    }

    /// For a term that is proved to be there.
    #[inline(always)]
    #[total]
    pub(crate) fn known(&self, term: TermId) -> Node
        requires { term < length self.now.nodes }
        ensures { slice_get self.now.nodes term ≡ Some result }
    {
        self.nodes.item(term)
    }

    #[inline]
    #[total]
    pub(crate) fn known_argument(&self, term: TermId, index: u32) -> TermId
        requires {
            (node : _) × (slice_get self.now.nodes term ≡ Some node) × (index < node.arguments.len)
        }
        ensures found {
            (node : _) × (slice_get self.now.nodes term ≡ Some node)
            × (slice_get self.now.arguments (node.arguments.start + index) ≡ Some result)
        }
        ensures is_term { result < length self.now.nodes }
    {
        self.arguments.item(self.known(term).arguments.at(index))
    }

    /// For a term that another table names.
    #[inline(always)]
    #[total]
    pub(crate) fn look(&self, term: TermId) -> Node
        requires { term < length self.now.nodes }
        ensures { IsLookedUp self.now term result }
    {
        self.nodes.item(term)
    }

    #[never_panics]
    pub fn item(&mut self, id: ItemId) -> Item
        ensures steps { Steps self.old self.new λ _. get_elem__ self.new.items result ≡ some id }
        ensures leaves { Leaves self.old self.new }
        ensures pending { self.new.pending ≡ self.old.pending }
        ensures meter { self.new.meter ≡ self.old.meter }
        ensures aside { self.new.aside ≡ self.old.aside }
        ensures more { HasMore self.old self.new }
        ensures is_item { result < length self.new.items }
    {
        if let Some(found) = self.item_numbers.get(&id) {
            return *found;
        }
        let item = self.items.push(id);
        self.recipes.push(None);
        self.item_numbers.insert(id, item);
        item
    }

    #[never_panics]
    pub(crate) fn wrap(&mut self, kind: Kind, arguments: &[TermId]) -> TermId
        requires terms { AreBelow arguments.now (length self.old.nodes) }
        requires kind { IsBare kind }
        ensures steps { Steps self.old self.new λ _. IsNode self.new result kind 0 arguments.now }
        ensures leaves { Leaves self.old self.new }
        ensures pending { self.new.pending ≡ self.old.pending }
        ensures meter { self.new.meter ≡ self.old.meter }
        ensures aside { self.new.aside ≡ self.old.aside }
        ensures more { HasMore self.old self.new }
        ensures is_term { result < length self.new.nodes }
    {
        let start = self.pending.len();
        push_all(&mut self.pending, arguments);
        intern::intern(self, kind, 0, start)
    }

    #[never_panics]
    pub(crate) fn add_known_types(&self, out: &mut Vec<ItemId>) {
        out.extend_from_slice(self.noted.ids.as_slice());
        for item in 0..self.items.len() {
            if self.recipes.item(item).is_some_and(|recipe| recipe.is_type) {
                out.push(self.items.item(item));
            }
        }
    }

    /// A function that isn't generic, as an instance.
    #[never_panics]
    pub fn function(&mut self, id: ItemId) -> TermId
        ensures steps {
            Steps self.old self.new λ _.
              (item : ℕ) × (get_elem__ self.new.items item ≡ some id)
              × IsNode self.new result Kind.Function item []
        }
        ensures leaves { Leaves self.old self.new }
        ensures pending { self.new.pending ≡ self.old.pending }
        ensures is_term { result < length self.new.nodes }
    {
        let (item, start) = (self.item(id), self.pending.len());
        intern::intern(self, Kind::Function, item, start)
    }

    #[never_panics]
    pub fn number(&self, term: TermId) -> u64
        requires { term < length self.now.nodes }
        ensures {
            (declarations : Declarations) (number : ℕ)
            → IsTable declarations self.now
            → value_of self.now term ≡ some (a_const number)
            → result ≡ number
        }
    {
        let low = self.known(term);
        if low.arguments.len == 0 {
            return low.payload as u64;
        }
        let high = self.known(self.known_argument(term, 0));
        (high.payload as u64) * 0x1_0000_0000 + low.payload as u64
    }

    /// For an instance, a copy of one, or its shared code.
    #[never_panics]
    pub fn set_record(&mut self, term: TermId, number: u32)
        requires { term < length self.old.nodes }
        ensures sets { term < length self.old.nodes → SetsRecord self.old self.new term number }
        ensures leaves { Leaves self.old self.new }
        ensures pending { self.new.pending ≡ self.old.pending }
    {
        let node = self.nodes.item(term);
        self.nodes.put(
            term,
            Node {
                memo: number,
                ..node
            },
        );
    }
}

#[never_panics]
pub(super) fn push_all(pending: &mut Table<TermId>, terms: &[TermId])
    ensures { pending.new ≡ pending.old ++ terms.now }
{
    for term in terms {
        pending.push(*term);
    }
}
