// Modified by Anthropic, 2026-12-14

ghost { from Rattle.types.specs.Fits use HasVariants };
ghost { from Rattle.types.specs.Ranges use HasAll };
ghost { from Rattle.types.specs.Table use Has };
ghost { from RattleLemmas.Options use IfSome };

use crate::inferred::field_types;
use base::ItemId;
use stack::Stack;
use std::collections::{HashMap, HashSet};
use types::{Definition, Head, Item, ItemKind, Items, Table, Ty};

/// Returns the types that contain themselves.
///
/// This sees only public fields of other crates' types, so layout has to catch the rest.
pub(crate) fn find_endless(items: &Items, types: &[ItemId]) -> HashSet<ItemId> {
    search_all(items, types, usize::MAX)
}

/// For some of a crate's types. The rest aren't in order, so it also says yes if they nest deeply.
pub(crate) fn may_be_endless(items: &Items, types: &[ItemId]) -> bool {
    !search_all(items, types, limits::MAX_SHARED_SEARCH_DEPTH).is_empty()
}

fn search_all(items: &Items, types: &[ItemId], max_depth: usize) -> HashSet<ItemId> {
    let mut search = Search {
        items,
        max_depth,
        inline_parameters: HashMap::new(),
        waiting: Stack::new(),
        endless: HashSet::new(),
    };
    for &id in types {
        search.run(id);
    }
    let Search { endless, .. } = search;
    endless
}

#[derive(Drop)]
struct Search<'a> {
    items: &'a Items,
    max_depth: usize,
    /// The parameters that each type holds without a pointer in between, or `None` if it is open.
    inline_parameters: HashMap<ItemId, Option<Vec<u32>>>,
    waiting: Stack<Waiting<'a>>,
    endless: HashSet<ItemId>,
}

/// A type whose fields are being searched.
#[derive(Drop)]
struct Open {
    id: ItemId,
    /// How many types are open, with this one.
    depth: usize,
    parameters: Vec<u32>,
}

#[derive(Drop)]
enum Waiting<'a> {
    Type(Inline<'a>),
    /// A use of the innermost open type, and the open type that holds it.
    Arguments(Inline<'a>, Open),
}

/// A type that an open type holds with no pointer between.
#[derive(Clone, Copy)]
struct Inline<'a> {
    table: &'a Table,
    ty: Ty,
    ghost has: { Has table.now ty },
}

impl<'a> Search<'a> {
    fn run(&mut self, id: ItemId) {
        let Some((mut innermost, item, definition)) = self.open(id, 0) else {
            return;
        };

        self.visit_all(item.own_table(), &field_types(definition));
        while let Some(waiting) = self.waiting.pop() {
            match waiting {
                Waiting::Type(inline) => self.visit(inline, &mut innermost),
                Waiting::Arguments(inline, outer) => {
                    let named = self.close(std::mem::replace(&mut innermost, outer));
                    self.visit_arguments(inline, named);
                }
            }
        }
        self.close(innermost);
    }

    /// Gives the type if its fields have to be visited. It is inside `outer` open types.
    fn open(&mut self, id: ItemId, outer: usize) -> Option<(Open, &'a Item, &'a Definition)>
        ensures { IfSome result (λ it. HasVariants it.1.now.table it.2.now.variants) }
    {
        let known = self.inline_parameters.get(&id).map(|it| it.is_some());
        if known == Some(true) {
            return None;
        }
        if outer >= self.max_depth || known.is_some() {
            self.endless.insert(id);
            return None;
        }

        // Only a damaged interface can lack one here, and closing the items reports that.
        let item = self.items.find(id)?;
        let (ItemKind::Type(definition), _table) = (item.kind(), item.own_table()) else {
            return None;
        };
        self.inline_parameters.insert(id, None);
        let opened = Open {
            id,
            depth: outer + 1,
            parameters: Vec::new(),
        };
        Some((opened, item, definition))
    }

    fn close(&mut self, finished: Open) -> ItemId {
        let Open { id, parameters, .. } = finished;
        self.inline_parameters.insert(id, Some(parameters));
        id
    }

    fn visit(&mut self, inline: Inline<'a>, innermost: &mut Open) {
        match inline.table.head_at(inline.ty) {
            Head::Parameter(index) if !innermost.parameters.contains(&index) => {
                innermost.parameters.push(index);
            }
            Head::Named(id) => match self.open(id, innermost.depth) {
                Some((opened, item, definition)) => {
                    let outer = std::mem::replace(innermost, opened);
                    self.waiting.push(Waiting::Arguments(inline, outer));
                    self.visit_all(item.own_table(), &field_types(definition));
                }
                None => self.visit_arguments(inline, id),
            },
            Head::Array | Head::Tuple | Head::MaybeUninit => {
                self.visit_all(inline.table, inline.table.children_at(inline.ty))
            }
            _ => {}
        }
    }

    /// A type that isn't finished holds none of them.
    fn visit_arguments(&mut self, inline: Inline<'a>, named: ItemId) {
        let (table, arguments) = (inline.table, inline.table.children_at(inline.ty));
        if let Some(Some(parameters)) = self.inline_parameters.get(&named) {
            for index in (0..arguments.len()).rev() {
                if parameters.contains(&(index as u32)) {
                    let ty = arguments[index];
                    self.waiting.push(Waiting::Type(Inline { table, ty }));
                }
            }
        }
    }

    fn visit_all(&mut self, table: &'a Table, types: &[Ty])
        requires { HasAll table.now types.now }
    {
        for index in (0..types.len()).rev() {
            let ty = types[index];
            self.waiting.push(Waiting::Type(Inline { table, ty }));
        }
    }
}
