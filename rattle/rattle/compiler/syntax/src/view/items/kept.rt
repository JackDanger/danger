// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An item that shares its file.

ghost { from Rattle.syntax.specs.Ast use Sort };
ghost { from Rattle.syntax.specs.Internal.Kept use IsItemAt };
ghost { from Rattle.syntax.specs.Internal.Meaning use child };
ghost { from Rattle.syntax.specs.Internal.Roles use has_part };
ghost {
  from Rattle.syntax.specs.Internal.Subtree use
    ArePlaced, IsPlaced, Plays, children_of, subtrees, tree_at
};
ghost { from Rattle.syntax.specs.Internal.Tree use Role };
ghost { from Rattle.syntax.specs.Parsing use HasItem };
ghost { from Rattle.syntax.specs.Views use file_in };
ghost { from RattleLemmas.Options use IfSome, IsSome };

use crate::form::Form;
use crate::view::items::Item;
use crate::view::{File, List, ParsedFile, Subtree};
use std::sync::Arc;

/// An item with the file that it is written in, so that it can be kept between builds.
#[derive(Drop)]
pub struct KeptItem {
    file: Arc<ParsedFile>,
    index: usize,
    ghost is_sound: { IsItemAt (file).file.tree index },
}

impl KeptItem {
    pub fn first(file: Arc<ParsedFile>) -> KeptItem
        requires { HasItem (file_in (file)) }
    {
        let index = item_at(top_items(file.file()), 0).unwrap().node.index;
        KeptItem { file, index }
    }

    pub fn borrowed(&self) -> ItemIn<'_> {
        ItemIn {
            file: &self.file,
            index: self.index,
        }
    }

    pub fn file(&self) -> &Arc<ParsedFile> {
        &self.file
    }

    pub fn item(&self) -> Item<'_> {
        Item {
            node: Subtree {
                tree: &self.file.file().tree,
                index: self.index,
            },
        }
    }
}

impl Clone for KeptItem {
    fn clone(&self) -> Self {
        KeptItem {
            file: self.file.clone(),
            index: self.index,
        }
    }
}

/// The same, with its file borrowed.
#[derive(Clone, Copy)]
pub struct ItemIn<'a> {
    file: &'a Arc<ParsedFile>,
    index: usize,
    ghost is_sound: { IsItemAt (file.now).file.tree index },
}

impl<'a> ItemIn<'a> {
    /// Those at the top of a file.
    pub fn all(file: &'a Arc<ParsedFile>) -> Vec<ItemIn<'a>> {
        each_in(file, top_items(file.file()))
    }

    /// Those directly inside a module, a trait, an impl or a block of imports.
    pub fn members(&self) -> Vec<ItemIn<'a>> {
        let Some(items) = inner_items(self.item()) else {
            return Vec::new();
        };
        each_in(self.file, items)
    }

    pub fn item(&self) -> Item<'a>
        ensures { result.node.tree.now ≡ (self.now.file.now).file.tree }
    {
        Item {
            node: Subtree {
                tree: &self.file.file().tree,
                index: self.index,
            },
        }
    }

    pub fn keep(&self) -> KeptItem {
        KeptItem {
            file: self.file.clone(),
            index: self.index,
        }
    }
}

fn each_in<'a>(file: &'a Arc<ParsedFile>, items: List<'a, Item<'a>>) -> Vec<ItemIn<'a>>
    requires { items.first.tree.now ≡ (file.now).file.tree }
{
    let mut all = Vec::with_capacity(items.len);
    for place in 0..items.len {
        all.push(one_in(file, item_at(items, place).unwrap()));
    }
    all
}

fn one_in<'a>(file: &'a Arc<ParsedFile>, item: Item<'a>) -> ItemIn<'a>
    requires { item.node.tree.now ≡ (file.now).file.tree }
{
    ItemIn {
        file,
        index: item.node.index,
    }
}

fn item_at<'a>(items: List<'a, Item<'a>>, place: usize) -> Option<Item<'a>>
    ensures tree { IfSome result λ it. it.node.tree.now ≡ items.first.tree.now }
    ensures found { place < items.len → IsSome result }
{
    if place < items.len {
        Some(Item {
            node: items.first.sibling(place),
        })
    } else {
        None
    }
}

fn top_items<'a>(file: &'a File<'static>) -> List<'a, Item<'a>>
    ensures tree { result.first.tree.now ≡ file.now.tree }
    ensures some { HasItem file.now → 0 < result.len }
{
    items_under(Subtree {
        tree: &file.tree,
        index: file.tree.nodes.len() - 1,
    })
}

/// Those that are written directly inside it.
fn inner_items<'a>(item: Item<'a>) -> Option<List<'a, Item<'a>>>
    ensures { IfSome result λ it. it.first.tree.now ≡ item.node.tree.now }
{
    let node = declaration(item);
    match node.form() {
        Form::Trait => Some(items_in(node, 4)),
        Form::Impl => Some(items_in(node, 6)),
        Form::Extern => Some(items_in(node, 1)),
        Form::Module => any_items_in(node, 1),
        _ => None,
    }
}

fn declaration<'a>(item: Item<'a>) -> Subtree<'a>
    ensures role { Plays result (Role.of Sort.declaration) }
    ensures tree { result.tree.now ≡ item.node.tree.now }
{
    let node = item.node();
    if node.has_form(Form::Item) {
        child(node, 7)
    } else {
        node
    }
}

fn items_in<'a>(node: Subtree<'a>, index: usize) -> List<'a, Item<'a>>
    requires placed { IsPlaced node }
    requires part { has_part (children_of node) index (Role.list (Role.of Sort.item)) ≡ true }
    ensures { result.first.tree.now ≡ node.tree.now }
{
    items_under(child(node, index))
}

fn any_items_in<'a>(node: Subtree<'a>, index: usize) -> Option<List<'a, Item<'a>>>
    requires placed { IsPlaced node }
    requires part {
        has_part (children_of node) index (Role.option (Role.list (Role.of Sort.item))) ≡ true
    }
    ensures { IfSome result λ it. it.first.tree.now ≡ node.tree.now }
{
    let list = child(node, index);
    if list.has_form(Form::Absent) {
        None
    } else {
        Some(items_under(list))
    }
}

fn items_under<'a>(node: Subtree<'a>) -> List<'a, Item<'a>>
    requires { Plays node (Role.list (Role.of Sort.item)) }
    ensures tree { result.first.tree.now ≡ node.tree.now }
    ensures count { result.len ≡ length (children_of node) }
{
    let (first, len) = children(node);
    List {
        first,
        len,
        element: None,
    }
}

fn child<'a>(node: Subtree<'a>, index: usize) -> Subtree<'a>
    requires { IsPlaced node × (index < length (children_of node)) }
    ensures node { (tree_at result ≡ child (children_of node) index) × IsPlaced result }
    ensures tree { result.tree.now ≡ node.tree.now }
{
    children(node).0.sibling(index)
}

/// The first, and how many there are.
fn children<'a>(node: Subtree<'a>) -> (Subtree<'a>, usize)
    requires { IsPlaced node }
    ensures nodes { children_of node ≡ subtrees result.0 result.1 }
    ensures placed { ArePlaced result.0 result.1 }
    ensures count { result.1 ≡ length (children_of node) }
    ensures tree { result.0.tree.now ≡ node.tree.now }
{
    let packed = node.node();
    let first = Subtree {
        tree: node.tree,
        index: packed.first_child,
    };
    (first, packed.child_count)
}
