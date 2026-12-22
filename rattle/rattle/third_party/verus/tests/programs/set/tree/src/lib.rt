// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//! A search tree, which other crates see as a set.

use core::marker::Model;
use core::mem;

#[derive(Drop)]
pub struct Tree {
    key: u8,
    left: Option<Box<Tree>>,
    right: Option<Box<Tree>>,
    ghost smaller: { (k : ℕ) → (specs.keys left).has k ≡ true → k < key },
    ghost larger: { (k : ℕ) → (specs.keys right).has k ≡ true → key < k },
}

impl Model for Tree {
    ghost Value = { specs.Set };
    ghost Tree = { λ key left right. specs.joined key (specs.keys left) (specs.keys right) };
    ghost any = { specs.empty };
}

impl Tree {
    #[total]
    pub fn new(key: u8) -> Tree
        ensures { specs.Adds key specs.empty result }
    {
        Tree { key, left: None, right: None }
    }

    #[total]
    pub fn insert(&mut self, key: u8)
        ensures { specs.Adds key self.old self.new }
    {
        if key < self.key {
            return insert_below(&mut self.left, key);
        }
        if self.key < key {
            return insert_below(&mut self.right, key);
        }
    }

    /// It looks on only one side, so it is right only because of the invariant.
    #[total]
    pub fn contains(&self, key: u8) -> bool
        ensures { result ≡ self.now.has key }
    {
        if key < self.key {
            return is_below(&self.left, key);
        }
        if self.key < key {
            return is_below(&self.right, key);
        }
        true
    }
}

#[total]
fn insert_below(side: &mut Option<Box<Tree>>, key: u8)
    ensures { specs.Adds key (specs.keys side.old) (specs.keys side.new) }
{
    match side {
        Some(tree) => return tree.insert(key),
        // Assigning would drop the old value, and a tree's drop isn't proved to end.
        None => mem::forget(mem::replace(side, Some(Box::new(Tree::new(key))))),
    }
}

#[total]
fn is_below(side: &Option<Box<Tree>>, key: u8) -> bool
    ensures { result ≡ (specs.keys side.now).has key }
{
    match side {
        Some(tree) => return tree.contains(key),
        None => false,
    }
}
