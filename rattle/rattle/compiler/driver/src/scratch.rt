// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The passes' buffers, which a thread reuses from one item to the next.

use crate::passes::Claim;
use crate::passes::locations::Printed;
use base::ItemId;
use std::collections::{HashMap, HashSet};
use std::mem::swap;
use std::sync::{Arc, Mutex};
use typeck::{Promoting, Tree};
use types::{Inference, Items, KeptMarks, Tested};

#[derive(Drop)]
pub struct Scratch {
    pub(crate) syntax: syntax::Scratch,
    pub(crate) inference: Inference,
    pub(crate) typeck: typeck::Scratch,
    pub(crate) elaborate: elaborate::Scratch,
    pub(crate) borrowck: borrowck::Scratch,
    pub(crate) lower: lower::Scratch,
    pub(crate) codegen: codegen::Scratch,
    /// The memory of types that were set aside.
    spare_types: Vec<Box<Types>>,

    /// The items that are being lowered for the interpreter.
    pub(crate) loading: HashSet<ItemId>,
    /// The function that is being checked again, with more of its borrows promoted.
    pub(crate) promoting: Option<(ItemId, Promoting)>,
    /// What computing values has loaded and looked up, since this was last cleared.
    pub(crate) evaluation_reads: Vec<ItemId>,
    /// The item of each static that computing has loaded. A value may point to another item's.
    pub(crate) owners: HashMap<ItemId, ItemId>,
    /// The ids of the parts that have been made up, since this was last cleared.
    pub(crate) claims: Vec<Claim>,
    /// Likewise, the locations that have been put in code.
    pub(crate) printed: Vec<Printed>,
    /// The constant that each item's body was seen to wait for, so that its next user needn't check it.
    pub(crate) awaited: HashMap<ItemId, ItemId>,
}

/// What checking a body's types leaves for elaborating it.
#[derive(Drop)]
pub(crate) struct Types {
    pub(crate) inference: Inference,
    pub(crate) tree: Tree,
}

impl Scratch {
    pub(crate) fn promoting_in(&self, id: ItemId) -> Promoting {
        match &self.promoting {
            Some((function, promoting)) if *function == id => promoting.clone(),
            _ => Promoting::least(),
        }
    }

    pub fn new() -> Box<Self> {
        let mut elaborate = elaborate::Scratch::new();
        elaborate.set_marks_names(false);
        Box::new(Scratch {
            syntax: syntax::Scratch::new(),
            inference: Inference::new(),
            typeck: typeck::Scratch::new(),
            elaborate,
            borrowck: borrowck::Scratch::new(),
            lower: lower::Scratch::new(),
            codegen: codegen::Scratch::new(),
            spare_types: Vec::new(),
            loading: HashSet::new(),
            promoting: None,
            evaluation_reads: Vec::new(),
            owners: HashMap::new(),
            claims: Vec::new(),
            awaited: HashMap::new(),
            printed: Vec::new(),
        })
    }

    /// Sets those of the latest body aside.
    pub(crate) fn take_types(&mut self) -> Box<Types>
        ensures {
            (result.inference ≡ self.old.inference)
            × (result.tree ≡ self.old.typeck.tree)
        }
    {
        let mut types = self.spare_types.pop().unwrap_or_else(|| {
            let (inference, tree) = (Inference::new(), Tree::new());
            Box::new(Types { inference, tree })
        });
        self.swap_types(&mut types);
        types
    }

    pub(crate) fn put_back_types(&mut self, mut types: Box<Types>)
        ensures {
            (self.new.inference ≡ types.inference) × (self.new.typeck.tree ≡ types.tree)
        }
    {
        self.swap_types(&mut types);
        self.spare_types.push(types);
    }

    /// A thread has one set of buffers for each item of a stage, so those can't all stay large.
    pub(crate) fn free_large_types(&mut self) {
        let entries = self.typeck.tree().nodes().len();
        if entries.max(self.inference.count() as usize) > self.elaborate.entries_per_spare() {
            self.inference = Inference::new();
            self.typeck.swap_tree(&mut Tree::new());
        }
    }

    fn swap_types(&mut self, other: &mut Types)
        ensures taken {
            (other.new.inference ≡ self.old.inference) × (other.new.tree ≡ self.old.typeck.tree)
        }
        ensures given {
            (self.new.inference ≡ other.old.inference) × (self.new.typeck.tree ≡ other.old.tree)
        }
    {
        swap(&mut self.inference, &mut other.inference);
        self.typeck.swap_tree(&mut other.tree);
    }

    /// Leaves only the passes' buffers.
    pub(crate) fn forget(&mut self) {
        self.loading.clear();
        self.promoting = None;
        self.evaluation_reads.clear();
        self.owners.clear();
        self.claims.clear();
        self.awaited.clear();
        self.printed.clear();
        self.borrowck.forget_items();
    }

    pub fn take_owners(&mut self) -> HashMap<ItemId, ItemId> {
        std::mem::replace(&mut self.owners, HashMap::new())
    }

    /// Those of `evaluation_reads`, from `first` on, that are in the set.
    pub fn reads_among(&self, first: usize, set: &HashSet<ItemId>) -> Vec<ItemId> {
        let mut found = Vec::new();
        for index in first..self.evaluation_reads.len() {
            let read = self.evaluation_reads[index];
            if set.contains(&read) {
                found.push(read);
            }
        }
        found
    }
}

/// Those not in use. There are never more than there are threads. A build's crates share them.
#[derive(Drop)]
pub struct Scratches {
    spare: Arc<Mutex<Vec<Box<Scratch>>>>,
}

impl Scratches {
    pub fn new() -> Self {
        Scratches {
            spare: Arc::new(Mutex::new(Vec::new())),
        }
    }

    pub fn share(&self) -> Self {
        Scratches {
            spare: self.spare.clone(),
        }
    }

    pub fn take(&self) -> Box<Scratch> {
        let spare = self.spare.lock().pop();
        let mut scratch = spare.unwrap_or_else(|| Scratch::new());
        // It may come from another crate.
        scratch.forget();
        scratch
    }

    pub fn take_all(&self) -> Vec<Box<Scratch>> {
        std::mem::replace(&mut *self.spare.lock(), Vec::new())
    }

    pub fn give_back(&self, scratch: Box<Scratch>) {
        self.spare.lock().push(scratch);
    }
}

/// What an earlier step found out by testing a crate's items.
#[derive(Drop)]
pub struct LatestMarks {
    kept: Mutex<Option<KeptMarks>>,
}

impl LatestMarks {
    pub fn new() -> Self {
        LatestMarks {
            kept: Mutex::new(None),
        }
    }

    pub fn new_tested<'a>(&self, items: &'a Items) -> Tested<'a> {
        match &*self.kept.lock() {
            Some(kept) => Tested::resume(items, kept),
            None => Tested::new(items),
        }
    }
}

/// Spares for the marks on items that have passed, so that a thread tests each item once.
#[derive(Drop)]
pub struct SpareTested<'a> {
    items: &'a Items,
    latest: &'a LatestMarks,
    spare: Mutex<Vec<Tested<'a>>>,
}

impl<'a> SpareTested<'a> {
    pub fn new(items: &'a Items, latest: &'a LatestMarks) -> Self {
        SpareTested {
            items,
            latest,
            spare: Mutex::new(Vec::new()),
        }
    }

    pub fn take(&self) -> Tested<'a> {
        let spare = self.spare.lock().pop();
        match spare {
            Some(tested) => tested,
            None => self.latest.new_tested(self.items),
        }
    }

    /// Leaves one thread's marks for the next step.
    pub fn leave_marks(&self) {
        let kept = self.spare.lock().first().and_then(|it| it.keep());
        if kept.is_some() {
            *self.latest.kept.lock() = kept;
        }
    }

    pub fn give_back(&self, tested: Tested<'a>) {
        self.spare.lock().push(tested);
    }

    pub fn take_lazy(&self) -> LazyTested<'a> {
        let tested = self.spare.lock().pop();
        LazyTested {
            items: self.items,
            tested,
        }
    }

    pub fn give_back_lazy(&self, lazy: LazyTested<'a>) {
        let LazyTested { tested, .. } = lazy;
        if let Some(it) = tested {
            self.give_back(it);
        }
    }
}

/// Marks that cost nothing until they are used.
#[derive(Drop)]
pub struct LazyTested<'a> {
    items: &'a Items,
    tested: Option<Tested<'a>>,
}

impl<'a> LazyTested<'a> {
    pub fn new(items: &'a Items) -> Self {
        LazyTested {
            items,
            tested: None,
        }
    }

    pub fn get(&mut self) -> &mut Tested<'a> {
        let tested = match self.tested.take() {
            Some(it) => it,
            None => Tested::new(self.items),
        };
        self.tested.insert(tested)
    }
}
