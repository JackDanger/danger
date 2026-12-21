// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses two paths with one id, whichever pass made them.
//!
//! Each proof step checks the ids that it made. A theorem also carries them to the verdict, which checks
//! all the crates' together. Contracts needn't carry them, since a theorem's step states its crate's
//! contracts again, and mustn't, since they would then change with every body.

use base::{Claim, IdVec, ItemId, ItemPath, Name, NoClaims};
use cli::messages;
use limits::MAX_ID_LOG_WORDS;
use std::collections::BTreeMap;

pub type StoredIds = IdVec<(), Claim>;

/// The parent and the name that an id was made from.
type Origin = (ItemId, IdVec<(), u8>);

#[derive(Drop)]
pub struct Ids {
    origins: BTreeMap<ItemId, Origin>,
}

impl Ids {
    #[never_panics]
    pub fn new() -> Self {
        Ids {
            origins: BTreeMap::new(),
        }
    }

    #[never_panics]
    pub fn add_all(&mut self, claims: Vec<Claim>) -> Result<(), String> {
        let mut refused = None;
        for (id, origin) in claims {
            if self.is_taken(id, &origin) {
                refused = Some((id, origin));
            } else {
                self.origins.insert(id, origin);
            }
        }

        // Only now are all the parents known.
        match &refused {
            Some((id, origin)) => Err(format!("error: {}", self.collision(*id, origin))),
            None => Ok(()),
        }
    }

    /// Adds those that this step has made. It comes last before the step writes anything.
    #[never_panics]
    pub fn with_own(mut self) -> Result<Self, String> {
        self.add_all(base::claims().map_err(unchecked)?)?;
        Ok(self)
    }

    #[never_panics]
    pub fn into_stored(self) -> StoredIds {
        let Ids { origins } = self;
        IdVec::from_vec(origins.into_iter().collect())
    }

    #[never_panics]
    fn is_taken(&self, id: ItemId, origin: &Origin) -> bool {
        match self.origins.get(&id) {
            Some(first) => first.0 != origin.0 || first.1.as_slice() != origin.1.as_slice(),
            None => is_above_crates(id),
        }
    }

    #[never_panics]
    fn collision(&self, id: ItemId, origin: &Origin) -> String {
        let second = self.path_of(origin);
        match self.origins.get(&id) {
            Some(first) => messages::collision(&self.path_of(first), &second),
            None => format!("`{}` has a reserved hash, so rename it", second.as_str()),
        }
    }

    /// A step may have only read a parent's id. Crafted names can also make a cycle of parents.
    #[never_panics]
    fn path_of<'a>(&'a self, mut origin: &'a Origin) -> Name {
        let mut names = vec![name_in(origin)];
        while names.len() <= self.origins.len()
            && let Some(outer) = self.origins.get(&origin.0)
        {
            names.push(name_in(outer));
            origin = outer;
        }
        if !is_above_crates(origin.0) {
            names.push("..");
        }
        names.reverse();
        Name::from_string(names.join("::"))
    }
}

/// Nothing claims the id of the empty path.
#[never_panics]
fn is_above_crates(id: ItemId) -> bool {
    id == ItemPath::new(Vec::new()).id()
}

#[never_panics]
fn name_in(origin: &Origin) -> &str {
    std::str::from_utf8(origin.1.as_slice()).unwrap_or("?")
}

#[never_panics]
fn unchecked(reason: NoClaims) -> String {
    match reason {
        NoClaims::NotStarted => String::from(
            "error: internal error: this step kept no log of its ids",
        ),
        NoClaims::LogIsFull => format!(
            "error: this crate's names take over {MAX_ID_LOG_WORDS} words in the log of ids, so split the crate"
        ),
    }
}
