// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lets a pass read layouts and headers, though it knows nothing of the engine.

ghost { from Rattle.driver.specs.Inputs use IsShared, MayAsk, inputs_of };
ghost { from Rattle.driver.specs.Keys use CanHold };
ghost { from Rattle.driver.specs.Ranks use IsOfAnItem, WaitsUpTo };
ghost { from Rattle.engine.specs.Inputs use AreInputs };
ghost { from Rattle.engine.specs.Reader use Extends };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfErr };

use crate::checked::Checked;
use crate::query::{Db, Key, Read, Value, read};
use base::ItemId;
use codegen::{Context, Header};
use layout::{Items, Missing};
use limits::CompilationConfig;
use mir::PackedFunction;

/// The engine sees none of its reads until they are passed to [`record_reads`].
#[derive(Drop)]
pub struct Lookup<'r, 'a> {
    db: &'r Db<'a>,
    limits: CompilationConfig,
    /// The batch that is being compiled, if one is.
    batch: Option<&'a Checked>,

    /// Each key that was asked for, in order. Only the last may be unbuilt.
    keys: Vec<Key>,
    is_stuck: bool,
    ghost are_of_items: { All IsOfAnItem keys },
}

impl<'r, 'a> Lookup<'r, 'a> {
    pub fn new(db: &'r Db<'a>, limits: CompilationConfig, batch: Option<&'a Checked>) -> Self {
        Lookup {
            db,
            limits,
            batch,
            keys: Vec::new(),
            is_stuck: false,
        }
    }

    pub fn into_keys(self) -> Vec<Key>
        ensures { All IsOfAnItem result }
    {
        let Lookup { keys, .. } = self;
        keys
    }

    #[total]
    fn read(&mut self, key: Key) -> Option<&'a Value>
        requires { IsOfAnItem key }
        ensures { IfSome result (λ value. CanHold key value.now) }
    {
        if self.is_stuck {
            return None;
        }
        self.keys.push(key);
        let value = self.db.peek(key);
        self.is_stuck = value.is_none();
        value
    }
}

impl<'a> Items<'a> for Lookup<'_, 'a> {
    #[total]
    fn get(&mut self, id: ItemId) -> Option<&'a layout::Item> {
        self.read(Key::Layout(id))?.layout()
    }

    #[total]
    fn limits(&self) -> CompilationConfig {
        self.limits
    }
}

impl<'a> Context<'a> for Lookup<'_, 'a> {
    fn header(&mut self, id: ItemId) -> Result<&'a Header, Missing> {
        match self.read(Key::Header(id)) {
            Some(value) => value.header().ok_or(Missing(id)),
            None => Err(Missing(id)),
        }
    }

    fn own_header(&self, id: ItemId) -> Option<&'a PackedFunction> {
        self.batch?.header(id)
    }
}

/// Tells the engine what a pass read. If that includes an unbuilt key, the query starts over.
pub fn record_reads(db: &mut Db<'_>, keys: &[Key]) -> Read<()>
    requires items { All IsOfAnItem keys.now }
    requires shared { AreInputs (inputs_of db.old) IsShared }
    ensures reader { Extends db.old db.new }
    ensures waits { WaitsUpTo 4 result }
    ensures next { IfErr result (MayAsk (inputs_of db.old)) }
{
    'read: for key in keys {
        read(db, *key)?;
    }
    Ok(())
}
