// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Builds keys, and reads their values. Each read is proved to follow its build.

ghost { from Rattle.driver.specs.Inputs use HasBatch, IsShared, MayAsk };
ghost { from Rattle.driver.specs.Keys use HasKind, kind_in };
ghost { from Rattle.driver.specs.Ranks use IsOfAnItem, StartsAtAnItem };
ghost { from Rattle.engine.specs.Inputs use AreInputs };
ghost { from Rattle.engine.specs.Table use HasKey };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::back::foreign::ForeignHeaders;
use crate::back::{Compiled, MadeUp, series};
use crate::checked::Checked;
use crate::error::{Error, Failure};
use crate::outputs::{Errors, errors_of, ill_formed};
use crate::query::Value;
use crate::{Key, Session};
use base::ItemId;
use pool::Pool;
use std::sync::Arc;

pub fn mir(
    session: &mut Session,
    batches: &[ItemId],
    pool: &Pool,
) -> Result<Vec<Arc<Checked>>, Errors>
    requires { All (HasBatch session.old.engine.inputs) batches.now }
    ensures inputs { session.new.engine.inputs ≡ session.old.engine.inputs }
    ensures each { IfOk result λ it. length it ≡ length batches.now }
{
    build(session, &keys_of(Layer::Text, batches), pool)?;
    let keys = keys_of(Layer::Mir, batches);
    build(session, &keys, pool)?;

    let mut all = Vec::with_capacity(keys.len());
    for key in &keys {
        all.push(session.get(*key).mir().clone());
    }
    Ok(all)
}

/// Builds the same keys as [`mir`].
pub fn foreign_callees(
    session: &mut Session,
    batches: &[ItemId],
    pool: &Pool,
) -> Result<ForeignHeaders, Errors>
    requires { All (HasBatch session.old.engine.inputs) batches.now }
    ensures { session.new.engine.inputs ≡ session.old.engine.inputs }
{
    build(session, &keys_of(Layer::Text, batches), pool)?;
    match session.try_build_callers(&keys_of(Layer::Mir, batches), pool) {
        Ok(foreign) => Ok(foreign),
        Err(cycle) => Err(infinite_type(session, cycle.keys())),
    }
}

pub fn mentions(
    session: &mut Session,
    batches: &[ItemId],
    pool: &Pool,
) -> Result<Vec<ItemId>, Errors>
    requires { All (HasBatch session.old.engine.inputs) batches.now }
    ensures { session.new.engine.inputs ≡ session.old.engine.inputs }
{
    let keys = keys_of(Layer::Mentions, batches);
    build(session, &keys, pool)?;

    let mut all = Vec::new();
    for key in &keys {
        all.extend_from_slice(session.get(*key).ids());
    }
    Ok(all)
}

pub fn code(
    session: &mut Session,
    batches: &[ItemId],
    pool: &Pool,
) -> Result<Vec<Arc<Compiled>>, Errors>
    requires { All (HasBatch session.old.engine.inputs) batches.now }
    ensures { IfOk result λ it. length it ≡ length batches.now }
{
    let keys = keys_of(Layer::Code, batches);
    build(session, &keys, pool)?;

    let mut all = Vec::with_capacity(keys.len());
    for key in &keys {
        all.push(session.get(*key).code().clone());
    }
    Ok(all)
}

/// The same, for these batches' MIR.
pub fn code_of(
    session: &mut Session,
    batches: &[ItemId],
    checked: &[Arc<Checked>],
    pool: &Pool,
) -> Result<Vec<Arc<Compiled>>, Errors>
    requires { All (HasBatch session.old.engine.inputs) batches.now }
{
    match series::code(session, checked, pool) {
        Some(all) => Ok(all),
        None => code(session, batches, pool),
    }
}

pub fn made_up(session: &mut Session, pool: &Pool) -> Result<Arc<MadeUp>, Errors>
    ensures { session.new.engine.inputs ≡ session.old.engine.inputs }
{
    build_one(session, Key::MadeUp, pool)?;
    Ok(session.get(Key::MadeUp).made_up().clone())
}

/// Only layouts read each other, so a cycle is a type that contains itself.
pub fn build(session: &mut Session, keys: &[Key], pool: &Pool) -> Result<(), Errors>
    requires { All (MayAsk session.old.engine.inputs) keys.now }
    ensures inputs { session.new.engine.inputs ≡ session.old.engine.inputs }
    ensures built { OnOk result (All (HasKey session.new.engine.results) keys.now) }
{
    let Err(cycle) = session.try_build(keys, pool) else {
        return Ok(());
    };
    Err(infinite_type(session, cycle.keys()))
}

/// Builds layouts.
pub fn build_items(session: &mut Session, keys: &[Key], pool: &Pool) -> Result<(), Errors>
    requires { All IsOfAnItem keys.now }
    ensures { session.new.engine.inputs ≡ session.old.engine.inputs }
{
    build(session, keys, pool)
}

pub fn build_headers(
    session: &mut Session,
    foreign: &ForeignHeaders,
    keys: &[Key],
    pool: &Pool,
) -> Result<(), Errors>
    requires { All IsOfAnItem keys.now }
    ensures { session.new.engine.inputs ≡ session.old.engine.inputs }
{
    if let Err(cycle) = session.try_build_with(foreign, keys, pool) {
        return Err(infinite_type(session, cycle.keys()));
    }
    check_headers(session, keys)
}

/// Of those that are built.
pub fn check_headers(session: &Session, keys: &[Key]) -> Result<(), Errors> {
    for key in keys {
        if let Some(Value::Header(Err(_))) = session.find(*key) {
            return Err(ill_formed(session));
        }
    }
    Ok(())
}

fn build_one(session: &mut Session, key: Key, pool: &Pool) -> Result<(), Errors>
    requires { MayAsk session.old.engine.inputs key }
    ensures inputs { session.new.engine.inputs ≡ session.old.engine.inputs }
    ensures built { OnOk result (HasKey session.new.engine.results key) }
{
    build(session, &[key], pool)?;
    Ok(())
}

fn infinite_type(session: &Session, cycle: &[Key]) -> Errors
    requires { StartsAtAnItem cycle.now }
{
    let [first, ..] = cycle else { unreachable!() };
    errors_of(session, Failure::at_item(first.item(), Error::InfiniteType))
}

/// A query that each batch has.
#[derive(Clone, Copy)]
pub enum Layer {
    Text,
    Mir,
    Mentions,
    Code,
}

impl Layer {
    fn key(self, batch: ItemId) -> Key
        ensures kind { HasKind (kind_in self) result }
        ensures inputs {
            (inputs : _) → AreInputs inputs IsShared → HasBatch inputs batch → MayAsk inputs result
        }
    {
        match self {
            Layer::Text => Key::Text(batch),
            Layer::Mir => Key::Mir(batch),
            Layer::Mentions => Key::Mentions(batch),
            Layer::Code => Key::Code(batch),
        }
    }
}

fn keys_of(layer: Layer, batches: &[ItemId]) -> Vec<Key>
    ensures kind { All (HasKind (kind_in layer)) result }
    ensures each { length result ≡ length batches.now }
    ensures inputs {
        (inputs : _)
        → AreInputs inputs IsShared
        → All (HasBatch inputs) batches.now
        → All (MayAsk inputs) result
    }
{
    let mut keys = Vec::with_capacity(batches.len());
    for batch in batches {
        keys.push(layer.key(*batch));
    }
    keys
}
