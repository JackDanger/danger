// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The kernel behind a session (`docs/kernel/wire.md`): its doors put each item and each judgment to that kernel.

use crate::data::DataSig;
use crate::globals::{DefBody, ItemRef, Statement, TaskCost};
use crate::published::Showing;
use crate::record::RecordDecl;
use crate::store::{Limits, ResourceLimitExceeded};
use crate::syntax::{DataId, DefId, TmId};
use crate::trace::ReadKind;
use std::sync::Arc;

#[derive(Clone, Copy)]
pub enum Asked<'a> {
    /// With [`DefBody::Withheld`], the body is owed.
    Def {
        id: DefId,
        name: &'a str,
        levels: &'a [Arc<str>],
        ty: TmId,
        body: DefBody,
        rank: u128,
        /// all that it mentions
        mentions: &'a [ItemRef],
    },
    /// the body that a definition owes, or none, with its level names and its type
    Keep(DefId, &'a [Arc<str>], TmId, Option<TmId>),
    /// the same of a body whose mentions came with the definition
    Pay(DefId, &'a [Arc<str>], TmId, TmId),
    Data(DataId, &'a DataSig),
    Record(&'a RecordDecl),
    Judge(&'a [DefId], &'a [Arc<str>], Statement),
    /// a judgment as a part that stands alone
    Written(&'a [u8]),
}

pub enum Said {
    Yes,
    /// of a judgment: the two sides differ
    Differ,
    No(String),
    Limit(ResourceLimitExceeded),
}

pub struct Answer {
    pub said: Said,
    pub reads: Vec<(ItemRef, ReadKind)>,
    pub cost: TaskCost,
}

pub trait Behind: Copies + std::fmt::Debug {
    fn ask(&self, over: Showing<'_>, limits: Limits, asked: Asked<'_>) -> Answer;
    /// If a second kernel checks again: how many checks it has agreed on, and the steps that they took.
    fn seconded(&self) -> Option<[u64; 2]> {
        None
    }
    /// Words to follow those of a limit that that kernel met in a definition's check.
    fn of_its_limit(&self, _met: ResourceLimitExceeded) -> Option<String> {
        None
    }
    /// The declaration comes in on trust, with this signature.
    fn trusts(&self, id: DataId, sig: &DataSig);
    /// `d` has been given its body on trust.
    fn given(&self, over: Showing<'_>, d: DefId);
    /// Whether it binds the extension to this data type, or its operation of that number to this definition.
    fn binds(&self, over: Showing<'_>, ext: &str, op: Option<usize>, to: ItemRef) -> bool;
}

/// For an elaborator that evaluates with a copy of that kernel's code, which decides nothing. None of these tells that kernel anything.
pub trait Copies: Send + Sync {
    /// The item as one part on trust that stands alone, as `over` shows it. The flag: with its body; else a checked body is owed.
    fn part(&self, over: Showing<'_>, item: (ItemRef, bool)) -> Vec<u8>;
    /// Likewise the body of `d`, as a gift.
    fn gift(&self, over: Showing<'_>, d: DefId, body: TmId) -> Vec<u8>;
    /// Where the elaborator keeps what that copy has loaded, for all who share this session.
    fn copy(&self) -> &std::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>>;
    /// The built-in definitions and then the bindings, as parts, from that number on: at most as many as have been handed out.
    fn bindings(&self, from: usize) -> Vec<(ItemRef, Vec<u8>)>;
}
