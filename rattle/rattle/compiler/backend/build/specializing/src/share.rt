// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a build of some crates read and changed, for the verdict to check.

ghost { use Rattle.specialized.specs.Internal.Shares as spec };

use base::ItemId;
use codegen::Named;
use limits::CompilationConfig;
use mir::{PackedDeclaration, PackedFunction};
use std::marker::Model;

pub(crate) type Entry = (ItemId, PackedFunction);

/// A changed function.
#[derive(Drop)]
pub(crate) struct Version {
    /// Its MIR, or only a summary if it was compiled directly.
    shown: Named<PackedFunction>,
    /// An instance has one. It names the callee that the instance stands for.
    description: Option<PackedFunction>,
    /// The function of the source that it was made from.
    origin: ItemId,
    is_direct: bool,
    has_thunk: bool,
}

impl Model for Version {
    ghost Value = { spec.Version };

    ghost Version = {
        λ shown description origin is_direct has_thunk. record {
          shown = shown;
          description = description;
          origin = origin;
          is_direct = is_direct;
          has_thunk = has_thunk;
        }
    };
}

impl Version {
    #[total]
    pub(crate) fn new(
        shown: Named<PackedFunction>,
        description: Option<PackedFunction>,
        origin: ItemId,
        is_direct: bool,
        has_thunk: bool,
    ) -> Self
        ensures {
            result ≡ record {
              shown = shown;
              description = description;
              origin = origin;
              is_direct = is_direct;
              has_thunk = has_thunk;
            }
        }
    {
        Version {
            shown,
            description,
            origin,
            is_direct,
            has_thunk,
        }
    }

    #[total]
    pub(crate) fn shown(&self) -> &Named<PackedFunction>
        ensures { result.now ≡ self.now.shown }
    {
        &self.shown
    }

    #[total]
    pub(crate) fn description(&self) -> &Option<PackedFunction>
        ensures { result.now ≡ self.now.description }
    {
        &self.description
    }

    #[total]
    pub(crate) fn origin(&self) -> ItemId
        ensures { result ≡ self.now.origin }
    {
        self.origin
    }

    #[total]
    pub(crate) fn is_direct(&self) -> bool
        ensures { result ≡ self.now.is_direct }
    {
        self.is_direct
    }

    #[total]
    pub(crate) fn has_thunk(&self) -> bool
        ensures { result ≡ self.now.has_thunk }
    {
        self.has_thunk
    }
}

#[derive(Drop)]
pub(crate) struct Share {
    /// The bodies that were specialized or inlined.
    sources: Vec<Entry>,
    limits: CompilationConfig,
    declarations: Vec<Named<PackedDeclaration>>,
    versions: Vec<Version>,
    /// The instances that the versions may call, with their descriptions.
    called: Vec<Entry>,
}

impl Model for Share {
    ghost Value = { spec.Share };

    ghost Share = {
        λ sources limits declarations versions called. record {
          sources = sources;
          limits = limits;
          declarations = declarations;
          versions = versions;
          called = called;
        }
    };
}

impl Share {
    #[total]
    pub(crate) fn new(
        sources: Vec<Entry>,
        limits: CompilationConfig,
        declarations: Vec<Named<PackedDeclaration>>,
        versions: Vec<Version>,
        called: Vec<Entry>,
    ) -> Self
        ensures {
            result ≡ record {
              sources = sources;
              limits = limits;
              declarations = declarations;
              versions = versions;
              called = called;
            }
        }
    {
        Share {
            sources,
            limits,
            declarations,
            versions,
            called,
        }
    }

    #[total]
    pub(crate) fn sources(&self) -> &[Entry]
        ensures { result.now ≡ self.now.sources }
    {
        &self.sources
    }

    #[total]
    pub(crate) fn limits(&self) -> CompilationConfig
        ensures { result ≡ self.now.limits }
    {
        self.limits
    }

    #[total]
    pub(crate) fn declarations(&self) -> &[Named<PackedDeclaration>]
        ensures { result.now ≡ self.now.declarations }
    {
        &self.declarations
    }

    #[total]
    pub(crate) fn versions(&self) -> &[Version]
        ensures { result.now ≡ self.now.versions }
    {
        &self.versions
    }

    #[total]
    pub(crate) fn called(&self) -> &[Entry]
        ensures { result.now ≡ self.now.called }
    {
        &self.called
    }
}
