// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Admission on trust: the one way a prepared item enters a session WITHOUT the kernel checking
//! it. It exists for `antt check`'s cache (docs/packaging.md §4.3a), by which the
//! kernel items of a module loaded from its checked artifact — an import's, or under `antt check
//! DIR` any unchanged module of the project's own — and of a declaration group
//! installed from its module's record pack, are installed on the verdicts that artifact or record
//! holds, which this build wrote when it last checked them, instead of being checked again.
//! A check runs with the cache or without it; forged
//! or corrupted `oantt` files are not guarded against.
//! `antt check --no-cache` admits nothing this way.
//!
//! Two things make that trusted base visible. The permission to admit without checking is a
//! VALUE, [`TrustedAdmission`], which this crate's door asks of its caller. Tests aside it is
//! constructed in three places under antt's `crates/`: antt-elab's `artifact::cache_grant`, which that
//! crate's artifact loader and record installer call, and where antt-elab and antt-core put `antt-judge` behind a session ([`crate::Globals::before`]). A caller of antt-elab hands over no grant: to give a
//! check a cache is to ask for this. (A `devloop.sh` step
//! fails if the constructor is called anywhere else there: a tripwire, not a proof; code elsewhere
//! can make the grant where that step does not look.) And every installed item records HOW it
//! entered the session ([`Admission`]), so a report can say of each item whether this run's
//! kernel checked it, and the session counts the items it took on trust
//! ([`crate::Globals::admitted_on_trust`]).

/// The grant to admit prepared items without checking them
/// ([`crate::globals::Worker::admit_trusted`]). Holding one is the whole of that permission, so
/// antt constructs it only where a check takes something from the cache that it was given, and to let `antt-judge` decide. A front end in another crate
/// that constructs one is responsible for it. `Copy`: one grant covers every artifact and record of
/// the run.
#[derive(Clone, Copy, Debug)]
pub struct TrustedAdmission(());

impl TrustedAdmission {
    /// The grant. Call this where the user's request for it is in hand and nowhere else;
    /// `devloop.sh` ("trusted admission is granted in three places") trips on a fourth call under
    /// `crates/`, tests aside.
    #[must_use]
    pub fn granted_by_the_user() -> TrustedAdmission {
        TrustedAdmission(())
    }
}

/// How an installed item entered its session.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Admission {
    /// Built in, or checked by the kernel in this session: a definition's body against its type, a data or
    /// record declaration whole.
    #[default]
    Checked,
    /// A definition admitted by its TYPE alone (`Globals::add_assumed_definition`): this session's
    /// kernel checked that the type is a type, and there is NO body, so nothing was checked
    /// against it; it is an assumption. (To find every assumption go by the body field,
    /// `globals::DefBody::Assumed`, as `Globals::trust_report` does: a definition with no body that
    /// was installed on trust reads [`Admission::Trusted`] here.)
    Assumed,
    /// Installed without a check, under a [`TrustedAdmission`]. What this crate did: closed
    /// the item's block of terms, derived a data declaration's content from its
    /// signature's shape (or refused it), required its names to be free, ran its SCOPE pass over
    /// the item's own terms (bound indices, known items at their level arity, levels in scope
    /// and small, no metavariable — refused otherwise, as a check refuses them). What it did
    /// not: type anything — not the type's sort, not the body against the
    /// type, not the signature or its boundaries. That the terms are well
    /// typed is what an earlier run's check, as recorded in the artifact or record they came from, vouches
    /// for. A later item checked against an ill-typed trusted one can meet a state that a kernel rules
    /// out for checked terms (an application of a non-function, say).
    Trusted,
}

impl Admission {
    pub fn is_trusted(self) -> bool {
        self == Admission::Trusted
    }
}
