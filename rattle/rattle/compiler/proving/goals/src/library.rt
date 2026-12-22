// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The antt libraries that prove a crate, besides those that state it.

use antt::Term;
use base::{ItemPath, Name};

/// Each may import only those above it, the crate's statements, and the public libraries of the
/// crates below.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Library {
    /// The MIR of the types and impls that other crates can name. It comes before the statements.
    Mir,
    /// The definitions about private fields, which `prover` keeps out of the contracts.
    Private,
    /// All its other MIR.
    Src,
    /// The generator's records of what an invariant may read.
    Given,
    /// The author's `proofs/Invariants.antt`, and the files below it. The modules of `Proofs` that it
    /// imports come just before it.
    Invariants,
    /// Each function's uses, and the statement that it meets its contract.
    Goals,
    /// The generator's named goals, and its proof that they are enough.
    Needs,
    /// The rest of the author's `proofs/`.
    Proofs,
    /// What the default tactic answers.
    Answers,
    /// Each proof, checked against its goal.
    Theorems,
    /// The MIR that stands for each `asm fn`, and its proof.
    Stubs,
    /// The lists of its MIR and of its headers.
    Code,
    /// What MIR's type checker knows of its items.
    Headers,
    /// That this MIR passes the type checker.
    Typing,
    /// The crate's theorem, and the checks that prove it.
    Gathered,
    /// What a program needs of those.
    Link,
    /// In a sliced crate, the items that a program makes its `Slice` and `Link` from.
    Items,
    /// The `Code` of what a program needs of a sliced crate.
    Slice,
}

impl Library {
    pub fn path(self, krate: &str) -> ItemPath {
        let public = ItemPath::root("Rattle").child(krate);
        let name = match self {
            Library::Mir => return public.child("mir"),
            Library::Private => "private",
            Library::Src => "src",
            Library::Given => "given",
            Library::Invariants => "invariants",
            Library::Goals => "goals",
            Library::Needs => "needs",
            Library::Proofs => "proofs",
            Library::Answers => "answers",
            Library::Theorems => "theorems",
            Library::Stubs => "stubs",
            Library::Code => "code",
            Library::Headers => "headers",
            Library::Typing => "typing",
            Library::Gathered => "gathered",
            Library::Link => "link",
            Library::Items => "items",
            Library::Slice => "slice",
        };
        public.child("crate").child(name)
    }

    pub fn cite(self, krate: &str, name: &str) -> Term {
        Term::global(&self.path(krate), name)
    }
}

/// An item of `RattleGlue.Linking`.
pub fn linking(name: &str) -> Term {
    quote::cite("RattleGlue", "Linking", name)
}

/// An item of `RattleGlue.Instances`.
pub fn instances(name: &str) -> Term {
    quote::cite("RattleGlue", "Instances", name)
}

/// `⦃R : Resources⦄ ⦃S : Setting⦄ → ty`, which binds two variables.
pub fn in_any_setting(ty: Term) -> Term {
    let inner = Term::InstancePi(Name::new("S"), Box::new(linking("Setting")), Box::new(ty));
    Term::InstancePi(
        Name::new("R"),
        Box::new(linking("Resources")),
        Box::new(inner),
    )
}
