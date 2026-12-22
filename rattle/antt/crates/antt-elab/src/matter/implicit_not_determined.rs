// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ImplicitNotDetermined`: no use can give an implicit binder of a declaration (spec §4.11).

use super::{NamedItem, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ImplicitNotDetermined {
    /// An implicit argument or field that has no name, so that no use can write it, and that the types around it do not determine. The error's place is its binder.
    WithNoName = "implicit-argument-with-no-name-not-determined" {
        /// what the signature declares; for a constructor's field, the type that it builds
        of: NamedItem,
    },
    /// An implicit argument or field that is never inferred, whatever stands after it. The error's place is its binder.
    ArgumentThatIsNeverInferred = "implicit-argument-that-is-never-inferred" {
        /// the binder's name
        argument: NamedItem,
        /// what the signature declares; for a constructor's field, the type that it builds
        of: NamedItem,
        it_is: NeverInferred,
    },
    /// An argument of a definition that is marked `instance`, which its result type does not determine. The error's place is its binder.
    ArgumentOfAnInstance = "argument-of-an-instance-not-determined-by-its-result" {
        instance: NamedItem,
        /// the binder's name, if it has one
        argument: Option<NamedItem>,
    },
    /// The result type of a definition that is marked `instance` is one of its arguments or is computed from one. The error's place is that argument's binder.
    InstanceEndsInAnArgument = "instance-ends-in-an-argument" { instance: NamedItem, argument: NamedItem },
}
}

shaped! {
/// What is never inferred.
pub enum NeverInferred {
    /// a dimension: dimension arguments are always written
    Dimension,
    /// a cofibration
    Cofibration,
    /// the proof of a cofibration, which is never written either
    ProofOfACofibration,
    /// a recursive field of a constructor, which no later field's type nor the target can mention
    RecursiveField,
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::WithNoName { of } => {
                to.words("this implicit argument in `")
                    .name(of)
                    .words("` has no name, and the types around it do not determine it, so no use could give it")
                    .advice()
                    .words("name it, `{x : …}`, or make it explicit");
            }
            Finding::ArgumentOfAnInstance { instance, argument } => {
                to.words("`")
                    .name(instance)
                    .words("` is marked `instance`, and its result type does not determine ");
                match argument {
                    Some(argument) => to.words("its argument `").name(argument).words("`"),
                    None => to.words("the argument before this arrow"),
                };
                to.words(", so no look-up could find it")
                    .advice()
                    .words("bind it in `⦃ ⦄` if it is to be looked up too; if an `abbrev` in the result type computes on it, make that a `record` with one field, or take `abbrev` off it and make the arguments under it explicit (a look-up fills them where the definition does not unfold, and is refused where it does); or take `instance` off");
            }
            Finding::InstanceEndsInAnArgument { instance, argument } => {
                to.words("`")
                    .name(instance)
                    .words("` is marked `instance`, and its result type is its argument `")
                    .name(argument)
                    .words("` or is computed from it, so a look-up can't tell which types it fits")
                    .advice()
                    .words("take `instance` off and write it where it is wanted, `⦃x = ")
                    .name(instance)
                    .words("⦄`, or put the result in a `record` with one field");
            }
            Finding::ArgumentThatIsNeverInferred {
                argument,
                of,
                it_is,
            } => {
                to.words("`")
                    .braced(argument)
                    .words("` cannot be implicit in `")
                    .name(of)
                    .words("`: antt never infers ")
                    .words(match it_is {
                        NeverInferred::Dimension => "a dimension",
                        NeverInferred::Cofibration => "a cofibration",
                        NeverInferred::ProofOfACofibration => "the proof of a cofibration",
                        NeverInferred::RecursiveField => "a recursive field of a constructor",
                    })
                    .advice();
                match it_is {
                    NeverInferred::ProofOfACofibration if argument.is_instance() => {
                        to.words("drop the brackets")
                    }
                    NeverInferred::ProofOfACofibration => to.words("drop the braces"),
                    _ => (to.words("make it explicit, `(").name(argument)).words(" : …)`"),
                };
            }
        }
    }
}
