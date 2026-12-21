// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `RewriteNoOccurrence`: `rw` or `simp` finds nothing to rewrite, or cannot open the calls of a definition that its list names.

use super::{NamedItem, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in RewriteNoOccurrence {
    /// The list names an axiom, whose calls cannot be opened: it has no body.
    AxiomToOpen = "axiom-to-open" {
        /// (`whole()` is `None`: to read the kernel's declaration for it here would add a read to the checked file.)
        axiom: NamedItem,
    },
    /// The list names an abstract definition that does not unfold where the tactic stands.
    DefinitionToOpenDoesNotUnfoldHere = "definition-to-open-does-not-unfold-here" {
        definition: NamedItem,
        /// The tactic stands where nothing unfolds: in a declaration's own signature, in a `data` or `record` declaration, or in the parameters of a `mod _` block. Else it stands
        /// in a function's body; the signature of a `where`-bound function counts as the body around it.
        in_a_signature: bool,
    },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::AxiomToOpen { axiom } => {
                to.words("`")
                    .name(axiom)
                    .words("` is an axiom, which has no body, so its calls cannot be opened")
                    .advice()
                    .words("take `")
                    .name(axiom)
                    .words("` out of the list. To rewrite its calls, list an equation that is stated of it");
            }
            Finding::DefinitionToOpenDoesNotUnfoldHere {
                definition,
                in_a_signature,
            } => {
                to.words("`")
                    .name(definition)
                    .words("` does not unfold here, so its calls cannot be opened")
                    .advice();
                match in_a_signature {
                    false => to
                        .words("name it on an `unfolding` line of its own under this declaration's signature, by whatever name this file has for it (in a `mutual` block: first inside the block). That is allowed in the module that declares `")
                        .name(definition)
                        .words("` and in those below it, and everywhere if `")
                        .name(definition)
                        .words("` is marked `unfoldable`; elsewhere, rewrite by the lemmas that its module proves of it"),
                    true => to
                        .words("a signature is read with nothing unfolded, whatever the `unfolding` line under it says: rewrite by the lemmas that `")
                        .name(definition)
                        .words("`'s module proves of it"),
                };
            }
        }
    }
}
