// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `NestedRecursion`: a type being declared stands inside another type in a field of its own constructor.

use super::{NamedItem, Quoted, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in NestedRecursion {
    /// A field's type ends in `written`, which holds a type being declared and is headed by something else that a type can be headed by: `node : List T → T`.
    InsideAnotherType = "nested-recursion" {
        declared: Declared,
        written: Quoted,
        around: Around,
    },
}
}

shaped! {
/// The types that the declaration, or its `mutual` block, declares. (They are not admitted yet, and have no whole name so far: `whole()` is `None`.)
pub struct Declared(pub Vec<NamedItem>);
}

shaped! {
/// What stands around the type being declared, which decides what the advice says.
pub enum Around {
    /// a data type
    Data {
        named: NamedItem,
        constructors: Vec<NamedItem>,
    },
    /// a pair type, `A × B`
    Pair,
    /// a record type that has a name
    Record { named: NamedItem },
    /// a definition, which antt does not look through here
    Definition { named: NamedItem },
    /// a variable: there is no way round
    Variable,
    /// an extension type: no way round is known
    ExtensionType,
    /// a cubical subtype: no way round is known
    Subtype,
}
}

impl Worded for Declared {
    fn word(&self, to: &mut Wording) {
        let one = |to: &mut Wording, item: &NamedItem| {
            to.words("`").name(item).words("`");
        };
        match self.0.as_slice() {
            [only] => one(to, only),
            many => {
                to.words("a sort of this block (")
                    .list(many, ", ", one)
                    .words(")");
            }
        }
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        let Finding::InsideAnotherType {
            declared,
            written,
            around,
        } = self;
        to.words("nested recursion is not supported: here ")
            .clause(declared)
            .words(" stands inside another type, `")
            .quoted(written)
            .words("`, and a field's type may mention it only at its end, as `X …` or `B → X …` with `X` the type. The occurrence may well be strictly positive: antt has no positivity checker and goes by that form alone");
        match around {
            Around::Data {
                named,
                constructors,
            } => {
                to.advice_that_may_not_bear()
                    .words("if `")
                    .name(named)
                    .words("` only stores values of the type being declared, declare a copy of it in the same `mutual` block as this declaration (start one if there is none)");
                if !constructors.is_empty() {
                    to.words(", with a constructor for each of its own (")
                        .list(constructors, ", ", |to, c| {
                            to.words("`").name(c).words("`");
                        })
                        .words(")");
                }
                to.words(", and write the copy for `")
                    .quoted(written)
                    .words("`. So for `node : A → List (Rose A) → Rose A`: `data Forest A` with `fnil : Forest A` and `fcons : Rose A → Forest A → Forest A`, then `node : A → Forest A → Rose A`");
            }
            Around::Pair | Around::Record { .. } => {
                to.advice_that_may_not_bear().words("give the constructor one field for each component: for `c : ℕ × T → T`, `c : ℕ → T → T`");
            }
            Around::Definition { named } => {
                to.advice_that_may_not_bear()
                    .words("`")
                    .name(named)
                    .words("` is a definition, which antt does not look through here: if it unfolds to a type of that form, write that type out");
            }
            Around::Variable => {
                to.words(". There is no way round here: `")
                    .quoted(written)
                    .words("` is headed by a variable, and whether the occurrence is strictly positive depends on what that stands for");
            }
            Around::ExtensionType | Around::Subtype => {}
        }
    }
}
