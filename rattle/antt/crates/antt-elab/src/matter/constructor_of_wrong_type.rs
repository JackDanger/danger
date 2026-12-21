// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ConstructorOfWrongType`: a constructor is checked against a type that it does not build.

use super::matches::Of;
use super::reason::Reason;
use super::{NamedItem, ShownTerm, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ConstructorOfWrongType {
    /// A constructor is checked against something that is no data type.
    AtNoDataType = "constructor-at-no-data-type" {
        constructor: Box<NamedItem>,
        of: Owners,
        /// the whole type, as it stood before its binders were peeled
        expected: ShownTerm,
        /// binders of the expected type were peeled for the constructor's missing fields: it is what the type ends in that is no data type
        beneath_binders: bool,
        /// the expected type is a path's, and the constructor is `Prim.refl`
        refl_at_a_path: bool,
        reason: Reason,
    },
    /// A constructor is checked against a data type that does not declare it.
    OfAnotherDataType = "constructor-of-another-data-type" {
        constructor: Box<NamedItem>,
        of: Owners,
        /// one of those data types is spelled like the expected one, and is another
        of_the_same_spelling: bool,
        /// the whole type, as it stood before its binders were peeled
        expected: ShownTerm,
        ends_in: Option<Box<EndsIn>>,
        reason: Reason,
    },
    /// A pattern's constructor is none of the constructors of the data type that is matched on (the matches specification, 4.6, 18.7).
    MatchWrongConstructor = "match-wrong-constructor" {
        of: Box<Of>,
        /// what scope checking found for the pattern's name: none is the type's
        candidates: Vec<NamedItem>,
        /// the data type that is matched on
        data_type: Box<NamedItem>,
        /// the constructors that the type has, in the declaration's order
        constructors: Vec<NamedItem>,
        /// the type that is matched on, and those to which the candidates belong (boxed: a finding has a largest size)
        types: Box<TheTwoTypes>,
    },
}
}

shaped! {
/// Of a pattern's constructor that is none of the type's: the type that is matched on, and the data types to which the candidates do belong.
pub struct TheTwoTypes {
    /// the type that is matched on, as the text has it
    pub matched_at: ShownTerm,
    /// it is written otherwise than by the data type's bare name: so the sentence quotes it
    pub quoted: bool,
    /// the data types to which the candidates belong, by their names, each once; none where none was admitted
    pub belong_to: Vec<NamedItem>,
    /// one of those is another data type that is spelled as the one that is matched on
    pub spelled_alike: bool,
    /// what of the quoted type's names the text cannot write
    pub reason: Reason,
}
}

shaped! {
/// The data types that declare the candidates of a constructor's name, in the order of their whole names; none, if none of them is admitted.
pub struct Owners(pub Vec<NamedItem>);
}

shaped! {
/// Binders of the expected type were peeled for the constructor's missing fields.
pub struct EndsIn {
    /// the data type that the expected type ends in, where its declaration can be read
    pub data_type: Option<NamedItem>,
    /// the expected type is a path's, and the constructor is `Prim.refl`
    pub refl_at_a_path: bool,
}
}

const THE_REFL_OF_PATHS: &str = "bring in the `refl` of paths with a `use` line, from the module that has `◌≡◌`, or write the path from `a` to `a` as `λ i. a`";

impl Worded for Owners {
    /// "`X` / `Y`"
    fn word(&self, to: &mut Wording) {
        to.words("`")
            .list(&self.0, "` / `", |to, owner| {
                to.name(owner);
            })
            .words("`");
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::AtNoDataType {
                constructor,
                of,
                expected,
                beneath_binders,
                refl_at_a_path,
                reason,
            } => {
                to.words("`").name(constructor).words("`, a constructor");
                if !of.0.is_empty() {
                    to.words(" of ").clause(of);
                }
                to.words(", is checked against `")
                    .term(expected)
                    .words(match beneath_binders {
                        true => "`, which does not end in a data type",
                        false => "`, which is not a data type",
                    })
                    .clause(reason);
                if *refl_at_a_path {
                    to.advice().words(THE_REFL_OF_PATHS);
                }
            }
            Finding::OfAnotherDataType {
                constructor,
                of,
                of_the_same_spelling,
                expected,
                ends_in,
                reason,
            } => {
                to.words("`")
                    .name(constructor)
                    .words("` is not a constructor of ");
                match ends_in.as_deref() {
                    Some(EndsIn {
                        data_type: Some(data),
                        ..
                    }) => {
                        to.words("`")
                            .name(data)
                            .words("`, the data type that the expected type `");
                    }
                    Some(EndsIn {
                        data_type: None, ..
                    }) => {
                        to.words("the data type that the expected type `");
                    }
                    None => {
                        to.words("`");
                    }
                }
                to.term(expected).words(match ends_in {
                    Some(_) => "` ends in",
                    None => "`",
                });
                match of_the_same_spelling {
                    // (this clause names the owner, and stands where the reason's first clause would)
                    true => {
                        to.words(" — the `")
                            .name(constructor)
                            .words("` in scope at this point is the constructor of ")
                            .clause(of)
                            .words(", a DIFFERENT data type of the same spelling; bring the intended type's constructors into scope (`from M use …, ")
                            .name_in_a_list(constructor)
                            .words("`) or qualify them");
                        reason.word_on(to);
                    }
                    false => {
                        if !of.0.is_empty() {
                            to.words(": it is a constructor of ").clause(of);
                        }
                        to.clause(reason);
                        if ends_in.as_ref().is_some_and(|e| e.refl_at_a_path) {
                            to.advice().words(THE_REFL_OF_PATHS);
                        }
                    }
                }
            }
            Finding::MatchWrongConstructor {
                candidates,
                data_type,
                constructors,
                types,
                ..
            } => {
                let TheTwoTypes {
                    matched_at,
                    quoted,
                    belong_to,
                    spelled_alike,
                    reason,
                } = &**types;
                let ticked = |to: &mut Wording, c: &NamedItem| {
                    to.words("`").name(c).words("`");
                };
                match &candidates[..] {
                    // (the name belongs to a data type that was not admitted, and to nothing else)
                    [] => {
                        to.words("this pattern's name stands for no constructor that is admitted, and so for none of `");
                    }
                    [only] => {
                        to.words("this pattern's constructor ");
                        ticked(to, only);
                        to.words(" is no constructor of `");
                    }
                    many => {
                        // (each spelling once: two constructors of one spelling are told apart by the types to which they belong, below)
                        let spellings: Vec<&NamedItem> = (many.iter().enumerate())
                            .filter(|(k, c)| many[..*k].iter().all(|d| d.spelled() != c.spelled()))
                            .map(|(_, c)| c)
                            .collect();
                        match &spellings[..] {
                            [only] => {
                                to.words("this pattern's name may stand for several constructors ");
                                ticked(to, only);
                                to.words(", and none of them is a constructor of `");
                            }
                            several => {
                                to.words("none of ")
                                    .list(several, ", ", |to, c| ticked(to, c))
                                    .words(", which this pattern's name may stand for, is a constructor of `");
                            }
                        }
                    }
                }
                to.name(data_type)
                    .words("`, the type that is matched on here");
                if *quoted {
                    to.words(" (`").term(matched_at).words("`)");
                }
                if !belong_to.is_empty() {
                    to.words(match candidates.len() {
                        1 => ": it belongs to ",
                        _ => ": they belong to ",
                    })
                    .list(belong_to, " / ", ticked);
                }
                // (or the sentence reads "no constructor of `Dec` …: it belongs to `Dec`")
                if *spelled_alike {
                    to.words(", a DIFFERENT data type that is spelled alike (the prelude's, or another module's): the constructor that is in scope under this name is that one's");
                }
                to.clause(reason).advice();
                // (a long declaration's constructors are not all told: the first few show what is meant)
                const TOLD: usize = 8;
                match &constructors[..] {
                    [] => {
                        to.words("write a variable or `_`: the type has no constructor");
                    }
                    all => {
                        to.words("write one of its constructors (").list(
                            &all[..all.len().min(TOLD)],
                            ", ",
                            ticked,
                        );
                        if all.len() > TOLD {
                            to.words(", …");
                        }
                        to.words("), a variable or `_`");
                    }
                }
            }
        }
    }
}

impl Finding {
    /// The match that this finding refuses, if the compiler of matches made it ([`super::Matter::of_a_match`]).
    pub(super) fn of_a_match(&self) -> Option<&Of> {
        match self {
            Finding::MatchWrongConstructor { of, .. } => Some(of),
            _ => None,
        }
    }
}
