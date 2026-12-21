// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a session did about a record for a declaration's group ([`super::DeclReport::record`]): which
//! pack the record came from, and which read made it stale. Written by `admit_recorded`
//! (session/recorded.rs), never read from a pack and never written into one.

use crate::elab::OfTheHeader;
use crate::records::ReadKind;

/// What the session did about a record for a declaration's group.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordUse {
    /// Nothing was looked up. What [`super::DeclReport::new`] writes.
    NotAsked,
    /// No record stands under the group's key; the group was elaborated. (So too, run after run, for
    /// a group that never gets a record: most that are not admitted whole, one cut short close to a limit
    /// ([`crate::incr::GroupRecord::felt_the_limit`]), or one that antt cannot record.)
    /// `given`: how many records of earlier runs the session was given for the module; the same
    /// for every group of the module. A pack that could not be used gives none.
    NotFound { given: usize },
    /// A record stands under the key and was not used; nothing of it is in the session; the group was
    /// elaborated.
    NotInstalled { from: RecordFrom, why: NotUsed },
    /// Not made: a record whose install fails is declined
    /// ([`RecordUse::NotInstalled`]). It is kept for the code that names it.
    Dropped { from: RecordFrom },
    /// The group's record was installed. Implies [`super::DeclReport::reused`].
    Installed { from: RecordFrom },
}

/// Where a record came from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RecordFrom {
    /// the module's pack in antt's cache directory
    CacheDirectory,
    /// this run made it, for an earlier group of the module with the same key
    ThisRun,
}

/// Why a record that stands under a group's key was not used.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NotUsed {
    /// the first recorded read that no longer reads the same, those that name nothing under the module's name first; `name` as recorded
    /// ([`crate::records::Read::name`])
    Stale { read: ReadKind, name: String },
    /// the record does not fit the group or this session; the text is antt's reason
    Declined(String),
}

impl RecordUse {
    /// One fixed word.
    pub fn word(&self) -> &'static str {
        match self {
            RecordUse::NotAsked => "not-asked",
            RecordUse::NotFound { given: 0 } => "no-records",
            RecordUse::NotFound { .. } => "no-match",
            RecordUse::NotInstalled { why, .. } => match why {
                NotUsed::Stale { read, .. } => match read {
                    ReadKind::Scope => "stale-scope",
                    ReadKind::Iface => "stale-interface",
                    ReadKind::Body => "stale-body",
                    ReadKind::ConShared => "stale-con-shared",
                    ReadKind::NameTaken => "stale-name-taken",
                    ReadKind::ModuleNamed => "stale-module-named",
                    ReadKind::Standing => "stale-standing",
                    ReadKind::Brought => "stale-brought",
                    ReadKind::HeaderBrings => "stale-header-brings",
                    ReadKind::Named => "stale-named",
                    ReadKind::RestsOn => "stale-rests-on",
                    ReadKind::Instances => "stale-instances",
                    ReadKind::BeginsAPath => "stale-begins-a-path",
                    ReadKind::Entails => "stale-entails",
                },
                NotUsed::Declined(_) => "declined",
            },
            RecordUse::Dropped { .. } => "dropped",
            RecordUse::Installed { .. } => "installed",
        }
    }

    /// A sentence for a reader: why no record was used. `None` for `NotAsked`, `Dropped` (the
    /// report's error says it) and `Installed`.
    pub fn sentence(&self) -> Option<String> {
        use crate::names::shown;
        Some(match self {
            RecordUse::NotAsked | RecordUse::Dropped { .. } | RecordUse::Installed { .. } => {
                return None;
            }
            RecordUse::NotFound { given: 0 } => "this module has no records yet".to_string(),
            RecordUse::NotFound { given } => format!(
                "none of this module's {given} records matches it (a record matches only while the group's text, what its names resolve to, its enclosing `mod _` blocks, and this check's options are all as recorded)"
            ),
            RecordUse::NotInstalled { why, .. } => match why {
                NotUsed::Declined(why) => why.clone(),
                NotUsed::Stale { read, name } => match read {
                    ReadKind::Scope => format!(
                        "how `{}` resolves here, its type, its declared shape (kind, implicit arguments, constructors, fields, fixity) or whether it was admitted changed, or it is gone",
                        shown(name)
                    ),
                    ReadKind::Iface => {
                        format!(
                            "the type of `{}` (for a data type or a record: its declaration) changed, or it is gone",
                            shown(name)
                        )
                    }
                    ReadKind::Body => format!(
                        "the body of `{}`, which this declaration unfolds, changed, or it is gone",
                        shown(name)
                    ),
                    ReadKind::ConShared => format!(
                        "a data type with a constructor also named `{}` has been added or removed since this was recorded, so this declaration's report would print that constructor differently (by its name alone, or as sort.name)",
                        shown(name.split_once(' ').map_or(&**name, |(_, c)| c))
                    ),
                    ReadKind::NameTaken => format!(
                        "a definition named exactly `{}` has appeared or disappeared since this was recorded; this declaration picked the name of a bound variable or an auxiliary definition by checking that name was free, so it would now pick differently",
                        shown(name)
                    ),
                    ReadKind::ModuleNamed => format!(
                        "a module named `{name}` (definitions named `{name}.…`) has appeared or disappeared since this was recorded; this declaration displays a bound variable named `{name}`, which is renamed (`{name}'`) while such a module exists, so its report would now read differently"
                    ),
                    ReadKind::Standing => format!(
                        "{} no longer stand in the order in which they stood when this was recorded, or one of them is gone: they changed places in their module, or an import added or removed beneath one of their modules (or a library's dependencies in the project file) changed which module stands higher in the import graph; of two definitions that it compares antt unfolds first the one whose module stands higher, and of two of one module the later, so this declaration could now be elaborated differently",
                        (name.split(' ').map(|d| format!("`{}`", shown(d)))).collect::<Vec<_>>().join(" and ")
                    ),
                    ReadKind::Entails => format!(
                        "the `unfolding` line of {}, or of something that it unfolds, changed, or the definition is gone",
                        (antt_text::names::names_for_a_symbol(name).iter().map(|d| format!("`{}`", shown(d)))).collect::<Vec<_>>().join(" and ")
                    ),
                    ReadKind::Instances => "the instances in scope are not those that were in scope when this was recorded, and this declaration looks one up".to_string(),
                    ReadKind::HeaderBrings => match OfTheHeader::asked_by(name) {
                        (OfTheHeader::AChild, _) => "whether the module has a child named `Prim` has changed since this was recorded; this declaration's report writes an item of the prelude, which stands behind `package.` while that child exists".to_string(),
                        (OfTheHeader::AsAName, _) => "whether a `use` line of the file brings an item under the word `Prim`, or a declaration above declares that name, has changed since this was recorded; this declaration's report may write a name of the prelude's whole, `Prim.…`, which stands behind `package.` where that word is hidden so, so the report could now write it otherwise".to_string(),
                        (OfTheHeader::APart, part) => format!(
                            "whether `{}` is a part of the name of an operator that a `use` line of the file brings or a declaration above declares, or the word of a syntax that a `use` line brings, has changed since this was recorded; this declaration's report may show a bound variable whose name antt picked, which is kept off such a part or word, so the report could now name it otherwise",
                            shown(part)
                        ),
                        (OfTheHeader::AsOneItem, word) => format!(
                            "whether the header gives the word `{0}` for one item has changed since this was recorded: a `use` line, a declaration or an `open` line of the file, or what an imported module holds under the word; this declaration's report writes a type of paths as `Prim.{0}` where it does not, so it could now be written otherwise",
                            shown(word)
                        ),
                        (OfTheHeader::PassedOn, words) => format!(
                            "which module of the header passes `{}` on has changed since this was recorded: a `use` line of this file, or a `pub` line of an imported module; the `use` lines under this declaration's goals go by it",
                            shown(words.split(' ').next().unwrap_or_default())
                        ),
                        (OfTheHeader::AModule, word) => format!(
                            "whether the file has a module under the word `{0}`, by a `use` line or a `mod` line, has changed since this was recorded; this declaration's report writes a field of the definition `{0}` as `({0}).f` if a module has that name and as `{0}.f` if not, so it could now be written otherwise",
                            shown(word)
                        ),
                        (OfTheHeader::BeginsAPath, word) => format!(
                            "whether a path can begin with `{0}` has changed since this was recorded (a `use` line or a `mod` line); this declaration's report shows a field of a variable of that name which no text can write, as `({0}).f` if a path can begin so and as `{0}.f` if not",
                            shown(word)
                        ),
                        (OfTheHeader::AWord | OfTheHeader::Declared | OfTheHeader::AFixity, _) => "something that decides the `use` lines under this declaration's goals has changed since this was recorded: a word of the file, or what an imported module says of a name".to_string(),
                        (OfTheHeader::InABlock, word) => format!(
                            "whether a named block around this declaration has the name `{}` has changed since this was recorded; its report may write an item by that name",
                            shown(word.trim_end_matches('.'))
                        ),
                        (OfTheHeader::Brings | OfTheHeader::InAPattern, word) => format!(
                            "whether a `use` line of the file brings `{0}`, as a name or as what the names behind a qualifier begin with, or a declaration above declares it, has changed since this was recorded; this declaration's report may show a bound variable that cannot be written where it is shown, which is kept off such a spelling, so the report could now name it otherwise",
                            shown(word)
                        ),
                    },
                    ReadKind::BeginsAPath => format!(
                        "whether a path can begin with `{0}` has changed since this was recorded (the project's dependencies or mounts); this declaration's report shows a field of a variable of that name which no text can write, as `({0}).f` if a path can begin so and as `{0}.f` if not",
                        shown(name)
                    ),
                    ReadKind::Brought => format!(
                        "how the file lets `{}` be written (by the name that a `use` line brings it under, behind a module's name, or whole; for an operator, in operator form and with which fixity) has changed since this was recorded (a `use` line, an `open`, a declaration or a fixity line came, went or changed; or, for an item to whose module no path leads from this file, what another module passes on; or where its library is mounted), so the report would now write it otherwise",
                        shown(name.trim_end_matches('.'))
                    ),
                    // (no record holds one: only a module's cached file does)
                    ReadKind::Named => format!(
                        "what another module's table says of `{}` has changed since this was recorded",
                        shown(name.split_once(' ').map_or(&**name, |(_, spelling)| spelling))
                    ),
                    // (nor one of these)
                    ReadKind::RestsOn => format!(
                        "the axioms that `{}` rests on have changed since this was recorded",
                        shown(name)
                    ),
                },
            },
        })
    }

    /// What follows "not reused — " on a cache-debug line: [`RecordUse::sentence`], and after a
    /// declined record "; elaborating it". Made only if it is printed, which such a line seldom is.
    pub(super) fn said(&self) -> impl std::fmt::Display + '_ {
        struct Said<'r>(&'r RecordUse);
        impl std::fmt::Display for Said<'_> {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                f.write_str(&self.0.sentence().unwrap_or_default())?;
                match self.0 {
                    RecordUse::NotInstalled {
                        why: NotUsed::Declined(_),
                        ..
                    } => f.write_str("; elaborating it"),
                    _ => Ok(()),
                }
            }
        }
        Said(self)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// One of each shape, with its word.
    fn all() -> Vec<(RecordUse, &'static str)> {
        let stale = |read, word| {
            let why = NotUsed::Stale {
                read,
                name: "M.x".to_string(),
            };
            let from = RecordFrom::CacheDirectory;
            (RecordUse::NotInstalled { from, why }, word)
        };
        let not_installed = |from, why| RecordUse::NotInstalled { from, why };
        vec![
            (RecordUse::NotAsked, "not-asked"),
            (RecordUse::NotFound { given: 0 }, "no-records"),
            (RecordUse::NotFound { given: 7 }, "no-match"),
            stale(ReadKind::Scope, "stale-scope"),
            stale(ReadKind::Iface, "stale-interface"),
            stale(ReadKind::Body, "stale-body"),
            stale(ReadKind::ConShared, "stale-con-shared"),
            stale(ReadKind::NameTaken, "stale-name-taken"),
            stale(ReadKind::ModuleNamed, "stale-module-named"),
            stale(ReadKind::Standing, "stale-standing"),
            stale(ReadKind::Brought, "stale-brought"),
            stale(ReadKind::HeaderBrings, "stale-header-brings"),
            stale(ReadKind::Named, "stale-named"),
            stale(ReadKind::RestsOn, "stale-rests-on"),
            stale(ReadKind::Instances, "stale-instances"),
            stale(ReadKind::BeginsAPath, "stale-begins-a-path"),
            stale(ReadKind::Entails, "stale-entails"),
            (
                not_installed(RecordFrom::ThisRun, NotUsed::Declined("why".to_string())),
                "declined",
            ),
            (
                RecordUse::Dropped {
                    from: RecordFrom::ThisRun,
                },
                "dropped",
            ),
            (
                RecordUse::Installed {
                    from: RecordFrom::CacheDirectory,
                },
                "installed",
            ),
        ]
    }

    #[test]
    fn each_shape_has_its_word_and_a_stale_read_s_is_the_kind_s_own() {
        for (r, word) in all() {
            assert_eq!(r.word(), word);
            if let RecordUse::NotInstalled {
                why: NotUsed::Stale { read, .. },
                ..
            } = &r
            {
                assert_eq!(word, format!("stale-{}", read.word()));
            }
        }
    }

    #[test]
    fn a_sentence_is_made_where_a_group_was_elaborated_for_want_of_a_record() {
        for (r, word) in all() {
            let silent = matches!(word, "not-asked" | "dropped" | "installed");
            assert_eq!(r.sentence().is_none(), silent, "{word}");
        }
        let given = RecordUse::NotFound { given: 7 }.sentence().unwrap();
        assert!(
            given.starts_with("none of this module's 7 records matches it ("),
            "{given}"
        );
    }

    /// Front ends print the sentences, and hold them in tests.
    #[test]
    fn the_sentences_whole() {
        let said = |word: &str| {
            let (r, _) = all().into_iter().find(|(_, w)| *w == word).unwrap();
            (r.sentence().unwrap(), r.said().to_string())
        };
        for (word, want) in [
            ("no-records", "this module has no records yet"),
            (
                "stale-scope",
                "how `M.x` resolves here, its type, its declared shape (kind, implicit arguments, constructors, fields, fixity) or whether it was admitted changed, or it is gone",
            ),
            (
                "stale-interface",
                "the type of `M.x` (for a data type or a record: its declaration) changed, or it is gone",
            ),
            (
                "stale-body",
                "the body of `M.x`, which this declaration unfolds, changed, or it is gone",
            ),
            (
                "no-match",
                "none of this module's 7 records matches it (a record matches only while the group's text, what its names resolve to, its enclosing `mod _` blocks, and this check's options are all as recorded)",
            ),
            (
                "stale-con-shared",
                "a data type with a constructor also named `M.x` has been added or removed since this was recorded, so this declaration's report would print that constructor differently (by its name alone, or as sort.name)",
            ),
            (
                "stale-name-taken",
                "a definition named exactly `M.x` has appeared or disappeared since this was recorded; this declaration picked the name of a bound variable or an auxiliary definition by checking that name was free, so it would now pick differently",
            ),
            (
                "stale-module-named",
                "a module named `M.x` (definitions named `M.x.…`) has appeared or disappeared since this was recorded; this declaration displays a bound variable named `M.x`, which is renamed (`M.x'`) while such a module exists, so its report would now read differently",
            ),
        ] {
            assert_eq!(said(word), (want.to_string(), want.to_string()));
        }
        assert_eq!(
            said("declined"),
            ("why".to_string(), "why; elaborating it".to_string())
        );
    }
}
