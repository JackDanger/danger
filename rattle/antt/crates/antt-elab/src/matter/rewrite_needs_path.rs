// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `RewriteNeedsPath`: a tactic's list, or a `ruleset`'s, holds what it cannot hold, or what only such a list can hold stands somewhere else.

use super::{NamedItem, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in RewriteNeedsPath {
    /// An entry of a `ruleset` is another set under `←`.
    BackOnASetInARuleset = "back-on-a-set-in-a-ruleset" { set: Box<NamedItem> },
    /// `← e` stands where a term is read, outside the list of a tactic's call.
    BackOutsideAList = "back-outside-a-list",
    /// A set's name, brought in as its members, stands where a term is read. (Not met: a list is no argument that can be elaborated, only its entries are.)
    NameOfASetAsATerm = "name-of-a-set-as-a-term",
    /// The name of a `ruleset` stands where a term is read.
    RulesetAsATerm = "ruleset-as-a-term" { ruleset: NamedItem },
    /// An entry of a `ruleset` is no bare name: an applied lemma, a hypothesis, a name that `open` brings in.
    RulesetEntryIsNoBareName = "ruleset-entry-is-no-bare-name" {
        /// it stands under `←`
        back: bool,
    },
    /// An entry of a `ruleset` names what is no lemma, constructor, definition or set: a data type, a record, a field.
    RulesetEntryOfAKindThatNoRulesetLists = "ruleset-entry-of-a-kind-that-no-ruleset-lists" {
        entry: Box<NamedItem>,
        /// it stands under `←`
        back: bool,
    },
    /// An entry of a `ruleset` is a name that several constructors in scope share.
    RulesetEntrySharedByConstructors = "ruleset-entry-shared-by-constructors" {
        /// the name that they share
        entry: Box<NamedItem>,
        /// The data types whose constructors share it, in the order in which the scope checker found them. (By their bare names so far: two types of one spelling, of two modules, read alike.)
        data_types: Vec<NamedItem>,
        /// it stands under `←`
        back: bool,
    },
}
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::BackOnASetInARuleset { set } => {
                to.words("`←` marks one equation, and `")
                    .name(set)
                    .words("` is a set; mark its members where it is declared");
            }
            Finding::BackOutsideAList => {
                to.words("`←` stands only before an equation in the list of `rw`, as in `rw (e₁, ← e₂) t`");
            }
            Finding::NameOfASetAsATerm => {
                to.words("a set's name stands only in the list of a tactic's call: it is no term");
            }
            Finding::RulesetAsATerm { ruleset } => {
                to.words("`")
                    .name(ruleset)
                    .words("` is a `ruleset` or `instances`, a name for a list, and no term: the one stands only as an entry of the list of a tactic's call or of another set, the other on a `use` line or in another such set");
            }
            Finding::RulesetEntryIsNoBareName { .. } => {
                to.words("a `ruleset` lists the bare names of declared lemmas, of constructors, of definitions to open and of other sets, and this entry is none of those. An applied lemma, a hypothesis, or a name that `open` brings in is written in the form's own list, beside the set");
            }
            Finding::RulesetEntryOfAKindThatNoRulesetLists { entry, .. } => {
                to.words("a `ruleset` lists lemmas, constructors, definitions to open and other sets, and `")
                    .name(entry)
                    .words("` is none of these");
            }
            Finding::RulesetEntrySharedByConstructors { data_types, .. } => {
                to.number(data_types.len() as u64)
                    .words(" constructors in scope here share this name, and an entry of a `ruleset` names one item. Say which is meant: write it behind the name of its data type, as `ℕ.zero` is written");
            }
        }
    }
}
