// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is found of a hypothesis's fields, as data and in words.

use super::*;

antt_elab::shaped! {
/// A goal, or a part of one, is a record with a field that is private to another module: the call cannot build it from its fields.
pub struct Shut {
    pub record: NamedItem,
    /// the first such field
    pub field: NamedItem,
}
}

impl Worded for Shut {
    fn word(&self, to: &mut Wording) {
        to.words(". The field `").name(&self.field);
        to.words("` of the record `").name(&self.record);
        to.words("` is private to another module, so this call cannot build that record from its fields: a lemma of that module may prove it, or mark the field `pub`");
    }
}

antt_elab::shaped! {
/// What a walk over the fields of records could not look into. A clause of a tactic's finding: it says nothing where there is nothing to say.
pub struct NotLookedInto {
    /// the bound for which the walk left fields out, if it met one
    pub bound: Option<CutAt>,
    /// the first field that was not entered because its type is a record with a type in it, or one of too many above `Type 0`
    pub above_type_0: Option<ShownTerm>,
    /// The first few abstract definitions of which the type of a root or of a field is a call where the tactic's call stands: such a type may hide a record.
    pub sealed: Vec<NamedItem>,
    /// there are more such definitions than those. (No word says so.)
    pub and_more_sealed: bool,
}
}

antt_elab::shaped! {
/// The bound for which a walk over the fields of records left fields out.
pub enum CutAt {
    /// it enters so many records that have a field at most, and as many with labels and no name, and goes so deep at most
    Records {
        most: u32,
        deep: u32,
        /// the first record that this bound kept the walk from entering
        first_not_entered: Option<ShownTerm>,
    },
    /// to see which fields are records took more steps of computing than so many
    Steps { most: u64 },
}
}

impl NotLookedInto {
    /// Its sentences, at most four, with `before` in front of each and `after` behind it: a sentence here has no space before it and no full stop after it. So a finding in which
    /// any sentence may be the last can open each with a full stop, and end in none.
    pub(crate) fn say(&self, to: &mut Wording, before: &'static str, after: &'static str) {
        match &self.bound {
            None => {}
            Some(CutAt::Records {
                most,
                deep,
                first_not_entered,
            }) => {
                to.words(before)
                    .words("It did not look at every field: it enters at most ")
                    .number(u64::from(*most))
                    .words(" records that have a field, at most ")
                    .number(u64::from(*deep))
                    .words(" deep, and counts those with labels and no name apart")
                    .words(after);
                if let Some(record) = first_not_entered {
                    to.words(before)
                        .words("The first that it did not enter is `")
                        .term(record)
                        .words("`")
                        .words(after);
                }
            }
            Some(CutAt::Steps { most }) => {
                to.words(before)
                    .words("It did not look at every field: to see which of them are records took more than ")
                    .number(*most)
                    .words(" steps of computing")
                    .words(after);
            }
        }
        if let Some(field) = &self.above_type_0 {
            to.words(before)
                .words(
                    "It does not enter a record with a type in it, nor all records above `Type 0` if they are many; here not `",
                )
                .term(field)
                .words("`: list the fact that is needed from there")
                .words(after);
        }
        if !self.sealed.is_empty() {
            to.words(before)
                .words("It could not look into what is stated by ")
                .list(&self.sealed, ", ", |to, name| {
                    to.words("`").name(name).words("`");
                })
                .words(match self.sealed.len() {
                    1 => ", which does not unfold here",
                    _ => ", which do not unfold here",
                })
                .words(after);
        }
    }
}

impl Worded for NotLookedInto {
    fn word(&self, to: &mut Wording) {
        self.say(to, " ", ".");
    }
}
