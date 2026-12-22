// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a module exports, read off its parse tree: one row for each name, with what the name is. Only declarations marked `pub`
//! are listed, a data type with its constructors. What a `pub use` passes on is not. A record's `pub` field is listed as `R.f`, the name of its projection, and a name of a `pub` block as `X.f`.

use crate::cst::{ConDecl, Cst, Decl, DeclId, FieldDecl, Mark};
use crate::token::{TokIx, Tokens};

/// One exported name.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Row {
    pub name: String,
    pub module: String,
    /// `def` | `data` | `record` | `constructor` | `field` (a field's `name` is `Record.field`) |
    /// `ruleset`: [`What::word`] of `what`
    pub kind: &'static str,
    /// what the name is, as data
    pub what: What,
}

/// What an exported name is ([`Row::what`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum What {
    Def,
    Data,
    Record,
    Constructor,
    /// A record's `pub` field. The row's `name` is `Record.field`; these are its two parts, in the spelling that `name` has: `in` for a field written `«in»`.
    Field {
        record: String,
        field: String,
    },
    Ruleset,
    Unfolding,
}

impl What {
    /// The word for it ([`Row::kind`]).
    pub fn word(&self) -> &'static str {
        match self {
            What::Def => "def",
            What::Data => "data",
            What::Record => "record",
            What::Constructor => "constructor",
            What::Field { .. } => "field",
            What::Ruleset => "ruleset",
            What::Unfolding => "unfolding",
        }
    }
}

/// Every name module `module` (parsed from `src`) exports, in source order.
pub fn list(module: &str, src: &str, toks: &Tokens, cst: &Cst) -> Vec<Row> {
    let text = |t: TokIx| toks.declared(src, t).to_string();
    let mut out = Vec::new();
    let mut push = |name: String, what: What| {
        out.push(Row {
            name,
            module: module.to_string(),
            kind: what.word(),
            what,
        })
    };
    // A worklist, since blocks nest to any depth. An entry is a declaration and whether `pub` stands in front of it.
    let decls = |items: &[DeclId]| items.iter().rev().map(|&d| (d, false)).collect::<Vec<_>>();
    let mut work = decls(&cst.file);
    while let Some((d, public)) = work.pop() {
        match cst.decl(d) {
            Decl::Marked { mark, inner, .. } => {
                work.push((*inner, public || matches!(mark, Mark::Pub)))
            }
            // not marked `pub`: nobody outside can name it
            Decl::Sig { .. }
            | Decl::Data(_)
            | Decl::Record(_)
            | Decl::Ruleset { .. }
            | Decl::Bundle { .. }
                if !public => {}
            Decl::Sig { name, .. } => push(text(*name), What::Def),
            Decl::Data(dd) => {
                push(text(dd.name), What::Data);
                // (no wildcard here or below: a new kind of clause must be decided on, not skipped)
                for c in &dd.cons.items {
                    match c {
                        ConDecl::Con { names, .. } => {
                            for n in names {
                                push(text(*n), What::Constructor);
                            }
                        }
                        ConDecl::Fixity(_) => {}
                    }
                }
            }
            Decl::Record(rd) => {
                let record = text(rd.name);
                push(record.clone(), What::Record);
                for f in &rd.fields.items {
                    match f {
                        FieldDecl::Field { public: None, .. } => {}
                        FieldDecl::Field { name, .. } => {
                            let (record, field) = (record.clone(), text(*name));
                            push(format!("{record}.{field}"), What::Field { record, field });
                        }
                        FieldDecl::Fixity(_) => {}
                    }
                }
            }
            Decl::Module { name: Some(_), .. } if !public => {}
            Decl::Module { body, .. } | Decl::Mutual(body) => work.append(&mut decls(&body.items)),
            Decl::Ruleset { name, .. } => push(text(*name), What::Ruleset),
            Decl::Bundle { name, .. } => push(text(*name), What::Unfolding),
            // none of these declares a name of its own: a clause belongs to the signature above it; a
            // fixity, a `use` and a `mod` declare nothing; an `open` puts the fields it lists of one record
            // value in scope for the rest of its block and no further, so an importing file cannot
            // name them
            Decl::Def { .. }
            | Decl::Fixity(_)
            | Decl::Unfolding { .. }
            | Decl::Use(_)
            | Decl::Mod { .. }
            | Decl::Open(_) => {}
        }
    }
    out
}
