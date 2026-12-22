// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Words on declarations (spec §4.9).

use super::error::ElabError;
use super::{Cx, Elab};
use crate::ast::{Head, ImplicitBinder, Tm, TmRef};
use crate::matter::constructor_arity::Finding as Arity;
use crate::matter::not_a_signature::Finding as NoSignature;
use crate::matter::{NamedItem, ShownLevel};
use crate::token::TokIx;
use antt_terms::syntax::Name;

/// The arena that an elaborator was in, and the number that it said was in hand ([`Elab::in_arena`]).
#[derive(Clone, Copy)]
pub(crate) struct Around<'a> {
    ast: &'a crate::ast::Ast,
    said: u32,
}

impl<'a> Elab<'a> {
    /// From now on `ast` is the current arena, and what is made is stamped with its number ([`super::meta::MadeIn`]). The one way into an arena.
    /// It returns what was around, for [`Self::back_to`].
    pub(crate) fn in_arena(&mut self, ast: &'a crate::ast::Ast) -> Around<'a> {
        let said = std::mem::replace(&mut self.metas.now.tree, ast.tree());
        if !self.arenas.iter().any(|known| std::ptr::eq(*known, ast)) {
            self.arenas.push(ast);
        }
        Around {
            ast: std::mem::replace(&mut self.ast, ast),
            said,
        }
    }

    /// Back to what was around: the arena, and what was said to be in hand. The two can differ: between the members of a `mutual` block its task
    /// says that no arena is in hand.
    pub(crate) fn back_to(&mut self, around: Around<'a>) {
        self.ast = around.ast;
        self.metas.now.tree = around.said;
    }
}

/// The data of the refusals of a `data` declaration, and the refusals that several places share.
impl<'a> Elab<'a> {
    /// The whole name of the item that `kernel` stands for, as the kernel has it; none of what stands for nothing there. (It lists an interface read of the item's declaration.)
    pub(crate) fn whole_name_of(&self, kernel: super::KernelRef) -> Option<&'a str> {
        use super::KernelRef as R;
        match kernel {
            R::Def(d) | R::Sealed(d) | R::Field(d) => self.def_read(d).map(|def| &**def.name),
            R::Sort(s) => (self.data_read(s.data)).map(|d| &*d.sorts[s.sort as usize].name),
            R::Con(c) => (self.data_read(c.data)).map(|d| &*d.cons[c.con as usize].name),
            R::Record(r) => self.record_read(r).map(|record| &*record.name),
            // (of a row that waits the kernel has nothing yet; the look at it was a miss, so the run in hand counts for nothing: `Table::get`)
            R::Set | R::Tactic(_) | R::Unadmitted | R::Waiting(_) => None,
        }
    }

    /// The admitted item `g` as a datum of a message, named by its row's own name, as the sentences on a `data` declaration print it.
    pub(super) fn named_by_its_row(&self, g: crate::ast::GlobalId) -> NamedItem {
        let whole = self.whole_name_of(self.seen.row(g).kernel);
        self.named_bare(self.name_of_the_row(g), whole)
    }

    /// That name; of an item of a named block, as a term shows it here.
    pub(super) fn name_of_the_row(&self, g: crate::ast::GlobalId) -> &'a str {
        let row = self.seen.row(g);
        let in_a_block = row.name.contains('.') && !row.name.contains('@');
        let whole = in_a_block.then(|| self.whole_name_of(row.kernel)).flatten();
        (whole.and_then(|it| self.free_way(None, it))).unwrap_or(row.name)
    }

    /// The level `l` as a datum of a message, as this declaration writes it.
    pub(super) fn level_as_written(&self, l: &antt_terms::level::Level) -> ShownLevel {
        let names = self.metas.level_names(&self.level_names);
        ShownLevel::as_printed(l.show_with(&|p| match names.get(p.0 as usize) {
            Some(n) => n.to_string(),
            None if p.0 == u32::MAX => "_".to_string(),
            None => format!("?ℓ{}", p.0),
        }))
    }
}

impl<'a> Elab<'a> {
    /// The implicit structure of a declared type's leading telescope (spec §4.11): one entry per
    /// leading Π-binder, `Some` when it is implicit. `A → B`'s anonymous domain counts as an
    /// explicit position.
    pub fn skeleton(&mut self, mut ty: TmRef) -> Vec<Option<ImplicitBinder>> {
        let mut out = Vec::new();
        while let Tm::Pi(binders, cod) = self.ast.get(ty) {
            // these Π nodes, and only these, may carry implicit binders
            self.signature_pis.insert(self.node_key(ty));
            for b in binders {
                out.push((b.name).and_then(|tok| ImplicitBinder::of(b.kind, self.text(tok))));
            }
            ty = *cod;
        }
        out
    }

    /// The id of the binder whose name is the token `tok`.
    pub(crate) fn binder_id(&self, tok: TokIx) -> crate::ast::BinderId {
        self.toks.binder_id(tok)
    }

    pub(super) fn binder_name(&self, tok: TokIx) -> Name {
        if self.text(tok) == "_" {
            self.anon()
        } else {
            self.name(tok)
        }
    }

    /// The refusal of a nested recursion, where no sort stands to the left of an arrow.
    pub(super) fn inside_another_type(
        &self,
        cx: &Cx,
        head: TmRef,
        (declared, written): (
            crate::matter::nested_recursion::Declared,
            crate::matter::Quoted,
        ),
    ) -> ElabError {
        use crate::matter::nested_recursion::{Around, Finding};
        let global = match self.ast.get(head) {
            Tm::Head(Head::Global(g, _) | Head::FromOutside(g))
            | Tm::OpApp {
                op: Head::Global(g, _) | Head::FromOutside(g),
                ..
            } => Some(self.seen.row(*g)),
            _ => None,
        };
        // The head as the author wrote it, `L` after `use A.{List as L}`: the name that it was declared by may not be in scope here, or may be another's. An operator applied
        // has no one text: it is named as a term printed here would name it, by its kernel name.
        let named = |kernel_name: Option<&str>| match (self.ast.get(head), kernel_name) {
            (Tm::OpApp { .. }, Some(name)) => self.named_in(cx, name),
            _ => self.named_as_written(head, kernel_name),
        };
        let around = match (self.ast.get(head), global.map(|row| row.kernel)) {
            (_, Some(super::KernelRef::Sort(around))) => {
                let data = self.data_read(around.data);
                Around::Data {
                    named: named(data.map(|d| &*d.sorts[around.sort as usize].name)),
                    constructors: (data.into_iter())
                        .flat_map(|d| d.cons.iter().filter(|c| c.sort == around.sort))
                        .map(|c| self.named_bare_of(&c.name))
                        .collect(),
                }
            }
            (_, Some(super::KernelRef::Record(r))) => Around::Record {
                named: named(self.record_read(r).map(|record| &*record.name)),
            },
            (Tm::Times(_), _) => Around::Pair,
            (_, Some(super::KernelRef::Def(d) | super::KernelRef::Sealed(d))) => {
                Around::Definition {
                    named: named(self.def_read(d).map(|def| &**def.name)),
                }
            }
            (
                Tm::Head(Head::Local(_))
                | Tm::OpApp {
                    op: Head::Local(_), ..
                },
                _,
            ) => Around::Variable,
            (Tm::Ext(..), _) => Around::ExtensionType,
            (Tm::Sub(..), _) => Around::Subtype,
            // Nothing that a type can be headed by: a tuple, a constructor, a λ, a `let`, a hole, a projection, a name that was not admitted. There is no type for the sort to stand
            // inside, and it is the text that is at fault.
            _ => {
                return ElabError::of(
                    self.span(head),
                    NoSignature::NotAFieldsForm { declared, written },
                );
            }
        };
        ElabError::of(
            self.span(head),
            Finding::InsideAnotherType {
                declared,
                written,
                around,
            },
        )
    }
}

/// Adds the advice on squares if what is refused, a side of `x ≡ y` in a constructor's type, may be a path.
pub(super) fn perhaps_a_square(mut refusal: ElabError, declared: NamedItem) -> ElabError {
    use crate::matter::Matter;
    let a_path = match refusal.message.matter() {
        Some(Matter::NotASignature(found)) => matches!(
            **found,
            NoSignature::LambdaInAFace | NoSignature::DefinitionInAFace { .. }
        ),
        Some(Matter::ConstructorArity(found)) => {
            matches!(**found, Arity::InAFace { fields, given, .. } if given == fields)
        }
        _ => false,
    };
    if a_path {
        let added = crate::matter::Added::APathOfPathsIsASquare { declared };
        (refusal.message).adding(|| Some(added.clone()), |message| added.apply(message));
    }
    refusal
}
