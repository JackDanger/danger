// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The values of a type that recurs, perhaps through other types. Each variant is a constructor of its fields in
//! written order. A list, an option or a pair that holds such a type goes in as a copy, element by element.

use super::field_names;
use crate::Error;
use crate::terms::{call, fields, lambdas, name_of, variable, word};
use antt::Term;
use base::{ItemId, ItemPath};
use types::{DataRef, Field, Head, HeadRef, KindRef, TypeRef, Variant};

/// antt refuses too few members. With too many, a plain name like `make` would go unchecked.
#[derive(Drop)]
pub struct InRing {
    pub members: Vec<ItemId>,
    /// The definitions that its data types take after the type parameters' values.
    pub more_arguments: Vec<(ItemPath, String)>,
}

#[derive(Clone, Copy)]
pub(super) struct Member<'r, 'a> {
    pub ring: &'r InRing,
    pub ty: DataRef<'a>,
    pub parameters: &'r [String],
    /// The one that has its data types.
    pub module: &'r ItemPath,
}

/// How a value goes into a constructor.
#[derive(Drop)]
enum Way {
    AsItIs,
    /// These two have their data type's name.
    AsMember(String),
    AsCopy(String, Term),
}

#[derive(Clone, Copy)]
enum Piece<'a> {
    Leaf,
    Member(DataRef<'a>),
    Boxed,
    List,
    Option,
    Pair,
}

/// Only constructors can head a match, and it needs them all. So these are all the type's values, and they differ.
/// Each comes with its number of fields.
pub(super) fn are_its_constructors(ty: Term, module: &ItemPath, all: &[(String, usize)]) -> Term {
    let mut cases = Vec::new();
    for (name, count) in all {
        cases.push((name.as_str(), lambdas(&vec!["_"; *count], Term::Number(0))));
    }
    call(
        word("matched"),
        vec![ty, Term::Cases(module.clone(), fields(cases))],
    )
}

fn in_written_order<'f, 'a>(
    fields: &'f [Field],
    names: &'f [&'f str],
    types: &'f [TypeRef<'a>],
) -> Vec<(&'f Field, &'f str, TypeRef<'a>)> {
    let mut written = Vec::new();
    for ((field, name), ty) in fields.iter().zip(names.iter()).zip(types.iter()) {
        written.push((field, *name, *ty));
    }
    written.sort_by_key(|it| it.0.position());
    written
}

impl Way {
    fn put(self, name: &str) -> Term {
        match self {
            Way::AsCopy(_name, back) => back.apply(variable(name)),
            _other => variable(name),
        }
    }

    fn name_with(&self, word: &str) -> Result<String, Error> {
        match self {
            Way::AsMember(name) | Way::AsCopy(name, _) => Ok(format!("{name}-{word}")),
            Way::AsItIs => Err(Error::NotDescribedYet),
        }
    }
}

impl<'r, 'a> Member<'r, 'a> {
    /// If the type has both.
    pub(super) fn new(
        ring: Option<&'r InRing>,
        module: Option<&'r ItemPath>,
        ty: DataRef<'a>,
        parameters: &'r [String],
    ) -> Option<Self> {
        Some(Member {
            ring: ring?,
            ty,
            parameters,
            module: module?,
        })
    }

    /// It goes by its type if another member has one of that name.
    pub(super) fn constructor(self, variant: &Variant) -> String {
        let (plain, items) = (plain_name(self.ty, variant), self.ty.item().items());
        for &id in &self.ring.members {
            if let Some(KindRef::Type(other)) = items.find(id).map(|it| it.kind())
                && id != self.ty.id()
                && other
                    .get()
                    .variants()
                    .iter()
                    .any(|it| plain_name(other, it) == plain)
            {
                return format!("{}::{plain}", name_of(self.ty.item().get()));
            }
        }
        String::from(plain)
    }

    /// A variant's value, as a function of its fields.
    pub(super) fn maker(self, variant: &'a Variant, types: &[TypeRef<'a>]) -> Result<Term, Error> {
        let owned = field_names(variant);
        let names: Vec<&str> = owned.iter().map(|name| name.as_str()).collect();

        let written = in_written_order(variant.fields(), &names, types);
        let (mut value, mut pairs) = (Term::global(self.module, &self.constructor(variant)), 0u32);
        for (_, name, ty) in written {
            value = value.apply(self.way_in(variant, ty, &mut pairs)?.put(name));
        }
        Ok(lambdas(&names, value))
    }

    /// `pairs` counts the variant's so far.
    fn way_in(self, variant: &Variant, ty: TypeRef<'a>, pairs: &mut u32) -> Result<Way, Error> {
        let (mut pieces, mut done) = (self.pieces_of(ty), Vec::<Way>::new());
        while let Some(piece) = pieces.pop() {
            let way = match piece {
                Piece::Leaf => Way::AsItIs,
                Piece::Member(it) => Way::AsMember(name_of(it.item().get())),
                Piece::Boxed => continue,
                Piece::List => self.as_list(done.pop().ok_or(Error::NoPlace)?)?,
                Piece::Option => self.as_option(done.pop().ok_or(Error::NoPlace)?)?,
                Piece::Pair => {
                    *pairs = pairs.saturating_add(1);
                    let left = done.pop().ok_or(Error::NoPlace)?;
                    self.as_pair(variant, *pairs, left, done.pop().ok_or(Error::NoPlace)?)
                }
            };
            done.push(way);
        }
        done.pop().ok_or(Error::NoPlace)
    }

    /// Each comes before its arguments.
    fn pieces_of(self, field: TypeRef<'a>) -> Vec<Piece<'a>> {
        let (mut pieces, mut pending) = (Vec::new(), vec![field]);
        while let Some(ty) = pending.pop() {
            if self.is_held_by(ty) {
                pieces.push(self.open(ty, &mut pending));
            } else {
                pieces.push(Piece::Leaf);
            }
        }
        pieces
    }

    fn is_held_by(self, ty: TypeRef<'a>) -> bool {
        let mut pending = vec![ty];
        while let Some(part) = pending.pop() {
            if let Piece::Member(_) = self.open(part, &mut pending) {
                return true;
            }
        }
        false
    }

    /// Adds its arguments, the first last. antt refuses another type of one of these names, unless it has the
    /// same values.
    fn open(self, ty: TypeRef<'a>, pending: &mut Vec<TypeRef<'a>>) -> Piece<'a> {
        let (piece, count) = match ty.head_ref() {
            HeadRef::Named(it) if self.ring.members.contains(&it.id()) => return Piece::Member(it),
            HeadRef::Named(it) if !matches!(it.item().krate(), "alloc" | "core") => {
                return Piece::Leaf;
            }
            HeadRef::Named(it) if it.item().name() == "Box" => (Piece::Boxed, 1),
            HeadRef::Named(it) if it.item().name() == "Vec" => (Piece::List, 1),
            HeadRef::Named(it) if it.item().name() == "Option" => (Piece::Option, 1),
            HeadRef::Plain(Head::Array) => (Piece::List, 1),
            HeadRef::Plain(Head::Tuple) if ty.children().len() == 2 => (Piece::Pair, 2),
            _ => return Piece::Leaf,
        };
        for index in (0..count).rev() {
            pending.extend(ty.children().nth(index));
        }
        piece
    }

    fn as_list(self, inner: Way) -> Result<Way, Error> {
        let name = inner.name_with("list")?;
        let cons = self
            .cite(&name, "cons")
            .apply(inner.put("this-first"))
            .apply(variable("this-rest"));
        let both = vec![
            self.cite(&name, "nil"),
            lambdas(&["this-first", "this-rest"], cons)
        ];
        Ok(self.copied(
            name,
            &[("nil", 0), ("cons", 2)],
            call(word("from_list"), both),
        ))
    }

    fn as_option(self, inner: Way) -> Result<Way, Error> {
        let name = inner.name_with("option")?;
        let present = self.cite(&name, "some").apply(inner.put("this-first"));
        let both = vec![self.cite(&name, "none"), lambdas(&["this-first"], present)];
        Ok(self.copied(
            name,
            &[("none", 0), ("some", 1)],
            call(word("from_option"), both),
        ))
    }

    fn as_pair(self, variant: &Variant, number: u32, left: Way, right: Way) -> Way {
        let mut name = name_of(self.ty.item().get());
        if self.ty.get().is_enum() {
            name = format!("{name}-{}", variant.name());
        }
        name = if number > 1 {
            format!("{name}-pair-{number}")
        } else {
            format!("{name}-pair")
        };

        let made = self
            .cite(&name, "make")
            .apply(left.put("this-first"))
            .apply(right.put("this-second"));
        let written = word("from_pair").apply(lambdas(&["this-first", "this-second"], made));
        self.copied(name, &[("make", 2)], written)
    }

    /// This also checks all that a clause may cite of the copy.
    fn copied(self, name: String, constructors: &[(&str, usize)], written: Term) -> Way {
        let (mut parts, mut all) = (Vec::new(), Vec::new());
        for part in ["view", "back", "view-back"] {
            parts.push(self.applied(self.cite(&name, part)));
        }
        parts.push(written);
        parts.push(word("refl"));

        for &(last, count) in constructors {
            all.push((format!("{name}-{last}"), count));
        }
        let is_data = are_its_constructors(
            self.applied(Term::global(self.module, &name)),
            self.module,
            &all,
        );
        Way::AsCopy(
            name,
            Term::let_in("_", is_data, call(word("copied"), parts)),
        )
    }

    fn cite(self, copy: &str, part: &str) -> Term {
        Term::global(self.module, &format!("{copy}-{part}"))
    }

    fn applied(self, mut term: Term) -> Term {
        for name in self.parameters {
            term = term.apply(Term::project(variable(&format!("{name}-type")), "Value"));
        }
        for (module, name) in &self.ring.more_arguments {
            term = term.apply(Term::global(module, name));
        }
        term
    }
}

fn plain_name<'v>(ty: DataRef<'_>, variant: &'v Variant) -> &'v str {
    if ty.get().is_enum() {
        variant.name()
    } else {
        "make"
    }
}
