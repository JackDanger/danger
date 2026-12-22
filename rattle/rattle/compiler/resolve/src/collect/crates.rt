// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `extern crate`, which names one of the crates that the build provides.

use super::{Collector, bind};
use crate::Error;
use crate::attributes::find_only;
use crate::error::Outcome;
use crate::names::{ExternCrate, Namespace, Target};
use base::{ItemId, Name};
use syntax::{Attribute, Expr, ExprKind, Ident, Item};
use types::Visibility;

impl<'a, 's> Collector<'a, 's> {
    /// In the root, it also gives every module that name, and the macros that `#[macro_use]` asks for.
    pub(super) fn collect_crate(
        &mut self,
        module: ItemId,
        item: Item<'s>,
        name: Ident<'s>,
        alias: Ident<'s>,
        visibility: Visibility,
    ) -> Outcome<()> {
        let root = match name.as_str() {
            "self" if alias.as_str() != "self" => self.names.root(),
            other => self
                .outer
                .given_crate(other)
                .ok_or((name.span(), Error::UnknownName))?,
        };
        if alias.as_str() != "_" {
            bind(
                &mut self.names,
                module,
                alias,
                &[Namespace::Types],
                Target::Module(root),
                visibility,
            )?;
        }

        let is_in_root = module == self.names.root();
        let (has_all_macros, macros) = match find_only(item.attributes(), "macro_use")? {
            Some(it) if !is_in_root || root == module => {
                return Err((it.name().span(), Error::MisplacedAttribute));
            }
            // That name may stand for `std`, which has more.
            Some(it) if name.as_str() == "alloc" && it.arguments().is_empty() => (
                false,
                vec![Name::new("format"), Name::new("vec")],
            ),
            Some(it) => (it.arguments().is_empty(), self.listed_macros(root, it)?),
            None => (false, Vec::new()),
        };
        if is_in_root {
            self.found.crates.push(ExternCrate {
                name: Name::new(alias.as_str()),
                root,
                has_all_macros,
                macros,
            });
        }
        Ok(())
    }

    fn listed_macros(&self, root: ItemId, attribute: Attribute<'s>) -> Outcome<Vec<Name>> {
        if attribute.value().is_some() {
            return Err((attribute.name().span(), Error::MalformedAttribute));
        }

        let (listed, mut names) = (attribute.arguments(), Vec::new());
        for index in 0..listed.len() {
            let name = word_in(listed.element(index)).ok_or((
                attribute.name().span(),
                Error::MalformedAttribute,
            ))?;
            if self
                .outer
                .get(root, name.as_str(), Namespace::Macros)
                .is_none()
            {
                return Err((name.span(), Error::UnknownName));
            }
            names.push(Name::new(name.as_str()));
        }
        Ok(names)
    }
}

fn word_in<'s>(expr: Expr<'s>) -> Option<Ident<'s>> {
    match expr.kind() {
        ExprKind::Path(path) => path.as_ident(),
        _ => None,
    }
}
