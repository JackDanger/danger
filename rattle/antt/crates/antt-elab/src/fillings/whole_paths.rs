// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The whole path of a name of another module, for a name that the file can write in no other way.

pub(super) struct WholePaths {
    /// what the file's own scope covers
    own_scope: crate::message::OwnScope,
}

impl WholePaths {
    pub(super) fn of(
        req: &super::Request<'_>,
        toks: &crate::token::Tokens,
        cst: &crate::cst::Cst,
        mounts: &antt_text::show::Mounts,
    ) -> Self {
        WholePaths {
            own_scope: crate::message::OwnScope::of_a_text(req.text, toks, cst, &[]).among(mounts),
        }
    }

    /// `name` of `module` as the file writes it, behind `package.` where its own scope covers the library's name.
    pub(super) fn to(&self, module: &str, name: &str) -> String {
        let mut path = crate::message::Import::of(module, name);
        self.own_scope.spell(&mut path);
        let whole = format!("{}.{name}", path.path);
        match path.behind_package {
            true => crate::names::written_behind_package(&whole),
            false => crate::names::written(&whole).into_owned(),
        }
    }
}
