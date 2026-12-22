// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Holds antt to the bytes of a folder that the caller has hashed.

use std::collections::BTreeMap;
use std::ops::Range;
use std::sync::Arc;
use std::sync::OnceLock;

use antt_elab::message::WhyNot;
use antt_elab::plugin::Plugins;
use antt_elab::project as antt;
use antt_elab::session::Child;
use antt_elab::session::Kept;
use antt_elab::session::ModuleText;
use antt_elab::session::Modules;
use antt_elab::session::ProjectModules;
use antt_text::show::Mounts;

/// A library's files, one after another.
pub(crate) struct Texts {
    all: String,
    modules: BTreeMap<String, Range<usize>>,
}

impl Texts {
    /// `paths` has blanks between them, and `bytes` a zero after each file.
    pub(crate) fn new(library: &str, paths: &str, bytes: &[u8]) -> Option<Texts> {
        let (mut modules, mut start) = (BTreeMap::new(), 0);
        for path in paths.split_ascii_whitespace() {
            let end = start + bytes[start..].iter().position(|it| *it == 0)?;
            let name = format!("{library}.{}", path.strip_suffix(".antt")?.replace('/', "."));
            let name = name.strip_suffix(".Lib").unwrap_or(&name);
            if modules.insert(name.to_string(), start..end).is_some() {
                return None;
            }
            start = end + 1;
        }
        let all = std::str::from_utf8(bytes).ok()?.to_string();
        (start == all.len()).then_some(Texts { all, modules })
    }

    pub(crate) fn modules(&self) -> impl Iterator<Item = &String> {
        self.modules.keys()
    }

    fn of(&self, module: &str) -> Option<&str> {
        Some(&self.all[self.modules.get(module)?.clone()])
    }
}

#[derive(Clone, Default)]
pub(crate) struct Hashed {
    pub(crate) libraries: BTreeMap<String, Arc<Texts>>,
    /// The first module whose file has changed. antt may go on without one, so this fails the check.
    changed: Arc<OnceLock<String>>,
}

impl Hashed {
    pub(crate) fn intact(&self) -> Result<(), String> {
        self.changed.get().map_or(Ok(()), |name| Err(has_changed(name)))
    }

    pub(crate) fn over(&self, inner: ProjectModules) -> Over {
        let hashed = self.clone();
        Over { inner, hashed }
    }

    /// The module's text, if it is a hashed file's. It fails unless the folder still has a file for just those.
    fn text(&self, name: &str, has_file: bool) -> Result<Option<&str>, String> {
        let Some(texts) = name.split('.').next().and_then(|it| self.libraries.get(it)) else {
            return Ok(None);
        };
        let text = texts.of(name);
        if text.is_some() != has_file {
            return Err(self.note_change(name));
        }
        Ok(text)
    }

    fn note_change(&self, name: &str) -> String {
        _ = self.changed.set(name.to_string());
        has_changed(name)
    }
}

fn has_changed(module: &str) -> String {
    format!("the file of `{module}` has changed since this step began")
}

pub(crate) struct Over {
    inner: ProjectModules,
    hashed: Hashed,
}

/// `mark` keeps its default, so that antt asks for each text. Every other method has to be passed on.
impl Modules for Over {
    fn read(&mut self, name: &str) -> Result<ModuleText, String> {
        let read = self.inner.read(name);
        let hashed = self.hashed.text(name, read.is_ok())?;
        let text = read?;
        if hashed.is_some_and(|it| *it != *text.src) {
            return Err(self.hashed.note_change(name));
        }
        Ok(text)
    }

    fn no_module(&mut self, name: &str) -> Option<String> {
        let why = self.inner.no_module(name);
        self.hashed.text(name, why.is_none()).err().or(why)
    }

    fn resolve(&mut self, from: Option<&str>, import: &str) -> Result<String, String> {
        self.inner.resolve(from, import)
    }

    fn resolve_or_why(&mut self, from: Option<&str>, import: &str) -> Result<String, WhyNot> {
        self.inner.resolve_or_why(from, import)
    }

    fn may_begin_with(&mut self, from: &str) -> Option<Arc<[String]>> {
        self.inner.may_begin_with(from)
    }

    fn mounts(&mut self, from: &str) -> Mounts {
        self.inner.mounts(from)
    }

    fn children_given(&mut self, name: &str) -> Option<Vec<Child>> {
        self.inner.children_given(name)
    }

    fn named_whole(&mut self, name: &str) -> Result<String, String> {
        self.inner.named_whole(name)
    }

    fn wants_its_text(&mut self, name: &str) -> bool {
        self.inner.wants_its_text(name)
    }

    fn kept(&mut self) -> Option<&mut Kept> {
        self.inner.kept()
    }

    fn project(&self) -> Option<(&antt::Project, Option<usize>)> {
        self.inner.project()
    }

    fn names_are_fixed(&self) -> bool {
        self.inner.names_are_fixed()
    }

    fn plugins(&self) -> Plugins {
        self.inner.plugins()
    }
}
