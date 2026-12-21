// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What each module of a check imports ([`super::LibraryChecked::imports`]).

use crate::hash::Map;

/// By module, the modules that it imports. There are far more imports than modules, so each import is a number.
#[derive(Clone, Default)]
pub struct Imports {
    names: Vec<String>,
    numbers: Map<String, u32>,
    /// by number; `None`: the module is imported, and its own imports are not stated
    of: Vec<Option<Box<[u32]>>>,
}

/// The imports of one module.
#[derive(Clone)]
pub struct Imported<'a>(&'a [String], std::slice::Iter<'a, u32>);

impl<'a> Iterator for Imported<'a> {
    type Item = &'a String;

    fn next(&mut self) -> Option<&'a String> {
        Some(&self.0[*self.1.next()? as usize])
    }
}

impl Imports {
    pub fn get(&self, module: &str) -> Option<Imported<'_>> {
        self.at(*self.numbers.get(module)?)
    }

    /// The modules for which `keep` holds, in the order of their names.
    pub fn sorted_where(
        &self,
        keep: impl Fn(&String) -> bool,
    ) -> std::vec::IntoIter<(&String, Imported<'_>)> {
        let all = self.numbers.sorted_where(keep);
        Vec::from_iter(all.filter_map(|(name, &k)| Some((name, self.at(k)?)))).into_iter()
    }

    pub fn insert(&mut self, module: &str, imports: &[String]) {
        let imports = imports.iter().map(|it| self.number(it)).collect();
        self.set(module, imports);
    }

    #[cfg(test)]
    pub(crate) fn remove(&mut self, module: &str) {
        let k = self.number(module);
        self.of[k as usize] = None;
    }

    fn at(&self, k: u32) -> Option<Imported<'_>> {
        Some(Imported(&self.names, self.of[k as usize].as_ref()?.iter()))
    }

    pub(super) fn number(&mut self, name: &str) -> u32 {
        if let Some(&k) = self.numbers.get(name) {
            return k;
        }
        let k = u32::try_from(self.names.len()).expect("fewer than 2^32 modules");
        self.names.push(name.to_string());
        self.numbers.insert(name.to_string(), k);
        self.of.push(None);
        k
    }

    /// `imports`: by [`Imports::number`].
    pub(super) fn set(&mut self, module: &str, imports: Box<[u32]>) {
        let k = self.number(module);
        self.of[k as usize] = Some(imports);
    }
}

impl PartialEq for Imports {
    fn eq(&self, other: &Imports) -> bool {
        let (mut a, mut b) = (self.sorted_where(|_| true), other.sorted_where(|_| true));
        a.all(|(name, its)| b.next().is_some_and(|it| name == it.0 && its.eq(it.1)))
            && b.next().is_none()
    }
}
