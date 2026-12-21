// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Which entries mention which definitions.
//!
//! A pass that moves or takes apart one function's arguments must visit every call of it. Asking
//! here for the entries that mention it costs less than walking the whole library once for each
//! function, which costs the number of functions times the number of entries.

use std::collections::{HashMap, HashSet};

use std::rc::Rc;

use crate::emit::Library;
use crate::syntax::{Arg, Clause, Defn, Entry, Pattern, QName, Sort, Term};

type Args = [Arg<Rc<Term>>];

#[derive(Default)]
pub struct Users {
    /// for each name, the entries with a Term::Def of it in their type or clauses
    of: HashMap<QName, HashSet<QName>>,
    /// for each entry, what it mentioned when it was last read
    read: HashMap<QName, HashSet<QName>>,
}

impl Users {
    pub fn of_library(lib: &Library) -> Users {
        let mut users = Users::default();
        for q in lib.entries.keys() {
            users.refresh(lib, q);
        }
        users
    }

    /// Call after entry q was written, added or removed: reads it again, or forgets it if gone.
    pub fn refresh(&mut self, lib: &Library, q: &QName) {
        if let Some(old) = self.read.remove(q) {
            for g in old {
                if let Some(users) = self.of.get_mut(&g) {
                    users.remove(q);
                }
            }
        }
        let Some(e) = lib.entries.get(q) else {
            return;
        };
        let mut heads = HashSet::new();
        heads_of_entry(e, &mut heads);
        for g in &heads {
            self.of.entry(g.clone()).or_default().insert(q.clone());
        }
        self.read.insert(q.clone(), heads);
    }

    /// Does entry f mention g?
    pub fn mentions(&self, f: &QName, g: &QName) -> bool {
        self.read.get(f).is_some_and(|heads| heads.contains(g))
    }

    /// What entry f mentions, in no order.
    pub fn mentioned_by(&self, f: &QName) -> impl Iterator<Item = &QName> {
        self.read.get(f).into_iter().flatten()
    }

    /// The entries that mention g (g itself among them if it does), in no order.
    pub fn any_order(&self, g: &QName) -> Vec<QName> {
        self.of
            .get(g)
            .map(|users| users.iter().cloned().collect())
            .unwrap_or_default()
    }

    /// The entries of the library's order that mention g, in that order.
    pub fn in_order(&self, lib: &Library, g: &QName) -> Vec<QName> {
        match self.of.get(g) {
            Some(users) => lib
                .order
                .iter()
                .filter(|q| users.contains(*q))
                .cloned()
                .collect(),
            None => Vec::new(),
        }
    }
}

/// Every name at the head of a Term::Def in an entry: in its type and, for a function, in its
/// clauses' telescopes, dot patterns and bodies. Constructors and projection patterns do not count.
pub(crate) fn heads_of_entry(e: &Entry, out: &mut HashSet<QName>) {
    heads_of_term(&e.ty, out);
    if let Defn::Function(cs) = &e.defn {
        cs.iter().for_each(|c| heads_of_clause(c, out));
    }
}

fn heads_of_clause(c: &Clause, out: &mut HashSet<QName>) {
    fn pattern(p: &Pattern, out: &mut HashSet<QName>) {
        match p {
            Pattern::Dot(t) => heads_of_term(t, out),
            Pattern::Con(_, ps) => ps.iter().for_each(|a| pattern(&a.value, out)),
            _ => {}
        }
    }
    c.tel.iter().for_each(|b| heads_of_term(&b.ty, out));
    c.pats.iter().for_each(|p| pattern(&p.value, out));
    if let Some(b) = &c.body {
        heads_of_term(b, out);
    }
}

pub(crate) fn heads_of_term(t: &Term, out: &mut HashSet<QName>) {
    let args = |xs: &Args, out: &mut HashSet<QName>| {
        xs.iter().for_each(|a| heads_of_term(&a.value, out));
    };
    match t {
        Term::Def(f, xs) => {
            if !out.contains(f) {
                out.insert(f.clone());
            }
            args(xs, out);
        }
        Term::Var(_, xs) | Term::Con(_, xs) | Term::Meta(_, xs) => args(xs, out),
        Term::Lam(_, _, b) => heads_of_term(b, out),
        Term::Pi(a, _, b) => {
            heads_of_term(&a.value, out);
            heads_of_term(b, out);
        }
        Term::PatLam(clauses, xs) => {
            clauses.iter().for_each(|c| heads_of_clause(c, out));
            args(xs, out);
        }
        Term::Sort(Sort::Set(l) | Sort::Prop(l)) => heads_of_term(l, out),
        Term::Sort(_) | Term::Lit(_) | Term::Unknown => {}
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const DUMP: &str = include_str!("../fixtures/copies/dumps/UseInnerOpen.dump");

    #[test]
    fn an_entry_written_again_is_listed_under_what_it_mentions_now() {
        let mut lib = Library::parse(DUMP).unwrap();
        let mut users = Users::of_library(&lib);
        let named = |lib: &Library, text: &str| -> QName {
            lib.order
                .iter()
                .find(|q| &*q.text == text)
                .unwrap_or_else(|| panic!("no entry {text}"))
                .clone()
        };
        let v = named(&lib, "UseInnerOpen.v");
        let get = named(&lib, "Boxes.Box.get");
        let b0 = named(&lib, "UseInnerOpen.b0");
        // v is 'get b0' at the type ℕ
        assert!(users.in_order(&lib, &get).contains(&v));
        assert!(users.in_order(&lib, &b0).contains(&v));
        let listed = users.in_order(&lib, &get);
        let places: Vec<usize> = listed
            .iter()
            .map(|q| lib.order.iter().position(|o| o == q).unwrap())
            .collect();
        assert!(places.windows(2).all(|w| w[0] < w[1]));
        // v is given b0's entry, which mentions neither get nor b0
        let other = lib.entries[&b0].clone();
        lib.entries.insert(v.clone(), other);
        users.refresh(&lib, &v);
        assert!(!users.any_order(&get).contains(&v));
        assert!(!users.any_order(&b0).contains(&v));
        lib.entries.remove(&v);
        users.refresh(&lib, &v);
        assert!(lib.order.iter().all(|g| !users.any_order(g).contains(&v)));
    }
}
