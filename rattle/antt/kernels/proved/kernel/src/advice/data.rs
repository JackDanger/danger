// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What antt's grammar of faces refuses beyond what the rules need (theory-data.md, S6 and 17.3).
use super::*;
use crate::decl;
use std::collections::HashSet;

fn shaped(it: bool) {
    if !it {
        refuse(INVALID_SIGNATURE)
    }
}

fn kids(t: T) -> impl Iterator<Item = T> {
    (0..len(t)).map(move |i| kid(t, i))
}

#[derive(Clone, Copy, PartialEq)]
enum Class {
    Term,
    Recursive,
    Dimension,
}

struct Walk<'a> {
    a: &'a mut Advice,
    id: u64,
    scope: Vec<Class>,
    seen: HashSet<(u64, usize)>,
}

impl Walk<'_> {
    fn class(&self, i: usize) -> Class {
        self.scope
            .len()
            .checked_sub(i + 1)
            .map_or(Class::Term, |k| self.scope[k])
    }

    /// Nothing of the declaration occurs, nor a recursive field.
    fn keeps_off(&mut self, t: T, under: usize) {
        stack(self.a);
        tick(self.a, 1);
        match tag(t) {
            BVAR => shaped(
                (aux(t) as usize)
                    .checked_sub(under)
                    .is_none_or(|i| self.class(i) != Class::Recursive),
            ),
            CON | DATA | PATHCON | ELIM | DATA1 | FCOE | TCOE => shaped(aux(t) / PAIR != self.id),
            _ => {}
        }
        if self.seen.insert((
            store::word(t),
            if closed(t) {
                0
            } else {
                under + self.scope.len()
            },
        )) {
            let first = match tag(t) {
                PI | LAMP => 1,
                LET => 2,
                BINDERS.. => 0,
                _ => usize::MAX,
            };
            kids(t)
                .enumerate()
                .for_each(|(i, k)| self.keeps_off(k, under + usize::from(i >= first)));
        }
    }

    fn is_dimension(&self, t: T) -> bool {
        matches!(tag(t), I0 | I1)
            || tag(t) == BVAR && self.class(aux(t) as usize) == Class::Dimension
    }

    fn externals(&mut self, ts: T) {
        for t in kids(ts) {
            shaped(
                !self.is_dimension(t)
                    && !matches!(tag(t), STAR | TOP | BOT | SYM | CEQ | CAND | COR),
            );
            self.keeps_off(t, 0);
        }
    }

    fn no_symbol(&mut self, phi: T) {
        stack(self.a);
        shaped(tag(phi) != SYM);
        if self.seen.insert((store::word(phi), usize::MAX)) {
            kids(phi).for_each(|k| self.no_symbol(k));
        }
    }

    fn term(&mut self, b: T) {
        stack(self.a);
        let k = |i| kid(b, i);
        match aux(b) as u8 {
            NONE => self.externals(b),
            BVAR => self.externals(k(1)),
            CON => {
                kids(k(1)).for_each(|x| self.term(x));
                shaped(kids(k(2)).all(|r| self.is_dimension(r)));
            }
            LAM => {
                self.scope.push(if aux(k(0)) == 0 {
                    Class::Term
                } else {
                    Class::Dimension
                });
                self.term(k(1));
                self.scope.pop();
            }
            HCOM => {
                self.externals(k(1));
                self.no_symbol(k(4));
                self.term(k(5));
                self.term(k(6));
            }
            FCOE => {
                self.scope.push(Class::Dimension);
                self.externals(k(1));
                self.scope.pop();
                self.term(k(4));
            }
            SPLIT => {
                self.term(k(1));
                self.term(k(3));
            }
            _ => {}
        }
    }
}

/// Of the loader's constructor `c`, whose boundary was read as `system`.
pub fn grammar(a: &mut Advice, d: T, c: T, system: T) {
    let mut faces = HashSet::new();
    for phi in kids(kid(c, 3)) {
        let [r, s] = [0, 1].map(|i| (tag(kid(phi, i)), aux(kid(phi, i))));
        shaped(r != s && faces.insert((r.min(s), r.max(s))));
    }
    if !faces.is_empty() {
        tick(a, decl::dims(c) as u64);
        let mut scope = Vec::from_iter(kids(kid(c, 0)).map(|f| {
            if aux(f) == 0 {
                Class::Term
            } else {
                Class::Recursive
            }
        }));
        scope.resize(scope.len() + decl::dims(c), Class::Dimension);
        Walk {
            a,
            id: aux(d),
            scope,
            seen: HashSet::new(),
        }
        .term(system);
    }
}
