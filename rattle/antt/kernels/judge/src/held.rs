// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Proposition symbols and the sets of them that hold (sealed.md).

use crate::data::any_node;
use crate::globals::{Body, Def, Globals, SymId, Symbol};
use crate::hash::Map;
use crate::limit::{Limit, Meter, No, Res, limit, want};
use crate::machine::Machine;
use crate::term::{Builder, List, Node, Pen, Terms, Tm};
use std::sync::atomic::Ordering::Relaxed;

/// A set of symbols that is closed under the order, named by its greatest members: equal sets have one id in a task.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Held(pub u32);

impl Held {
    pub const NONE: Held = Held(0);
}

pub struct SymbolInfo {
    number: u32,
    /// what the symbol entails, itself too: bit k of the row [j, bits] is the symbol of number 32 j + k; in the order of j
    below: Box<[[u32; 2]]>,
}

/// The symbols of a text ψ ::= Υ p | ⊤ | ψ ∧ ψ.
fn conjunction(g: &Globals, psi: Tm) -> Res<Vec<SymId>> {
    let mut all = Vec::new();
    let other = any_node(&g.terms, psi, &mut Default::default(), |n| match n {
        Node::Sym(p) => {
            all.push(p);
            false
        }
        n => !matches!(n, Node::Top | Node::And(..)),
    });
    want(!other, "InvalidSeal")?;
    Ok(all)
}

/// For the rows of all that they entail.
fn charge(g: &Globals, meter: &mut Meter, all: &[SymId]) {
    all.iter()
        .for_each(|&q| meter.tick(1 + g.symbol_info(q).below.len() as u64 / 16));
}

pub fn install_symbol(g: &Globals, meter: &mut Meter, symbol: &Symbol) -> Res {
    let mut bound = conjunction(g, symbol.bound)?;
    charge(g, meter, &bound);
    let number = (g.next_symbol.0)
        .try_update(Relaxed, Relaxed, |n| n.checked_add(1))
        .unwrap_or_else(|_| limit(Limit::Ids));
    // (the later first, so that what they entail is passed over)
    bound.sort_unstable_by_key(|&q| std::cmp::Reverse(q));
    let mut below = match bound[..] {
        [p, ref others @ ..] if others.iter().all(|&q| g.entails(p, q)) => {
            g.symbol_info(p).below.to_vec()
        }
        _ => {
            let mut span = Span::default();
            bound.iter().for_each(|&q| _ = span.add(g.symbol_info(q)));
            let mut rows = Vec::from_iter(span.0.into_iter().map(<[u32; 2]>::from));
            rows.sort_unstable();
            rows
        }
    };
    // (its number is above theirs)
    match below.last_mut() {
        Some(row) if row[0] == number / 32 => row[1] |= 1 << (number % 32),
        _ => below.push([number / 32, 1 << (number % 32)]),
    }
    let below = below.into();
    (symbol.derived).get_or_init(|| Box::new(SymbolInfo { number, below }));
    Ok(())
}

pub fn install_seal(g: &Globals, pen: &mut Pen, meter: &mut Meter, def: &Def) -> Res {
    let Node::Sub(_, psi, _) = g.terms.node(def.ty) else {
        return Err(No("InvalidSeal"));
    };
    let face = conjunction(g, psi)?;
    charge(g, meter, &face);
    let face = g.assume_all(&mut g.terms.build(pen), face);
    def.face.store(face.0, Relaxed);
    Ok(())
}

impl Globals {
    fn symbol_info(&self, p: SymId) -> &SymbolInfo {
        self.symbol(p).derived.get().expect("an installed symbol")
    }

    pub fn greatest(&self, held: Held) -> impl Iterator<Item = SymId> {
        self.terms.list(List(held.0)).iter().map(|&p| SymId(p))
    }

    pub fn entails(&self, p: SymId, q: SymId) -> bool {
        let (p, q) = (self.symbol_info(p), self.symbol_info(q).number);
        let row = p.below.binary_search_by_key(&(q / 32), |row| row[0]);
        row.is_ok_and(|at| p.below[at][1] >> (q % 32) & 1 == 1)
    }

    /// The least set that holds them all. Besides itself a symbol entails earlier ones alone.
    pub fn assume_all(&self, b: &mut Builder, mut all: Vec<SymId>) -> Held {
        if all.len() > 1 {
            all.sort_unstable_by_key(|&p| std::cmp::Reverse(p));
            let mut span = Span::default();
            all.retain(|&p| span.add(self.symbol_info(p)));
            all.reverse();
        }
        Held(b.list(&Vec::from_iter(all.iter().map(|p| p.0))).0)
    }
}

/// About so many rows of sets are kept written out.
const ROOM: usize = 1 << 21;

/// A set written out, in rows as those of [`SymbolInfo`].
#[derive(Default)]
pub struct Span(Map<u32, u32>);

impl Span {
    fn has(&self, p: &SymbolInfo) -> bool {
        let bits = self.0.get(&(p.number / 32));
        bits.is_some_and(|bits| bits >> (p.number % 32) & 1 == 1)
    }

    /// Adds what the symbol entails. False: it was there.
    fn add(&mut self, p: &SymbolInfo) -> bool {
        let new = !self.has(p);
        if new {
            (p.below.iter()).for_each(|&[j, bits]| *self.0.entry(j).or_default() |= bits);
        }
        new
    }
}

impl Machine<'_> {
    pub fn symbol_holds(&mut self, held: Held, q: SymId) -> bool {
        let g = self.g;
        match *self.terms.list(List(held.0)) {
            ref few if few.len() <= 4 => few.iter().any(|&p| g.entails(SymId(p), q)),
            _ => {
                if !self.spans.contains_key(&held) || cfg!(antt_plain_way) {
                    let mut span = Span::default();
                    for p in g.greatest(held) {
                        let below = g.symbol_info(p).below.iter().map(|row| row[1].count_ones());
                        self.meter.tick(8 + u64::from(below.sum::<u32>()) / 16);
                        span.add(g.symbol_info(p));
                    }
                    if self.spans.len() * span.0.len() > ROOM {
                        self.spans.clear();
                    }
                    self.spans.insert(held, span);
                }
                self.spans[&held].has(g.symbol_info(q))
            }
        }
    }

    /// Whether all of `part` holds.
    pub fn includes(&mut self, held: Held, part: Held) -> bool {
        let (g, key) = (self.g, [u64::from(part.0) << 32 | u64::from(held.0)]);
        let all = |m: &mut Self| g.greatest(part).all(|q| m.symbol_holds(held, q));
        match self.terms.list(List(part.0)).len() {
            _ if held == part => true,
            ..=4 => all(self),
            wide => {
                if self.included.get(key) == 0 || cfg!(antt_plain_way) {
                    self.meter.tick(wide as u64 / 16);
                    let it = all(self);
                    self.included.put(key, 1 + u64::from(it));
                }
                self.included.get(key) == 2
            }
        }
    }

    pub fn join(&mut self, a: Held, b: Held) -> Held {
        if a == b || a == Held::NONE || b == Held::NONE {
            return Held(a.0.max(b.0));
        }
        let (g, key) = (self.g, [u64::from(a.0) << 32 | u64::from(b.0)]);
        if self.joined.get(key) == 0 || cfg!(antt_plain_way) {
            let all = Vec::from_iter(g.greatest(a).chain(g.greatest(b)));
            self.meter.tick(64 * all.len() as u64);
            let both = self
                .terms
                .build(&mut self.pen)
                .again([6, a.0, b.0], |pen| g.assume_all(pen, all).0);
            self.joined.put(key, both.into());
        }
        Held(self.joined.get(key) as u32)
    }
}

impl Def {
    /// The type of a reference: of a sealed constant, the base of its subtype.
    pub fn reference_type(&self, terms: &Terms) -> Tm {
        match (self.body, terms.node(self.ty)) {
            (Body::Sealed, Node::Sub(a, ..)) => a,
            _ => self.ty,
        }
    }

    /// Of a sealed constant: the symbols under which it opens.
    pub fn face(&self) -> Held {
        Held(self.face.load(Relaxed))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    #[test]
    fn no_number_of_a_symbol_is_given_twice() {
        let (g, meter) = (Globals::new(1 << 20), &mut Meter::default());
        let bound = g.terms.build(&mut Pen::default()).mk(Node::Top);
        let mut install = || {
            let (rank, derived) = Default::default();
            let it = Symbol {
                bound,
                rank,
                derived,
            };
            install_symbol(&g, meter, &it)
        };
        g.next_symbol.0.store(u32::MAX - 1, Relaxed);
        assert!(install().is_ok());
        let met = catch_unwind(AssertUnwindSafe(install));
        assert!(met.is_err_and(|it| it.downcast_ref() == Some(&Limit::Ids)));
    }
}
