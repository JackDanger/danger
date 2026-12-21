// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! For the build that lowers at once: what a value came to is read under no symbol that the value does not hold, and
//! names no variable that the value does not name.

use crate::globals::SymId;
use crate::hash::Set;
use crate::held::Held;
use crate::machine::Machine;
use crate::value::*;
use std::sync::atomic::Ordering::Relaxed;

/// So many objects are looked at, on each side.
const LOOKS: u32 = 256;

impl Machine<'_> {
    /// The symbols under which the object itself is read. None: no symbol matters to it.
    fn held_at(&self, v: Val) -> Option<Held> {
        use Kind::*;
        let kind = (v.tag() >= Tag::Con).then(|| self.kind(v))?;
        match kind {
            Subst => Some(Held((self.part(v, 0).0 >> 1) as u32)),
            Asked => Some(Lenv::of(self.part(v, 3)).held()),
            Entry if self.aux(v) == 2 => Some(Lenv::of(self.part(v, 1)).held()),
            Entry => Some(Held::NONE),
            _ if v.flags() & SYM == 0 => None,
            ElimPart | DataPart | RecordPart | PathConPart | Data | Record | PathCon | Rigid
            | Call | Op => Some(Lenv::of(self.part(v, 0)).held()),
            _ if kind.is_closure() => Some(Lenv::of(self.part(v, 0)).held()),
            _ => Some(Held::NONE),
        }
    }

    /// Some part is read under a symbol that these do not entail. What stands under a face may hold the face's symbols.
    fn leaks(&self, v: Val, allowed: &[SymId], left: &mut u32) -> bool {
        let (mut work, mut seen) = (vec![v], Set::default());
        while let Some(v) = work.pop().filter(|_| *left > 0) {
            let Some(held) = self.held_at(v).filter(|_| seen.insert(v.payload())) else {
                continue;
            };
            *left -= 1;
            let entailed = |q| allowed.iter().any(|&p| self.g.entails(p, q));
            if !self.g.greatest(held).all(entailed) {
                return true;
            }
            let parts = self.parts(v);
            let faces = match self.kind(v) {
                Kind::HComType | Kind::FHCom | Kind::HCom | Kind::StuckHCom | Kind::Cap => 4,
                Kind::Box => 3,
                Kind::Sub => 1,
                _ => parts.len(),
            };
            work.extend(parts.to(faces).iter());
            for k in (faces..parts.len()).step_by(2) {
                let (mut more, mut face) = (allowed.to_vec(), vec![parts.get(k)]);
                while let Some(c) = face.pop().filter(|_| *left > 0) {
                    *left -= 1;
                    match c.as_imm() {
                        Some((Imm::Symbol, p)) => more.push(SymId(p)),
                        _ if c.tag() == Tag::Obj => face.extend(self.parts(c).iter()),
                        _ => {}
                    }
                }
                if self.leaks(parts.get(k + 1), &more, left) {
                    return true;
                }
            }
        }
        false
    }

    /// The variables of terms, and the other variables from `EXACT` on, that the words of a value reach. None: too
    /// many words. `opened`: of a thunk that has its value, that is what every reader reads.
    fn variables(&self, v: Val, opened: bool) -> Option<(Vec<Val>, bool)> {
        let far = atom_bit(EXACT);
        let (mut work, mut seen) = (vec![(v, Vec::new())], Set::default());
        let (mut all, mut moved) = (Vec::new(), false);
        while let Some((v, mut bound)) = work.pop() {
            if v.flags() & (OPEN | far) == 0 {
                continue;
            }
            let Some(kind) = self.kind_of(v) else {
                let dimension = || v.atom().filter(|_| v.tag() == Tag::Dim);
                let atom = match v.tag() {
                    Tag::Imm | Tag::Dim => v.as_imm().map_or_else(dimension, |imm| Some(imm.1)),
                    _ => None,
                };
                all.extend(atom.is_some_and(|x| !bound.contains(&x)).then_some(v));
                continue;
            };
            if !seen.insert((v.payload(), bound.clone())) {
                continue;
            }
            if seen.len() > LOOKS as usize {
                return None;
            }
            let mut parts = self.parts(v);
            match kind {
                Kind::Thunk | Kind::Put | Kind::Moved if opened && self.cell(v) != Val::NONE => {
                    work.push((self.cell(v), bound));
                    continue;
                }
                Kind::Var => all.push(v),
                Kind::Asked => moved = parts.get(1) != Val::NONE,
                Kind::Moved | Kind::DimClo => {
                    moved = true;
                    let put = self.entries(self.subst_of(parts.get(1)));
                    let outside = bound.clone();
                    for (x, to) in put {
                        work.push((to, outside.clone()));
                        bound.push(x);
                    }
                    bound.extend((kind == Kind::DimClo).then_some(self.aux(v)));
                    parts = parts.to(1);
                }
                _ => {}
            }
            let named = parts.iter().filter(|p| p.flags() & (OPEN | far) != 0);
            work.extend(named.map(|p| (p, bound.clone())));
        }
        Some((all, moved))
    }

    /// After a substitution a variable has another word, and is known by its level.
    fn names_no_more(&self, of: Val, to: Val) {
        if to.flags() & (OPEN | atom_bit(EXACT)) == 0 {
            return;
        }
        let (Some((named, moved)), Some((held, _))) =
            (self.variables(of, false), self.variables(to, true))
        else {
            return;
        };
        let level = |v: Val| (v.tag() == Tag::Var).then(|| self.aux(v));
        let same = |x: Val, y: Val| {
            x.payload() == y.payload() || moved && level(x).is_some() && level(x) == level(y)
        };
        let more = held
            .into_iter()
            .find(|&x| !named.iter().any(|&y| x.tag() == y.tag() && same(x, y)));
        assert!(
            more.is_none(),
            "it names a variable that its owner does not: {:?} {:?} {more:?}",
            self.kind(of),
            self.kind_of(to)
        );
    }

    /// `of`: the value, or `NONE` for a closed text, which is read under `and`.
    fn holds_no_more(&self, of: Val, and: Held, to: Val) {
        if to.flags() & SYM == 0 || self.g.next_symbol.0.load(Relaxed) == 0 {
            return;
        }
        let mut allowed = Vec::from_iter(self.g.greatest(and));
        if !self.leaks(to, &allowed, &mut { LOOKS }) {
            return;
        }
        let (mut work, mut seen) = (vec![of], Set::default());
        while let Some(v) = work.pop() {
            if let Some(held) = self.held_at(v).filter(|_| seen.insert(v.payload())) {
                allowed.extend(self.g.greatest(held));
                work.extend(self.parts(v).iter());
            }
            if seen.len() > LOOKS as usize {
                return;
            }
        }
        let leaks = self.leaks(to, &allowed, &mut { LOOKS });
        assert!(!leaks, "it holds a symbol that its owner does not");
    }

    /// What `kept` asserts of the flags, exactly, as far as the looks go.
    pub(crate) fn audit(&self, of: Val, and: Held, to: Val) {
        self.holds_no_more(of, and, to);
        if of != Val::NONE {
            self.names_no_more(of, to);
        }
    }
}
