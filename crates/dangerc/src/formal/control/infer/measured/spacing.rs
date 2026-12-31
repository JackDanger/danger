//! Pool the distances between two reservations of the same worker set.
//! A sampled distance is only a conjecture. The ordinary induction check
//! quantifies over distinct members, even ones absent from the short runs.
use super::{Arith, Atom, BTreeMap, BTreeSet, Fact, Halt, Order, Search, Val, Who, Word, ROWS};

impl Search<'_, '_> {
    pub(in super::super) fn spacing(&self, numbers: &BTreeSet<u64>) -> Result<Vec<Fact>, Halt> {
        let mut out = Vec::new();
        let system = self.system;
        let mut tried = 0;
        for (set, shape) in system.world.procs.iter().enumerate() {
            if !shape.symbolic || !self.goals.iter().any(|g| g.expr.iter().filter(|t| t.is(&shape.name)).count() >= 2) {
                continue;
            }
            let slots: Vec<_> = system.state.slots.iter().filter(|s| s.set == set).collect();
            let Some(first) = slots.first() else { continue };
            for (name, value) in &first.locals {
                let Val::Int { signed: false, t } = value else { continue };
                if *t == first.index || name.starts_with("__") || !self.goals.iter().any(|g| g.expr.iter().any(|t| t.is(name))) {
                    continue;
                }
                if tried == 4 {
                    return Ok(out);
                }
                tried += 1;
                let width = self.terms.width(*t);
                let mask = u64::MAX >> (64 - width);
                let mut rows = Vec::new();
                let mut active = BTreeSet::new();
                let mut seen = BTreeMap::new();
                for state in self.reached.iter().take(ROWS) {
                    let mut row = Vec::new();
                    for slot in &slots {
                        if state.get(slot.exists).is_none_or(|v| v.word() != 1) {
                            continue;
                        }
                        let Some(Val::Int { t, .. }) = slot.locals.get(name) else { continue };
                        let (Some(pc), Some(v)) = (state.get(slot.pc), state.get(*t)) else { continue };
                        let (pc, v) = (pc.word(), v.word());
                        if seen.insert(pc, v).is_some_and(|old| old != v) {
                            active.insert(pc);
                        }
                        row.push((pc, v));
                    }
                    rows.push((state, row));
                }
                self.meter.charge((rows.len() * slots.len() * 16) as u64)?;
                // Exclude positions before allocation and after the local dies.
                let away: Vec<_> = seen.keys().filter(|p| !active.contains(p)).copied().collect();
                if active.is_empty() || away.len() > 8 {
                    continue;
                }
                let guard = |role| away.iter().map(move |pc| Atom::Here(role, *pc, true));
                let mut gap = None;
                for (_, row) in &rows {
                    for (pos, (pc, a)) in row.iter().enumerate() {
                        if !active.contains(pc) {
                            continue;
                        }
                        for (other, b) in &row[..pos] {
                            if active.contains(other) {
                                let d = (a.wrapping_sub(*b) & mask).min(b.wrapping_sub(*a) & mask);
                                gap = Some(d.min(gap.unwrap_or(d)));
                            }
                        }
                    }
                }
                let who = Who::Any(set);
                let local = |role| Word::Local(role, name.clone());
                if let Some(k) = gap.filter(|k| *k > 0 && numbers.contains(k)) {
                    let apart = |x| Atom::Compare(Order::Ge, Word::Op(Arith::Minus, Box::new(x), Box::new(local(0))), Word::Number(k));
                    out.push(Fact::new(vec![who, who], vec![], guard(0).chain(guard(1)).chain([apart(local(1))]).collect()));

                    // A fresh reservation has to be separated from all old ones.
                    // Look for a shared frontier that stays ahead by at least k.
                    for (global, v) in system.state.globals.iter().take(8) {
                        let Val::Int { t, signed: false } = v else { continue };
                        if self.terms.width(*t) != width || super::hidden(system, global) {
                            continue;
                        }
                        let ahead = rows.iter().all(|(state, row)| row.iter().all(|(pc, x)| {
                            !active.contains(pc) || state.get(*t).is_some_and(|g| g.word().checked_sub(*x).is_some_and(|d| d >= k))
                        }));
                        if ahead {
                            let end = Word::Global(global.clone());
                            for atom in [Atom::Compare(Order::Lt, local(0), end.clone()), apart(end)] {
                                out.push(Fact::new(vec![who], vec![], guard(0).chain([atom]).collect()));
                            }
                        }
                    }
                }
                for (pname, pt, _) in &system.params {
                    if !self.goals.iter().any(|g| g.expr.iter().any(|t| t.is(pname))) {
                        continue;
                    }
                    if !matches!(system.world.constants.get(pname), Some(Val::Int { signed: false, .. })) {
                        continue;
                    }
                    let pwidth = self.terms.width(*pt);
                    let mut holds = true;
                    let mut seen_pair = false;
                    for (state, row) in &rows {
                        let Some(raw_k) = state.get(*pt).map(|v| v.word()) else {
                            holds = false;
                            break;
                        };
                        if pwidth > width && (raw_k & mask) != raw_k {
                            holds = false;
                            break;
                        }
                        let kv = raw_k & mask;
                        for (pos, (pc, a)) in row.iter().enumerate() {
                            if !active.contains(pc) {
                                continue;
                            }
                            for (other, b) in &row[..pos] {
                                if active.contains(other) {
                                    if kv > 0 {
                                        seen_pair = true;
                                    }
                                    let d = (a.wrapping_sub(*b) & mask).min(b.wrapping_sub(*a) & mask);
                                    if d < kv {
                                        holds = false;
                                        break;
                                    }
                                }
                            }
                            if !holds {
                                break;
                            }
                        }
                        if !holds {
                            break;
                        }
                    }
                    if !holds || !seen_pair {
                        continue;
                    }
                    let k_word = if pwidth == width {
                        Word::Param(pname.clone())
                    } else if pwidth < width {
                        Word::Wide(Box::new(Word::Param(pname.clone())), width)
                    } else {
                        Word::Sized(Box::new(Word::Param(pname.clone())), width)
                    };
                    let apart = |x| Atom::Compare(Order::Ge, Word::Op(Arith::Minus, Box::new(x), Box::new(local(0))), k_word.clone());
                    out.push(Fact::new(vec![who, who], vec![], guard(0).chain(guard(1)).chain([apart(local(1))]).collect()));
                    for (global, v) in system.state.globals.iter().take(8) {
                        let Val::Int { t, signed: false } = v else { continue };
                        if self.terms.width(*t) != width || super::hidden(system, global) {
                            continue;
                        }
                        let ahead = rows.iter().all(|(state, row)| {
                            let Some(raw_k) = state.get(*pt).map(|v| v.word()) else { return false };
                            if pwidth > width && (raw_k & mask) != raw_k {
                                return false;
                            }
                            let kv = raw_k & mask;
                            row.iter().all(|(pc, x)| {
                                !active.contains(pc) || state.get(*t).is_some_and(|g| g.word().checked_sub(*x).is_some_and(|d| d >= kv))
                            })
                        });
                        if ahead {
                            let end = Word::Global(global.clone());
                            for atom in [Atom::Compare(Order::Le, local(0), end.clone()), apart(end)] {
                                out.push(Fact::new(vec![who], vec![], guard(0).chain([atom]).collect()));
                            }
                        }
                    }
                }
            }
        }
        Ok(out)
    }
}
