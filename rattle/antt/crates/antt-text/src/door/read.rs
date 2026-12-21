// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms and signatures, from bytes that are not believed.

use super::{Bytes, numbered};
use crate::hashed::Map;
use antt_terms::Globals;
use antt_terms::data::{ConSig, DataSig, FieldSig, SortSig};
use antt_terms::globals::ItemRef;
use antt_terms::level::{Level, LevelParam};
use antt_terms::record::RecordSig;
use antt_terms::syntax::{
    Args, ConRef, DataId, DefId, Draft, Fields, Ix, LevelArgs, LevelId, Lit, Name, SortRef, Terms,
    Tm, TmId, Written,
};

/// What one connection has told.
#[derive(Default)]
pub(crate) struct Told {
    names: Vec<Name>,
    levels: Vec<LevelId>,
    /// equal lists of levels are one
    lists: Map<Box<[LevelId]>, LevelArgs>,
}

pub(crate) struct Reader<'a, 'r> {
    pub(crate) bytes: Bytes<'a>,
    pub(crate) told: &'r mut Told,
    /// the kernel's item for one of the elaborator's
    pub(crate) ours: &'r dyn Fn(ItemRef) -> Option<ItemRef>,
    /// The declaration that is being read, by both ids: its constructors' boundaries name it.
    pub(crate) own: Option<(u32, DataId)>,
    pub(crate) nodes: Vec<TmId>,
    /// Of terms that may be open: the parameter for a level blank.
    pub(crate) open: Option<&'a dyn Fn(u32) -> u32>,
    pub(crate) shares: Option<&'r mut Shares>,
}

/// What the definitions that are read one after another share: equal nodes, but for a root, what stands directly under a binder, a field's
/// type and all above those. A sealed constant shares those too with the type of its holder, which was read just before. What is shared inside
/// one item follows its bytes alone, as [`Terms::add`] asks, so that its cost does not turn on what was read before. It serves one session, with no scratch region open.
#[derive(Default)]
pub struct Shares {
    /// by a sum of the node, with the last item that took it; of two with one sum, the first
    nodes: Map<u32, (TmId, u32)>,
    of_the_last_type: Map<Tm, TmId>,
    levels: Map<Box<[LevelId]>, LevelArgs>,
    args: Map<Box<[TmId]>, Args>,
    fields: Map<Box<[(Name, TmId)]>, Fields>,
    items: u32,
    /// of the item in hand
    own: Vec<bool>,
    above_own: bool,
    /// the item's new nodes, and those of its new runs that later nodes may share
    draft: Draft,
    new_args: New<TmId, Args>,
    new_fields: New<(Name, TmId), Fields>,
    above_new: bool,
}

type New<T, R> = Vec<(Box<[T]>, R)>;
type Runs<'a, T, R> = (&'a mut Map<Box<[T]>, R>, &'a mut New<T, R>);

/// The run that is kept for `of`, or a new one, which is kept under its draft's handles till the item is written.
fn drafted<T: Copy + Eq + std::hash::Hash, R: Copy>(
    kept: Option<Runs<'_, T, R>>,
    of: Vec<T>,
    make: impl FnOnce(&[T]) -> R,
) -> R {
    let Some((kept, new)) = kept else {
        return make(&of);
    };
    kept.get(&of[..]).copied().unwrap_or_else(|| {
        let made = make(&of);
        kept.insert(of[..].into(), made);
        new.push((of.into(), made));
        made
    })
}

/// The new runs go, and come again under their final handles if the item was written.
fn settle<T: Copy + Eq + std::hash::Hash, R>(
    (kept, new): Runs<'_, T, R>,
    written: Option<(impl Fn(T) -> T, impl Fn(R) -> R)>,
) {
    for (mut of, made) in new.drain(..) {
        kept.remove(&of);
        if let Some((entry, run)) = &written {
            of.iter_mut().for_each(|it| *it = entry(*it));
            kept.insert(of, run(made));
        }
    }
}

fn sum(node: Tm) -> u32 {
    use std::hash::BuildHasher;
    (antt_terms::store::FixedState::default().hash_one(node) >> 32) as u32
}

impl Shares {
    fn settle(&mut self, at: Option<Written>) {
        let args = at.map(|at| (move |t| at.tm(t), move |r| at.args(r)));
        settle((&mut self.args, &mut self.new_args), args);
        let fields = at.map(|at| (move |(f, t)| (f, at.tm(t)), move |r| at.fields(r)));
        settle((&mut self.fields, &mut self.new_fields), fields);
    }

    /// Marks the nodes of the definition `b` that are its own by what holds them, and gives the number of its type's, and its kind.
    fn mark(&mut self, mut b: Bytes<'_>) -> Option<(usize, u8)> {
        let own = &mut self.own;
        own.clear();
        let nodes = b.small()? as usize;
        (nodes <= b.0.len()).then_some(())?;
        own.resize(nodes, false);
        let mut here = 0;
        super::write::skim(
            &mut b,
            own.len() as u32,
            |_, _| (),
            |bound| match bound {
                Some(back) => own[here - back as usize] = true,
                None => here += 1,
            },
        )?;
        (0..b.small()?).try_for_each(|_| b.bytes().map(drop))?;
        let kind = (b.number::<u128>()?, b.byte()?).1;
        let ty = b.small()? as usize;
        *own.get_mut(ty)? = true;
        if kind == 0 {
            *own.get_mut(b.small()? as usize)? = true;
        }
        Some((ty, kind))
    }
}

/// In what [`open_nodes`] gives, blank k is an `ExtApp` of the metavariable of this number plus k, two indices that say how many of the first variables it shares and how
/// many it skips, and a term for each further entry of its context.
pub const FIRST_BLANK: u32 = 1 << 30;

/// Nodes that may hold blanks, for display. None for a node that names what `g` does not hold.
pub fn open_nodes(
    g: &Globals,
    bytes: &[u8],
    level_blank: &dyn Fn(u32) -> u32,
) -> Option<Vec<Option<TmId>>> {
    let lacks = std::cell::Cell::new(false);
    let ours = |it: ItemRef| {
        let has = match it {
            ItemRef::Def(d) => g.def(d).is_some(),
            ItemRef::Data(d) => g.data(d).is_some(),
            ItemRef::Record(r) => g.record(r).is_some(),
        };
        lacks.set(lacks.get() || !has);
        Some(it)
    };
    let mut r = Reader {
        bytes: Bytes(bytes),
        told: &mut Told::default(),
        ours: &ours,
        own: None,
        nodes: Vec::new(),
        open: Some(level_blank),
        shares: None,
    };
    let (ts, mut out) = (g.terms(), Vec::<Option<TmId>>::new());
    let mut bad = crate::hashed::Set::new();
    for _ in 0..r.bytes.number::<u32>()? {
        let node = r.node(g)?;
        let t = ts.add(node);
        let mut is_bad = lacks.take();
        ts.each_child(t, &mut |c| is_bad |= bad.contains(&c));
        if is_bad {
            bad.insert(t);
        }
        r.nodes.push(t);
        out.push((!is_bad).then_some(t));
    }
    Some(out)
}

/// The nodes of a tactic's task, as they stand.
pub fn task_nodes(g: &Globals, bytes: &[u8]) -> Option<Vec<TmId>> {
    let mut r = Reader {
        bytes: Bytes(bytes),
        told: &mut Told::default(),
        ours: &|it| Some(it),
        own: None,
        nodes: Vec::new(),
        open: Some(&|k| 65536 + k),
        shares: None,
    };
    for _ in 0..r.bytes.number::<u32>()? {
        let node = r.node(g)?;
        r.nodes.push(g.terms().add(node));
    }
    Some(r.nodes)
}

impl<'a> Reader<'a, '_> {
    pub(crate) fn text(&mut self) -> Option<&'a str> {
        std::str::from_utf8(self.bytes.bytes()?).ok()
    }

    pub(crate) fn list<T>(
        &mut self,
        mut one: impl FnMut(&mut Self) -> Option<T>,
    ) -> Option<Vec<T>> {
        let len: usize = self.bytes.number()?;
        (len <= self.bytes.0.len()).then_some(())?;
        (0..len).map(|_| one(self)).collect()
    }

    fn name(&mut self, ts: &Terms) -> Option<Name> {
        let at: usize = self.bytes.number()?;
        if at == self.told.names.len() {
            let new = ts.name(self.text()?);
            self.told.names.push(new);
        }
        self.told.names.get(at).copied()
    }

    fn level(&mut self) -> Option<Level> {
        let n = self.bytes.number()?;
        let mut params: Vec<(LevelParam, u64)> =
            self.list(|r| Some((LevelParam(r.bytes.number()?), r.bytes.number()?)))?;
        if let Some(blank) = self.open {
            let blanks = params.iter_mut().filter(|it| it.0.0 >= 65536);
            blanks.for_each(|it| it.0.0 = blank(it.0.0 - 65536));
            params.sort();
        }
        Level::from_summands(n, &params)
    }

    fn level_id(&mut self, ts: &Terms) -> Option<LevelId> {
        let at: usize = self.bytes.number()?;
        if at == self.told.levels.len() {
            let new = ts.level(self.level()?);
            self.told.levels.push(new);
        }
        self.told.levels.get(at).copied()
    }

    fn level_args(&mut self, ts: &Terms) -> Option<LevelArgs> {
        let all = self.list(|r| r.level_id(ts))?;
        let kept = (self.shares.as_mut()).map_or(&mut self.told.lists, |it| &mut it.levels);
        Some(kept.get(&all[..]).copied().unwrap_or_else(|| {
            let made = ts.level_args(&all);
            kept.insert(all.into(), made);
            made
        }))
    }

    pub(crate) fn def(&mut self) -> Option<DefId> {
        match (self.ours)(numbered(0, self.bytes.number()?))? {
            ItemRef::Def(d) => Some(d),
            _ => None,
        }
    }

    /// a declaration, and a place in it
    fn data(&mut self) -> Option<(DataId, u32)> {
        let id = self.bytes.number()?;
        let data = match (self.own, (self.ours)(numbered(1, id))) {
            (Some((theirs, ours)), _) if theirs == id => ours,
            (_, Some(ItemRef::Data(x))) => x,
            _ => return None,
        };
        Some((data, self.bytes.number()?))
    }

    fn child(&mut self) -> Option<TmId> {
        let at = self.nodes.len().checked_sub(self.bytes.small()? as usize)?;
        if let Some(shares) = &mut self.shares {
            shares.above_own |= shares.own.get(at)?;
            shares.above_new |= self.nodes.get(at)?.is_scratch();
        }
        self.nodes.get(at).copied()
    }

    fn args(&mut self, ts: &Terms) -> Option<Args> {
        let all = self.list(Self::child)?;
        let Some(it) = &mut self.shares else {
            return Some(ts.args(&all));
        };
        let kept = (!it.above_own).then_some((&mut it.args, &mut it.new_args));
        let run = drafted(kept, all, |all| ts.draft_args(&mut it.draft, all));
        it.above_new |= run.is_scratch();
        Some(run)
    }

    /// [`Reader::nodes`] of a definition, which share. `holds`: it holds the body of the next; `sealed`: it is that one.
    pub(crate) fn shared_nodes(&mut self, g: &Globals, [holds, sealed]: [bool; 2]) -> Option<()> {
        let (ts, bytes) = (g.terms(), Bytes(self.bytes.0));
        let shares = self.shares.as_mut()?;
        let (ty, kind) = shares.mark(bytes)?;
        let sealed = sealed && kind == 2;
        shares.items += 1;
        if !sealed {
            shares.of_the_last_type.clear();
        }
        // (what an item left that was not written)
        shares.draft.clear();
        (shares.above_own, shares.above_new) = (false, false);
        shares.settle(None);
        self.nodes.clear();
        for at in 0..self.room(ts)? {
            let node = self.node(g)?;
            let shares = self.shares.as_mut()?;
            shares.own[at] |= std::mem::take(&mut shares.above_own);
            let had = match (std::mem::take(&mut shares.above_new), shares.own[at]) {
                (true, _) => None,
                (_, true) => sealed
                    .then(|| shares.of_the_last_type.remove(&node))
                    .flatten(),
                _ => (shares.nodes.get_mut(&sum(node)))
                    .filter(|it| it.1 != shares.items && ts.get(it.0) == node)
                    .map(|it| std::mem::replace(it, (it.0, shares.items)).0),
            };
            (self.nodes).push(had.unwrap_or_else(|| ts.draft(&mut shares.draft, node)));
        }
        let shares = self.shares.as_mut()?;
        let written = ts.write_draft(&mut shares.draft);
        shares.settle(Some(written));
        for (at, t) in self.nodes.iter_mut().enumerate() {
            let new = t.is_scratch();
            *t = written.tm(*t);
            if shares.own[at] && holds && at <= ty {
                shares.of_the_last_type.entry(ts.get(*t)).or_insert(*t);
            } else if new && !shares.own[at] {
                shares
                    .nodes
                    .entry(sum(ts.get(*t)))
                    .or_insert((*t, shares.items));
            }
        }
        Some(())
    }

    /// How many nodes follow. If the arena has no room for them it refuses before any is written, so that one large item does not fill it for those that follow.
    fn room(&mut self, ts: &Terms) -> Option<usize> {
        use antt_terms::store::{Resource, ResourceLimitExceeded};
        use antt_terms::syntax::{ArenaFull, ArenaTable};
        let (nodes, room) = (self.bytes.small()? as usize, ts.shared().capacity().nodes);
        if ts.final_lengths()[0] + nodes > room {
            let (table, entries) = (ArenaTable::Nodes, room as u64);
            std::panic::resume_unwind(Box::new(ResourceLimitExceeded {
                resource: Resource::TermArena(ArenaFull::Table { table, entries }),
                bytes: 0,
                limit: entries,
                steps: 0,
            }));
        }
        Some(nodes)
    }

    pub(crate) fn nodes(&mut self, g: &Globals) -> Option<()> {
        self.nodes.clear();
        let _turn = g.terms().one_turn();
        for _ in 0..self.room(g.terms())? {
            let node = self.node(g)?;
            self.nodes.push(g.terms().add(node));
        }
        Some(())
    }

    fn node(&mut self, g: &Globals) -> Option<Tm> {
        let ts = g.terms();
        let sort = |(data, sort)| SortRef { data, sort };
        let con = |(data, con)| ConRef { data, con };
        Some(match self.bytes.byte()? {
            0 => Tm::Var(Ix(self.bytes.number()?)),
            1 => Tm::Def(self.def()?, self.level_args(ts)?),
            4 => Tm::Type(self.level_id(ts)?),
            tag @ (8 | 9) => {
                let all = self.list(|r| Some((r.name(ts)?, r.child()?)))?;
                let fields = match &mut self.shares {
                    None => ts.fields(&all),
                    Some(it) => {
                        let kept = (!it.above_own).then_some((&mut it.fields, &mut it.new_fields));
                        let run = drafted(kept, all, |all| ts.draft_fields(&mut it.draft, all));
                        it.above_new |= run.is_scratch();
                        run
                    }
                };
                if tag == 8 {
                    Tm::RecTy(fields)
                } else {
                    Tm::Rec(fields)
                }
            }
            10 => Tm::Proj(self.child()?, self.name(ts)?),
            11 => Tm::DataTy(sort(self.data()?), self.level_args(ts)?),
            12 => Tm::Con(con(self.data()?), self.args(ts)?),
            13 => Tm::Elim(sort(self.data()?), self.level_args(ts)?),
            14 => Tm::PathCon(con(self.data()?), self.level_args(ts)?),
            15 => match (self.ours)(numbered(2, self.bytes.number()?))? {
                ItemRef::Record(r) => Tm::RecordTy(r, self.level_args(ts)?),
                _ => return None,
            },
            48 => {
                let ext = g.natives().registry().get(self.text()?)?.0;
                let bytes = self.bytes.bytes()?.into();
                Tm::Lit(ts.lit(Lit { ext, bytes }).0)
            }
            49 => Tm::CofSym(self.def()?),
            2 => Tm::Let(self.name(ts)?, self.child()?, self.child()?, self.child()?),
            3 => Tm::The(self.child()?, self.child()?),
            5 => Tm::Pi(self.name(ts)?, self.child()?, self.child()?),
            6 => Tm::Lam(self.name(ts)?, self.child()?),
            7 => Tm::App(self.child()?, self.child()?),
            16 => Tm::IType,
            17 => Tm::I0,
            18 => Tm::I1,
            19 => Tm::CofType,
            20 => Tm::CofEq(self.child()?, self.child()?),
            21 => Tm::CofAnd(self.child()?, self.child()?),
            22 => Tm::CofOr(self.child()?, self.child()?),
            23 => Tm::CofTop,
            24 => Tm::CofBot,
            25 => Tm::PrfType(self.child()?),
            26 => Tm::Prf,
            27 => Tm::Bind(self.name(ts)?, self.child()?),
            28 => Tm::ILam(self.name(ts)?, self.child()?),
            29 => Tm::CLam(self.name(ts)?, self.child()?),
            30 => Tm::LamP(self.child()?, self.child()?),
            31 => Tm::Ext(self.name(ts)?, self.child()?),
            32 => Tm::ExtBody(self.child()?, self.child()?),
            33 => Tm::ExtLam(self.name(ts)?, self.child()?),
            35 => Tm::SubTy(self.child()?, self.child()?, self.child()?),
            36 => Tm::InS(self.child()?),
            37 => Tm::OutS(self.child()?),
            39 => Tm::Coe(self.child()?, self.child()?, self.child()?, self.child()?),
            40 => Tm::FCoe(self.child()?, self.child()?, self.child()?, self.child()?),
            43 => Tm::V(self.child()?, self.child()?, self.child()?, self.child()?),
            34 => Tm::ExtApp(self.args(ts)?),
            38 => Tm::Sys(self.args(ts)?),
            41 => Tm::TCoe(self.args(ts)?),
            42 => Tm::HCom(self.args(ts)?),
            44 => Tm::VIn(self.args(ts)?),
            45 => Tm::VProj(self.args(ts)?),
            46 => Tm::Box(self.args(ts)?),
            47 => Tm::Cap(self.args(ts)?),
            50 => Tm::Spec(self.args(ts)?),
            51 if self.open.is_some() => {
                let id: u32 = self.bytes.number()?;
                let (prefix, skip): (u32, u32) = (self.bytes.number()?, self.bytes.number()?);
                let head = Tm::Meta(antt_terms::syntax::MetaId(FIRST_BLANK.checked_add(id)?));
                let front = [head, Tm::Var(Ix(prefix)), Tm::Var(Ix(skip))].map(|it| ts.add(it));
                Tm::ExtApp(ts.args(&[&front[..], &self.list(Self::child)?].concat()))
            }
            // (a proof that is not written)
            52 if self.open.is_some() => Tm::Prf,
            _ => return None,
        })
    }

    pub(crate) fn term(&mut self) -> Option<TmId> {
        self.nodes.get(self.bytes.number::<usize>()?).copied()
    }

    fn tele(&mut self) -> Option<Vec<(String, TmId)>> {
        self.list(|r| Some((r.text()?.to_string(), r.term()?)))
    }

    /// Sorts and constructors are named after `name`.
    pub(crate) fn data_sig(&mut self, g: &Globals, name: &str) -> Option<DataSig> {
        self.nodes(g)?;
        let strings = |r: &mut Self| r.list(|r| Some(r.text()?.to_string()));
        let (level_names, level, params) = (strings(self)?, self.level()?, self.tele()?);
        let mut k = 0;
        let mut next = || format!("{name}.{}", (k, k += 1).0);
        let sorts = self.list(|r| {
            let (name, indices) = (next(), r.tele()?);
            Some(SortSig { name, indices })
        })?;
        let field = |r: &mut Self| {
            let (kind, name) = (r.bytes.byte()?, r.text()?.to_string());
            Some(match kind {
                0 => FieldSig::Ext {
                    name,
                    ty: r.term()?,
                },
                _ => FieldSig::Rec {
                    name,
                    doms: r.tele()?,
                    sort: r.bytes.number()?,
                    indices: r.list(Self::term)?,
                },
            })
        };
        let cons = self.list(|r| {
            Some(ConSig {
                name: next(),
                fields: r.list(field)?,
                sort: r.bytes.number()?,
                target_indices: r.list(Self::term)?,
                dims: strings(r)?,
                boundary: (r.list(Self::term)?.as_chunks().0.iter())
                    .map(|&[a, b]| (a, b))
                    .collect(),
            })
        })?;
        Some(DataSig {
            level_names,
            level,
            params,
            sorts,
            cons,
        })
    }

    pub(crate) fn record_sig(&mut self, g: &Globals, name: &str) -> Option<RecordSig> {
        self.nodes(g)?;
        Some(RecordSig {
            name: name.to_string(),
            level_names: self.list(|r| Some(r.text()?.to_string()))?,
            level: self.level()?,
            params: self.tele()?,
            fields: self.tele()?,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_few_bytes_make_a_few_nodes() {
        let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
        let before = g.terms().final_lengths()[0];
        assert!(task_nodes(&g, &[1, 51, 0, 0x80, 0x80, 0x80, 0x02, 0, 0]).is_some());
        assert!(g.terms().final_lengths()[0] - before < 8);
        let most = [0xff, 0xff, 0xff, 0xff, 0x0f];
        assert!(task_nodes(&g, &[&[1, 51][..], &most, &[0; 3]].concat()).is_none());
        assert!(Shares::default().mark(Bytes(&most)).is_none());
    }
}
