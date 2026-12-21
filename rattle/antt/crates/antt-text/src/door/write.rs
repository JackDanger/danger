// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms and signatures, as bytes.

use super::{Bytes, Map, number, numbered, part, put};
use antt_terms::data::{DataSig, FieldSig};
use antt_terms::globals::{DefBody, ItemRef};
use antt_terms::level::Level;
use antt_terms::published::Showing;
use antt_terms::record::RecordDecl;
use antt_terms::syntax::{DataId, DefId, Fields, LevelArgs, LevelId, Name, Tm, TmId};
use std::sync::Arc;

pub(super) fn item_in(t: Tm) -> Option<ItemRef> {
    Some(match t {
        Tm::Def(d, _) | Tm::CofSym(d) => ItemRef::Def(d),
        Tm::DataTy(s, _) | Tm::Elim(s, _) => ItemRef::Data(s.data),
        Tm::Con(c, _) | Tm::PathCon(c, _) => ItemRef::Data(c.data),
        Tm::RecordTy(r, _) => ItemRef::Record(r),
        _ => return None,
    })
}

fn tag(t: Tm) -> u8 {
    match t {
        Tm::Var(_) => 0,
        Tm::Def(..) => 1,
        Tm::Type(_) => 4,
        Tm::RecTy(_) => 8,
        Tm::Rec(_) => 9,
        Tm::Proj(..) => 10,
        Tm::DataTy(..) => 11,
        Tm::Con(..) => 12,
        Tm::Elim(..) => 13,
        Tm::PathCon(..) => 14,
        Tm::RecordTy(..) => 15,
        Tm::Lit(_) => 48,
        Tm::CofSym(_) => 49,
        Tm::Let(..) => 2,
        Tm::The(..) => 3,
        Tm::Pi(..) => 5,
        Tm::Lam(..) => 6,
        Tm::App(..) => 7,
        Tm::IType => 16,
        Tm::I0 => 17,
        Tm::I1 => 18,
        Tm::CofType => 19,
        Tm::CofEq(..) => 20,
        Tm::CofAnd(..) => 21,
        Tm::CofOr(..) => 22,
        Tm::CofTop => 23,
        Tm::CofBot => 24,
        Tm::PrfType(..) => 25,
        Tm::Prf => 26,
        Tm::Bind(..) => 27,
        Tm::ILam(..) => 28,
        Tm::CLam(..) => 29,
        Tm::LamP(..) => 30,
        Tm::Ext(..) => 31,
        Tm::ExtBody(..) => 32,
        Tm::ExtLam(..) => 33,
        Tm::SubTy(..) => 35,
        Tm::InS(..) => 36,
        Tm::OutS(..) => 37,
        Tm::Coe(..) => 39,
        Tm::FCoe(..) => 40,
        Tm::V(..) => 43,
        Tm::ExtApp(_) => 34,
        Tm::Sys(_) => 38,
        Tm::TCoe(_) => 41,
        Tm::HCom(_) => 42,
        Tm::VIn(_) => 44,
        Tm::VProj(_) => 45,
        Tm::Box(_) => 46,
        Tm::Cap(_) => 47,
        Tm::Spec(_) => 50,
        // (no kernel is sent such a frame)
        Tm::Meta(_) => 51,
    }
}

fn terms_of(sig: &DataSig) -> Vec<TmId> {
    let mut roots: Vec<_> = sig.params.iter().map(|it| it.1).collect();
    roots.extend(sig.sorts.iter().flat_map(|s| &s.indices).map(|it| it.1));
    for c in &sig.cons {
        for f in &c.fields {
            match f {
                FieldSig::Ext { ty, .. } => roots.push(*ty),
                FieldSig::Rec { doms, indices, .. } => {
                    roots.extend(doms.iter().map(|it| it.1).chain(indices.iter().copied()))
                }
            }
        }
        roots.extend(&c.target_indices);
        roots.extend(c.boundary.iter().flat_map(|&(a, b)| [a, b]));
    }
    roots
}

/// Each node's place in the part in hand. Most nodes were made shortly before the part's newest, and are found by that distance.
#[derive(Default)]
struct Places {
    newest: u32,
    /// the place plus one
    near: Vec<u32>,
    far: Map<TmId, u32>,
    /// none in `far` is nearer
    nearest: usize,
}

impl Places {
    fn get(&self, t: TmId) -> Option<u32> {
        let back = (self.newest - t.index()) as usize;
        match self.near.get(back).and_then(|it| it.checked_sub(1)) {
            None if back >= self.nearest => self.far.get(&t).copied(),
            near => near,
        }
    }

    fn insert(&mut self, t: TmId, place: u32) {
        let back = (self.newest - t.index()) as usize;
        // (at most 16 slots for each node so far, and 4,096)
        if (self.near.len()..16 * (place as usize + 256)).contains(&back) {
            self.near.resize(back + 1, 0);
        }
        match self.near.get_mut(back) {
            Some(it) => *it = place + 1,
            None => {
                self.nearest = self.nearest.min(back);
                self.far.insert(t, place);
            }
        }
    }

    /// Forgets `all`, which are those that it holds.
    fn forget(&mut self, all: &[TmId]) {
        for t in all {
            if let Some(it) = self.near.get_mut((self.newest - t.index()) as usize) {
                *it = 0;
            }
        }
        match self.far.capacity() {
            ..=4096 => self.far.clear(),
            _ => self.far = Map::default(),
        }
        self.nearest = usize::MAX;
    }
}

/// The nodes under `roots`, with names and levels that count from zero, and each root's number.
pub fn nodes_of(over: Showing<'_>, roots: &[TmId]) -> (Vec<u8>, Vec<u32>) {
    let mut w = Writer::default();
    w.nodes(over, roots.iter().copied());
    let numbers = roots
        .iter()
        .map(|t| w.nodes.get(*t).expect("written"))
        .collect();
    (w.out, numbers)
}

/// The declaration as one part on trust that stands alone.
pub fn data_part(over: Showing<'_>, id: DataId, sig: &DataSig) -> Vec<u8> {
    let mut w = Writer::default();
    let (table, id) = number(ItemRef::Data(id));
    w.out.push((part::DEF + table) | part::ON_TRUST);
    put(&mut w.out, id);
    w.data(over, sig);
    w.out
}

/// What follows the tag and the id in the item's part, if that stands alone. `sig`: of a data declaration.
pub fn as_held(over: Showing<'_>, item: ItemRef, sig: Option<&DataSig>) -> Option<Vec<u8>> {
    let (mut w, items) = (Writer::default(), over.items());
    match item {
        ItemRef::Def(d) => {
            let d = items.def(d)?;
            def(&mut w, over, &d.level_names, (d.ty, d.body), d.unfold_rank)
        }
        ItemRef::Data(_) => w.data(over, sig?),
        ItemRef::Record(r) => w.record(over, items.record(r)?),
    }
    Some(w.out)
}

pub(super) fn def(
    w: &mut Writer,
    over: Showing<'_>,
    levels: &[Arc<str>],
    (ty, body): (TmId, DefBody),
    rank: u128,
) {
    let (kind, terms) = match body {
        DefBody::Checked(t) => (0, [Some(ty), Some(t)]),
        DefBody::Assumed => (1, [Some(ty), None]),
        DefBody::Sealed => (2, [Some(ty), None]),
        DefBody::Symbol(bound) => (3, [Some(bound), None]),
        DefBody::Withheld => (4 + u8::from(w.holds), [Some(ty), None]),
    };
    w.nodes(over, terms.into_iter().flatten());
    w.texts(levels.iter().map(|it| &**it));
    put(&mut w.out, rank);
    w.out.push(kind);
    terms.into_iter().flatten().for_each(|t| w.term(t));
}

/// What one connection has been told, and the frame in hand.
#[derive(Default)]
pub(crate) struct Writer {
    pub(crate) out: Vec<u8>,
    names: Map<Name, u32>,
    levels: Map<LevelId, u32>,
    nodes: Places,
    /// the children of the nodes that are under way, each with its place once it has one
    kids: Vec<(TmId, u32)>,
    todo: Vec<(usize, usize)>,
    order: Vec<TmId>,
    /// the items that the frame in hand names
    pub(super) named: Vec<ItemRef>,
    pub(super) symbols: Vec<DefId>,
    /// the face of the sealed constant that it is to check
    pub(super) its_face: Option<DefId>,
    /// the definition that it is to check will hold the body of a seal
    pub(super) holds: bool,
    /// a term to send by reference: what stands past so many binders in the type of that definition
    pub(super) stated: Option<(TmId, DefId, u32)>,
    /// or a literal of an extension that is not enabled
    pub(super) holds_a_blank: bool,
    /// the data declaration that it is to check, which may name itself
    pub(super) own: Option<ItemRef>,
    /// the frame in hand has names and levels of its own
    pub(super) alone: bool,
    /// the reader is a kernel, whose answers hold no names of variables: each after the first is sent as name 0
    pub(super) nameless: bool,
}

/// [`antt_bytes::wire::skim`], with the items as the kernel has them.
pub(super) fn skim(
    b: &mut Bytes<'_>,
    nodes: u32,
    mut named: impl FnMut(ItemRef, bool),
    bound: impl FnMut(Option<u32>),
) -> Option<()> {
    let each = |(table, id), a_symbol| named(numbered(table, id), a_symbol);
    antt_bytes::wire::skim(b, nodes, each, bound)
}

/// The items that a judgment names. `None`: it is no such part, or something follows it.
fn named_in(part: &[u8], named: &mut Vec<ItemRef>, symbols: &mut Vec<DefId>) -> Option<()> {
    let b = &mut Bytes(part);
    (b.byte()? == part::JUDGE).then_some(())?;
    let nodes = b.small()?;
    let each = |it, a_symbol| {
        named.push(it);
        if let (ItemRef::Def(d), true) = (it, a_symbol) {
            symbols.push(d);
        }
    };
    skim(b, nodes, each, |_| ())?;
    for _ in 0..b.small()? {
        named.push(numbered(0, b.small()?));
    }
    (0..b.small()?).try_for_each(|_| b.bytes().map(drop))?;
    let roots = [2, 2, 3].get(usize::from(b.byte()?))?;
    (0..*roots).try_for_each(|_| b.small().map(drop))?;
    b.0.is_empty().then_some(())
}

impl Writer {
    pub(super) fn nameless() -> Writer {
        let nameless = true;
        Writer {
            nameless,
            ..Writer::default()
        }
    }

    /// A judgment that another has written.
    pub(super) fn written(&mut self, part: &[u8]) {
        self.alone = true;
        self.holds_a_blank |= named_in(part, &mut self.named, &mut self.symbols).is_none();
        self.named.sort_unstable();
        self.named.dedup();
        self.out.extend(part);
    }

    /// What was written; names and levels count from 0 again.
    pub(super) fn afresh(&mut self) -> Vec<u8> {
        self.names.clear();
        self.levels.clear();
        self.named.clear();
        self.symbols.clear();
        let out = std::mem::take(&mut self.out);
        self.give_back();
        out
    }

    /// After a large frame, the room that it took.
    pub(super) fn give_back(&mut self) {
        if self.out.capacity() > 1 << 20
            || self.order.capacity() > 1 << 16
            || self.nodes.near.capacity() > 1 << 16
        {
            (self.out, self.named, self.todo, self.kids) = Default::default();
            (self.nodes, self.order) = Default::default();
        }
    }

    pub(crate) fn text(&mut self, s: &str) {
        put(&mut self.out, s.len() as u64);
        self.out.extend(s.as_bytes());
    }

    pub(crate) fn texts<'a>(&mut self, all: impl ExactSizeIterator<Item = &'a str>) {
        put(&mut self.out, all.len() as u64);
        all.for_each(|s| self.text(s));
    }

    fn name(&mut self, over: Showing<'_>, n: Name) {
        let next = self.names.len() as u32;
        let at = *self.names.entry(n).or_insert(next);
        put(&mut self.out, at);
        if at == next {
            self.text(&over.terms().name_str(n));
        }
    }

    fn level(&mut self, l: &Level) {
        let (n, params) = l.summands();
        put(&mut self.out, n);
        put(&mut self.out, params.len() as u64);
        for &(p, k) in params {
            put(&mut self.out, p.0);
            put(&mut self.out, k);
        }
    }

    fn level_id(&mut self, over: Showing<'_>, l: LevelId) {
        let next = self.levels.len() as u32;
        let at = *self.levels.entry(l).or_insert(next);
        put(&mut self.out, at);
        if at == next {
            self.level(&over.terms().get_level(l));
        }
    }

    fn level_args(&mut self, over: Showing<'_>, ls: LevelArgs) {
        put(&mut self.out, ls.len() as u64);
        (0..ls.len()).for_each(|k| self.level_id(over, over.terms().level_arg_id(ls, k)));
    }

    /// All that `roots` reach, children first.
    pub(crate) fn nodes(&mut self, over: Showing<'_>, roots: impl Iterator<Item = TmId>) {
        let ts = over.terms();
        self.nodes.forget(&self.order);
        self.order.clear();
        self.todo.clear();
        self.kids.clear();
        self.kids.extend(roots.map(|t| (t, 0)));
        // (a node is newer than its children)
        self.nodes.newest = self.kids.iter().map(|it| it.0.index()).max().unwrap_or(0);
        let from = self.out.len();
        // the child in hand, the last first, and where its siblings begin
        let (mut at, mut first) = (self.kids.len(), 0);
        loop {
            let (t, here) = if at > first {
                at -= 1;
                let t = self.kids[at].0;
                if let Some(place) = self.nodes.get(t) {
                    self.kids[at].1 = place;
                    continue;
                }
                let Some((_, d, past)) = self.stated.filter(|it| it.0 == t) else {
                    self.todo.push((at, first));
                    first = self.kids.len();
                    ts.each_child(t, &mut |c| self.kids.push((c, 0)));
                    at = self.kids.len();
                    continue;
                };
                self.named.push(ItemRef::Def(d));
                self.out.push(53);
                put(&mut self.out, d.0);
                put(&mut self.out, past);
                (t, self.order.len() as u32)
            } else if let Some(above) = self.todo.pop() {
                let (t, here) = (self.kids[above.0].0, self.order.len() as u32);
                self.node(over, here, ts.get(t), first);
                self.kids.truncate(first);
                (at, first) = above;
                (t, here)
            } else {
                break;
            };
            self.kids[at].1 = here;
            self.nodes.insert(t, here);
            self.order.push(t);
        }
        let end = self.out.len();
        put(&mut self.out, self.order.len() as u64);
        let count = self.out.len() - end;
        self.out[from..].rotate_right(count);
    }

    fn binder(&mut self, over: Showing<'_>, n: Name) {
        match self.nameless && !self.names.is_empty() {
            true => self.out.push(0),
            false => self.name(over, n),
        }
    }

    /// The places of its children stand in `kids` from `next` on.
    fn node(&mut self, over: Showing<'_>, here: u32, t: Tm, mut next: usize) {
        let ts = over.terms();
        self.out.push(tag(t));
        self.named.extend(item_in(t));
        self.holds_a_blank |= matches!(t, Tm::Meta(_));
        let mut child = |w: &mut Writer, c: TmId| {
            assert!(w.kids[next].0 == c);
            put(&mut w.out, here - w.kids[next].1);
            next += 1;
        };
        match t {
            Tm::Var(i) => put(&mut self.out, i.0),
            Tm::Type(l) => self.level_id(over, l),
            Tm::CofSym(d) => {
                self.symbols.push(d);
                put(&mut self.out, d.0)
            }
            Tm::Def(d, ls) => {
                put(&mut self.out, d.0);
                self.level_args(over, ls);
            }
            Tm::RecordTy(r, ls) => {
                put(&mut self.out, r.0);
                self.level_args(over, ls);
            }
            Tm::DataTy(s, ls) | Tm::Elim(s, ls) => {
                put(&mut self.out, s.data.0);
                put(&mut self.out, s.sort);
                self.level_args(over, ls);
            }
            Tm::PathCon(c, ls) => {
                put(&mut self.out, c.data.0);
                put(&mut self.out, c.con);
                self.level_args(over, ls);
            }
            Tm::Con(c, xs) => {
                put(&mut self.out, c.data.0);
                put(&mut self.out, c.con);
                put(&mut self.out, xs.len() as u64);
                (0..xs.len()).for_each(|k| child(self, ts.arg(xs, k)));
            }
            Tm::RecTy(fs) | Tm::Rec(fs) => {
                put(&mut self.out, fs.len() as u64);
                for (x, c) in (0..fs.len()).map(|k| ts.field(fs, k)) {
                    self.name(over, x);
                    child(self, c);
                }
            }
            Tm::Proj(c, x) => {
                child(self, c);
                self.name(over, x);
            }
            Tm::Lit(l) => {
                let l = ts.get_lit(l);
                let name = over.items().natives().name(l.ext);
                self.holds_a_blank |= name.is_none();
                self.text(name.unwrap_or(""));
                put(&mut self.out, l.bytes.len() as u64);
                self.out.extend(&*l.bytes);
            }
            Tm::ExtApp(xs)
            | Tm::Sys(xs)
            | Tm::TCoe(xs)
            | Tm::HCom(xs)
            | Tm::VIn(xs)
            | Tm::VProj(xs)
            | Tm::Box(xs)
            | Tm::Cap(xs)
            | Tm::Spec(xs) => {
                put(&mut self.out, xs.len() as u64);
                (0..xs.len()).for_each(|k| child(self, ts.arg(xs, k)));
            }
            Tm::Let(x, a, b, c) => {
                self.binder(over, x);
                [a, b, c].into_iter().for_each(|c| child(self, c));
            }
            Tm::Pi(x, a, b) => {
                self.binder(over, x);
                [a, b].into_iter().for_each(|c| child(self, c));
            }
            Tm::Lam(x, a)
            | Tm::Bind(x, a)
            | Tm::ILam(x, a)
            | Tm::CLam(x, a)
            | Tm::Ext(x, a)
            | Tm::ExtLam(x, a) => {
                self.binder(over, x);
                child(self, a);
            }
            Tm::PrfType(a) | Tm::InS(a) | Tm::OutS(a) => {
                child(self, a);
            }
            Tm::The(a, b)
            | Tm::App(a, b)
            | Tm::CofEq(a, b)
            | Tm::CofAnd(a, b)
            | Tm::CofOr(a, b)
            | Tm::LamP(a, b)
            | Tm::ExtBody(a, b) => {
                [a, b].into_iter().for_each(|c| child(self, c));
            }
            Tm::SubTy(a, b, c) => {
                [a, b, c].into_iter().for_each(|c| child(self, c));
            }
            Tm::Coe(a, b, c, d) | Tm::FCoe(a, b, c, d) | Tm::V(a, b, c, d) => {
                [a, b, c, d].into_iter().for_each(|c| child(self, c));
            }
            Tm::Meta(m) => {
                put(&mut self.out, m.0);
                self.out.extend([0; 3]);
            }
            Tm::IType | Tm::I0 | Tm::I1 | Tm::CofType | Tm::CofTop | Tm::CofBot | Tm::Prf => {}
        }
    }

    /// a node of the part in hand
    pub(crate) fn term(&mut self, t: TmId) {
        put(&mut self.out, self.nodes.get(t).expect("written"));
    }

    fn terms(&mut self, all: &[TmId]) {
        put(&mut self.out, all.len() as u64);
        all.iter().for_each(|t| self.term(*t));
    }

    fn tele(&mut self, all: &[(String, TmId)]) {
        put(&mut self.out, all.len() as u64);
        for (x, t) in all {
            self.text(x);
            self.term(*t);
        }
    }

    pub(crate) fn data(&mut self, over: Showing<'_>, sig: &DataSig) {
        self.nodes(over, terms_of(sig).into_iter());
        self.texts(sig.level_names.iter().map(|it| &**it));
        self.level(&sig.level);
        self.tele(&sig.params);
        put(&mut self.out, sig.sorts.len() as u64);
        sig.sorts.iter().for_each(|s| self.tele(&s.indices));
        put(&mut self.out, sig.cons.len() as u64);
        for c in &sig.cons {
            put(&mut self.out, c.fields.len() as u64);
            for f in &c.fields {
                match f {
                    FieldSig::Ext { name, ty } => {
                        self.out.push(0);
                        self.text(name);
                        self.term(*ty);
                    }
                    FieldSig::Rec {
                        name,
                        doms,
                        sort,
                        indices,
                    } => {
                        self.out.push(1);
                        self.text(name);
                        self.tele(doms);
                        put(&mut self.out, *sort);
                        self.terms(indices);
                    }
                }
            }
            put(&mut self.out, c.sort);
            self.terms(&c.target_indices);
            self.texts(c.dims.iter().map(|it| &**it));
            let faces: Vec<_> = c.boundary.iter().flat_map(|&(a, b)| [a, b]).collect();
            self.terms(&faces);
        }
    }

    pub(crate) fn record(&mut self, over: Showing<'_>, r: &RecordDecl) {
        let ts = over.terms();
        let tele = |fs: Fields| {
            let named = |(x, t)| (ts.name_str(x).to_string(), t);
            Vec::from_iter((0..fs.len()).map(|k| named(ts.field(fs, k))))
        };
        let (params, fields) = (tele(r.params), tele(r.fields));
        self.nodes(over, params.iter().chain(&fields).map(|it| it.1));
        self.texts(r.level_names.iter().map(|it| &**it));
        self.level(&r.level);
        self.tele(&params);
        self.tele(&fields);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn nothing_follows_a_judgment() {
        let mut part = vec![part::JUDGE, 1, 16, 0, 1, 1, b'l', 1, 0, 0];
        let passes = |part: &[u8]| named_in(part, &mut Vec::new(), &mut Vec::new()).is_some();
        assert!(passes(&part));
        assert!(!passes(&part[..part.len() - 1]));
        part.push(part::NO_BODY);
        assert!(!passes(&part));
    }
}
