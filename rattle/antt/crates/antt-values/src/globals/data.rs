// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is derived from a data declaration whose shape the kernel has admitted (theory-data.md, 17 to 19).

use crate::bitset::BitSet;
use crate::globals::{Con, ConId, Data, DataId, Decl, Field, Globals, ItemId, Tele};
use crate::hash::{Map, Set};
use crate::limit::Meter;
use crate::machine::Machine;
use crate::term::{Binder, Builder, Levels, Name, Node, Pen, Terms, Tm};
use std::sync::OnceLock;

pub struct DataInfo {
    pub sorts: Box<[SortInfo]>,
    /// the types of the parameters, motives and methods, which all eliminators take first
    shared: OnceLock<Tele>,
    pub cons: Box<[ConInfo]>,
    /// no dimension and no index: composition goes through constructors
    pub plain: bool,
    /// no parameter and no index: coercion is the identity
    pub closed: bool,
}

/// Closed types. The eliminator's has one more level parameter, and is made when it is asked for.
pub struct SortInfo {
    pub former_ty: Tm,
    elim_ty: OnceLock<Tm>,
}

pub struct ConInfo {
    /// under the parameters and all earlier fields
    pub fields: Tele,
    pub recs: Box<[Option<RecInfo>]>,
    /// whether the field's type names an earlier field
    pub dependent: Box<[bool]>,
    /// whether a later field's type or the target names the field
    pub named: Box<[bool]>,
    /// under the parameters and the fields
    pub target: Tele,
    pub path: Option<PathInfo>,
}

pub struct RecInfo {
    pub sort: u32,
    pub doms: u32,
    /// under the parameters, all fields and the domains
    pub indices: Tele,
    /// λ ȳ. E ē (x ȳ), under the parameters, each sort's eliminator at its shared arguments, and all fields
    pub hypothesis: Tm,
}

/// Of a constructor with dimensions.
pub struct PathInfo {
    /// closed
    pub ty: Tm,
    /// its end, under the parameters, the fields and the dimensions
    pub target: Tm,
}

pub struct RecordInfo {
    pub former_ty: Tm,
}

/// Π over a telescope. A variable that nothing names has no name, as in an arrow that is written.
fn over(b: &mut Builder, names: &[Name], doms: &[Tm], end: Tm) -> Tm {
    assert_eq!(names.len(), doms.len());
    let named = named_later(b.terms, doms, &[end]);
    (names.iter().zip(doms).zip(named).rev()).fold(end, |cod, ((&x, &dom), named)| {
        b.pi(if named { x } else { Name(0) }, dom, cod)
    })
}

fn variables_in(terms: &Terms, t: Tm) -> BitSet {
    let all = || terms.all_free(t).iter().map(|&x| x as usize).collect();
    terms.exact_mask(t).map_or_else(all, BitSet::word)
}

fn named_later(terms: &Terms, tele: &[Tm], after: &[Tm]) -> Vec<bool> {
    crate::check::named_later(tele, after, |t| variables_in(terms, t))
}

/// As soon as the declaration is in the table.
pub(super) fn install(g: &Globals, pen: &mut Pen, meter: &mut Meter, item: ItemId) {
    match &g.item(item.0).decl {
        Decl::Def(_) | Decl::Symbol(_) => unreachable!(),
        Decl::Record(record) => {
            let mut b = g.terms.build(pen);
            let universe = b.mk(Node::Type(record.universe));
            let former_ty = over(&mut b, &record.names, &record.params, universe);
            record.derived.get_or_init(|| RecordInfo { former_ty });
        }
        Decl::Data(data) => {
            let info = Deriver::new(g, pen, meter, DataId(item.0)).derive();
            data.derived.get_or_init(|| info);
        }
    }
}

impl Machine<'_> {
    pub fn elim_type(&mut self, d: DataId, sort: u32) -> Tm {
        let info = self.data(d).info();
        let cell = &info.sorts[sort as usize].elim_ty;
        if let Some(&known) = cell.get() {
            return known;
        }
        // No task is charged for what the first one makes, and none waits for another with a builder in hand.
        if info.shared.get().is_none() {
            let meter = &mut self.meter.for_all(None);
            let made = Deriver::new(self.g, &mut self.lasting, meter, d).shared();
            info.shared.get_or_init(|| made);
        }
        let (shared, meter) = (info.shared.wait(), &mut self.meter.for_all(None));
        let made = Deriver::new(self.g, &mut self.lasting, meter, d).elim_type(shared, sort);
        *cell.get_or_init(|| made)
    }
}

/// Whether some node of the term that has not been `seen` satisfies the test.
pub fn any_node(
    terms: &Terms,
    t: Tm,
    seen: &mut Set<Tm>,
    mut test: impl FnMut(Node) -> bool,
) -> bool {
    let mut work = Vec::from_iter(seen.insert(t).then_some(t));
    while let Some(t) = work.pop() {
        if test(terms.node(t)) {
            return true;
        }
        work.extend(terms.kids(t).map(|k| k.0).filter(|&k| seen.insert(k)));
    }
    false
}

pub fn spine(terms: &Terms, mut t: Tm) -> (Tm, Vec<Tm>) {
    let mut runs = Vec::new();
    while let Node::App(f, args) = terms.node(t) {
        runs.push(args);
        t = f;
    }
    runs.reverse();
    (t, runs.concat())
}

struct Deriver<'a> {
    g: &'a Globals,
    b: Builder<'a>,
    meter: &'a mut Meter,
    own: DataId,
    data: &'a Data,
    /// the declaration's level parameters
    levels: Levels,
}

/// Where a text is put: the length of the new context, and the position there of each variable of the old one,
/// the outermost first. The parameters stay where they are.
#[derive(Clone)]
struct Place {
    depth: u32,
    params: u32,
    of: Vec<u32>,
}

impl Place {
    fn new(depth: u32, params: u32) -> Place {
        let of = Vec::new();
        Place { depth, params, of }
    }

    /// Under more binders of both contexts.
    fn bound(&self, n: u32) -> Place {
        let mut it = self.deeper(n);
        it.of.extend(self.depth..it.depth);
        it
    }

    /// Under more binders of the new context alone.
    fn deeper(&self, n: u32) -> Place {
        let depth = self.depth + n;
        Place {
            depth,
            ..self.clone()
        }
    }

    fn len(&self) -> u32 {
        self.params + self.of.len() as u32
    }

    fn position(&self, k: u32) -> u32 {
        k.checked_sub(self.params)
            .map_or(k, |j| self.of[j as usize])
    }
}

impl<'a> Deriver<'a> {
    fn new(g: &'a Globals, pen: &'a mut Pen, meter: &'a mut Meter, own: DataId) -> Deriver<'a> {
        let (mut b, data) = (g.terms.build(pen), g.data(own));
        let levels = b.identity(data.levels);
        Deriver {
            g,
            b,
            meter,
            own,
            data,
            levels,
        }
    }

    fn np(&self) -> u32 {
        self.data.params.len() as u32
    }

    fn ns(&self) -> u32 {
        self.data.sorts.len() as u32
    }

    /// The variable at a position, counted from outside.
    fn var(&mut self, depth: u32, position: u32) -> Tm {
        self.b.var(depth - 1 - position)
    }

    fn vars(&mut self, depth: u32, positions: impl IntoIterator<Item = u32>) -> Vec<Tm> {
        let all = Vec::from_iter(positions.into_iter().map(|p| self.var(depth, p)));
        self.meter.tick(all.len() as u64);
        all
    }

    /// The text at its new place. `outer` stands for one more variable, outside those that the place knows.
    fn moved_with(&mut self, t: Tm, at: &Place, outer: Option<Tm>) -> Tm {
        let n = self.g.terms.loose(t);
        if at.depth == at.len() && n <= at.depth {
            return t;
        }
        if n > 64
            && n <= at.len()
            && let Some(copy) = self.copied(t, 0, at, &mut (n as usize / 4))
        {
            return copy;
        }
        let stays = |ix: u32| ix < at.len() && at.depth - at.position(at.len() - 1 - ix) == ix + 1;
        self.meter.tick(n.into());
        let named = variables_in(&self.g.terms, t);
        let used = |ix: u32| named.has(ix as usize);
        if (0..n).all(|ix| !used(ix) || stays(ix)) {
            return t;
        }
        let entry = |ix: u32| match at.len().checked_sub(ix + 1) {
            _ if !used(ix) => self.b.mk(Node::Nat(0)),
            Some(k) => self.var(at.depth, at.position(k)),
            None => outer.expect("a variable of the text"),
        };
        let env = Vec::from_iter((0..n).rev().map(entry));
        match self.g.terms.node(t) {
            Node::Var(_) => env[0],
            _ => self.b.mk(Node::Moved(t, &env)),
        }
    }

    /// The same by writing it anew under `d` binders of its own, unless that takes more than `fuel` nodes.
    fn copied(&mut self, t: Tm, d: u32, at: &Place, fuel: &mut usize) -> Option<Tm> {
        let terms = &self.g.terms;
        if terms.loose(t) <= d {
            return Some(t);
        }
        if let Node::Var(ix) = terms.node(t) {
            return Some(self.var(at.depth + d, at.position(at.len() - 1 - (ix - d))));
        }
        self.meter.probe();
        *fuel = fuel.checked_sub(terms.kids(t).count())?;
        let kids = terms.kids(t).map(|(c, k)| self.copied(c, d + k, at, fuel));
        let kids = kids.collect::<Option<Vec<_>>>()?;
        self.meter.tick(kids.len() as u64);
        Some(self.b.remake(t, &kids))
    }

    fn moved(&mut self, t: Tm, at: &Place) -> Tm {
        self.moved_with(t, at, None)
    }

    fn all_moved(&mut self, ts: &[Tm], at: &Place) -> Vec<Tm> {
        ts.iter().map(|&t| self.moved(t, at)).collect()
    }

    /// The sort at the parameters and these indices.
    fn sort_at(&mut self, sort: u32, depth: u32, indices: &[Tm]) -> Tm {
        let former = Node::Data(self.own, sort, self.levels);
        let former = self.b.mk(former);
        let args = [&self.vars(depth, 0..self.np())[..], indices].concat();
        self.b.app(former, &args)
    }

    /// A telescope at its new place, and the place under it.
    fn tele(&mut self, tele: &[Tm], at: &Place) -> (Vec<Tm>, Place) {
        self.meter.tick(at.of.len() as u64 / 16);
        let (mut out, mut at) = (Vec::new(), at.clone());
        for &t in tele {
            out.push(self.moved(t, &at));
            at.of.push(at.depth);
            at.depth += 1;
        }
        (out, at)
    }

    fn field_type(&mut self, field: &Field, at: &Place) -> Tm {
        match field {
            &Field::Ext(t) => self.moved(t, at),
            Field::Rec {
                doms,
                names,
                sort,
                indices,
            } => {
                let (doms, inner) = self.tele(doms, at);
                let indices = self.all_moved(indices, &inner);
                let end = self.sort_at(*sort, inner.depth, &indices);
                self.named(names, &doms, end)
            }
        }
    }

    fn named(&mut self, names: &[Name], doms: &[Tm], end: Tm) -> Tm {
        (names.iter().zip(doms).rev()).fold(end, |cod, (&x, &dom)| self.b.pi(x, dom, cod))
    }

    /// The domains ȳ of a recursive field x, and `h ē (x ȳ)` under them; h and x are given by position.
    fn over(&mut self, doms: &[Tm], indices: &[Tm], at: &Place, h: u32, x: u32) -> (Vec<Tm>, Tm) {
        let (doms, inner) = self.tele(doms, at);
        let mut args = self.all_moved(indices, &inner);
        let (x, ys) = (
            self.var(inner.depth, x),
            self.vars(inner.depth, at.depth..inner.depth),
        );
        args.push(self.b.app(x, &ys));
        let h = self.var(inner.depth, h);
        (doms, self.b.app(h, &args))
    }

    /// The indices of a sort and an element of it, as a telescope under `depth` variables.
    fn family(&mut self, sort: u32, depth: u32) -> Vec<Tm> {
        let indices = &self.data.sorts[sort as usize].indices;
        let (mut doms, at) = self.tele(indices, &Place::new(depth, self.np()));
        let indices = self.vars(at.depth, depth..at.depth);
        doms.push(self.sort_at(sort, at.depth, &indices));
        doms
    }

    fn shared(&mut self) -> Tele {
        let kappa = self.b.level_param(self.data.levels);
        let kappa = self.b.mk(Node::Type(kappa));
        let mut shared = self.data.params.to_vec();
        for sort in 0..self.ns() {
            let doms = self.family(sort, self.np() + sort);
            let names = [
                &self.data.sorts[sort as usize].names[..],
                &[self.b.name(b"x")],
            ]
            .concat();
            shared.push(self.named(&names, &doms, kappa));
        }
        for (con, c) in self.data.cons.iter().zip(0..) {
            shared.push(self.method(con, c));
        }
        shared.into()
    }

    fn elim_type(&mut self, shared: &[Tm], sort: u32) -> Tm {
        let first = shared.len() as u32;
        let doms = self.family(sort, first);
        let depth = first + doms.len() as u32;
        let (motive, args) = (
            self.var(depth, self.np() + sort),
            self.vars(depth, first..depth),
        );
        let end = self.b.app(motive, &args);
        self.meter.tick(first.into());
        let (own, b) = (&self.data.sorts[sort as usize].names, &mut self.b);
        let x = b.name(b"x");
        let end = over(b, &[&own[..], &[x]].concat(), &doms, end);
        let (params, rest) = shared.split_at(self.data.params.len());
        let end = b.pis(rest, end);
        over(b, &self.data.names, params, end)
    }

    /// Constructor number c at the fields and dimensions that stand at these positions.
    fn built(&mut self, con: &Con, c: u32, depth: u32, at: impl IntoIterator<Item = u32>) -> Tm {
        let (id, own) = (ConId(self.data.first_con.0 + c), self.vars(depth, at));
        if con.dims == 0 {
            return self.b.mk(Node::Con(id, &own));
        }
        let constant = self.b.mk(Node::PathCon(id, self.levels));
        let params = self.vars(depth, 0..self.np());
        self.b.app(constant, &[params, own].concat())
    }

    fn derive(mut self) -> DataInfo {
        let (data, np) = (self.data, self.np());
        let cons = Vec::from_iter(data.cons.iter().map(|con| self.con(con)));
        let universe = self.b.mk(Node::Type(data.universe));
        let mut sorts = Vec::new();
        for sort in &data.sorts {
            self.meter.tick(np.into());
            let family = over(&mut self.b, &sort.names, &sort.indices, universe);
            let former_ty = over(&mut self.b, &data.names, &data.params, family);
            let elim_ty = OnceLock::new();
            sorts.push(SortInfo { former_ty, elim_ty });
        }
        let indexed = data.sorts.iter().any(|s| !s.indices.is_empty());
        DataInfo {
            sorts: sorts.into(),
            shared: OnceLock::new(),
            cons: cons.into(),
            plain: !indexed && data.cons.iter().all(|c| c.dims == 0),
            closed: !indexed && np == 0,
        }
    }

    fn con(&mut self, con: &Con) -> ConInfo {
        let (terms, np, ns, nf) = (&self.g.terms, self.np(), self.ns(), con.fields.len() as u32);
        let (mut fields, mut recs, mut dependent) = (Vec::new(), Vec::new(), Vec::new());
        // the parameters and the external fields so far: among the earlier fields, and among eliminators and all fields
        let (mut at, mut beside) = (Place::new(np, np), Place::new(np + ns + nf, np));
        for (field, k) in con.fields.iter().zip(0..) {
            fields.push(self.field_type(field, &at));
            let earlier = at.len() - np;
            match field {
                &Field::Ext(t) => {
                    dependent.push(terms.mentions(t, 0, earlier));
                    recs.push(None);
                    at.of.push(np + k);
                    beside.of.push(np + ns + k);
                }
                Field::Rec {
                    doms,
                    sort,
                    indices,
                    ..
                } => {
                    let nd = doms.len() as u32;
                    let mut parts = (doms.iter().zip(0..)).chain(indices.iter().map(|e| (e, nd)));
                    dependent.push(parts.any(|(&t, d)| terms.mentions(t, d, d + earlier)));
                    let (_, body) = self.over(doms, indices, &beside, np + sort, np + ns + k);
                    let (under, y) = (at.deeper(nf - k).bound(nd), self.b.name(b"y"));
                    recs.push(Some(RecInfo {
                        sort: *sort,
                        doms: nd,
                        indices: self.all_moved(indices, &under).into(),
                        hypothesis: (0..nd).fold(body, |t, _| self.b.lam(y, Binder::Term, t)),
                    }));
                }
            }
            at.depth += 1;
        }
        let path = (con.dims > 0).then(|| {
            let at = at.deeper(con.dims);
            let indices = self.all_moved(&con.indices, &at);
            let end = self.sort_at(con.sort, at.depth, &indices);
            self.meter.tick(np.into());
            let dims = vec![self.b.mk(Node::Interval); con.dims as usize];
            let ty = over(&mut self.b, &con.names, &[&fields[..], &dims].concat(), end);
            let ty = over(&mut self.b, &self.data.names, &self.data.params, ty);
            PathInfo { ty, target: end }
        });
        let target = self.all_moved(&con.indices, &at);
        ConInfo {
            named: named_later(terms, &fields, &target).into(),
            target: target.into(),
            fields: fields.into(),
            recs: recs.into(),
            dependent: dependent.into(),
            path,
        }
    }

    /// The type of the method of constructor number c, under the parameters, the motives and the earlier methods.
    fn method(&mut self, con: &Con, c: u32) -> Tm {
        let (np, ns) = (self.np(), self.ns());
        let (mut doms, mut at) = (Vec::new(), Place::new(np + ns + c, np));
        let (mut all, mut names) = (at.clone(), Vec::new());
        for (field, &name) in con.fields.iter().zip(&con.names) {
            names.push(name);
            doms.push(self.field_type(field, &at));
            all.of.push(at.depth);
            at.depth += 1;
            match field {
                Field::Ext(_) => at.of.push(at.depth - 1),
                Field::Rec {
                    doms: ys,
                    names: own,
                    sort,
                    indices,
                } => {
                    let (ys, end) = self.over(ys, indices, &at, np + sort, at.depth - 1);
                    doms.push(self.named(own, &ys, end));
                    names.push(
                        self.b
                            .name(&[&self.g.terms.bytes(name), "ᴰ".as_bytes()].concat()),
                    );
                    at.depth += 1;
                }
            }
        }
        all.depth = at.depth;
        let whole = all.bound(con.dims);
        let inner = whole.depth;
        let built = self.built(con, c, inner, whole.of.clone());
        let mut args = self.all_moved(&con.indices, &at.deeper(con.dims));
        args.push(built);
        let motive = self.var(inner, np + con.sort);
        let mut end = self.b.app(motive, &args);
        if con.dims > 0 {
            let (d, read) = (&mut *self, Map::default());
            let mut reader = Reader { d, read };
            let face = |&[xi, m]: &[Tm; 2]| [xi, reader.read(m, &whole, 0)];
            let faces = Vec::from_iter(con.boundary.iter().map(face));
            let dims = &con.names[con.fields.len()..];
            end = self.b.named(Node::Ext(con.dims, end, &faces), dims);
        }
        self.named(&names, &doms, end)
    }
}

/// The dependent reading of a constructor's boundary (19.2).
struct Reader<'r, 'a> {
    d: &'r mut Deriver<'a>,
    read: Map<(Tm, u32, usize), Tm>,
}

impl Reader<'_, '_> {
    /// Of a sort of the declaration at the parameters and at indices ē: P ē x.
    fn motive_at(&mut self, ty: Tm, at: &Place, x: Tm) -> Tm {
        let ((head, args), np) = (spine(&self.d.g.terms, ty), self.d.np());
        let Node::Data(_, sort, _) = self.d.g.terms.node(head) else {
            unreachable!("a sort")
        };
        let mut args = self.d.all_moved(&args[np as usize..], at);
        args.push(x);
        let motive = self.d.var(at.depth, np + sort);
        self.d.b.app(motive, &args)
    }

    /// The method of an earlier constructor at these fields, each recursive one followed by its reading.
    fn method_at(&mut self, c: u32, args: &[Tm], at: &Place) -> Tm {
        let mut out = Vec::new();
        for (&a, field) in args.iter().zip(&self.d.data.cons[c as usize].fields) {
            out.push(self.d.moved(a, at));
            if let Field::Rec { doms, .. } = field {
                out.push(self.read(a, at, doms.len()));
            }
        }
        let method = self.d.var(at.depth, self.d.np() + self.d.ns() + c);
        self.d.b.app(method, &out)
    }

    /// The reading of a boundary term that still takes `length` arguments.
    fn read(&mut self, m: Tm, at: &Place, length: usize) -> Tm {
        self.d.meter.probe();
        let key = (m, at.len(), length);
        if let Some(&known) = self.read.get(&key) {
            return known;
        }
        let out = self.read_anew(m, at, length);
        self.read.insert(key, out);
        out
    }

    fn read_anew(&mut self, m: Tm, at: &Place, length: usize) -> Tm {
        let (terms, np, n) = (&self.d.g.terms, self.d.np(), at.len());
        let (head, args) = spine(terms, m);
        match terms.node(head) {
            Node::Var(ix) => {
                let args = self.d.all_moved(&args, at);
                let hypothesis = self.d.var(at.depth, at.position(n - 1 - ix) + 1);
                self.d.b.app(hypothesis, &args)
            }
            Node::Lam(..) => {
                let (mut body, mut k) = (m, 0);
                while let Node::Lam(_, inner) = terms.node(body)
                    && k < length
                {
                    (body, k) = (inner, k + 1);
                }
                let body = self.read(body, &at.bound(k as u32), length - k);
                self.d.b.lams(k as u32, body)
            }
            Node::Con(c, fields) => self.method_at(self.d.g.con(c).at, fields, at),
            Node::PathCon(c, _) => {
                let c = self.d.g.con(c);
                let (fields, dims) = args[np as usize..].split_at(c.fields as usize);
                let (method, dims) = (self.method_at(c.at, fields, at), self.d.all_moved(dims, at));
                self.d.b.mk(Node::ExtApp(method, &dims))
            }
            // com in the motive along the composite's own filler
            Node::HCom([from, to, ty, cap], tubes) => {
                let far = self.d.b.var(n);
                let filler = self.d.b.mk(Node::HCom([from, far, ty, cap], tubes));
                let (r, s) = (self.d.moved(from, at), self.d.moved(to, at));
                let (whole, z) = (self.d.moved_with(filler, at, Some(s)), self.d.b.var(0));
                let landing = self.motive_at(ty, at, whole);
                let line = self.d.moved_with(filler, &at.deeper(1), Some(z));
                let line = self.motive_at(ty, &at.deeper(1), line);
                let mut out = Vec::new();
                for &[psi, body] in tubes {
                    // under its own face the filler is the tube
                    let itself = self.d.moved(body, &at.deeper(1).bound(1));
                    let along = self.motive_at(ty, &at.deeper(2), itself);
                    let inner = self.read(body, &at.bound(1), 0);
                    let end = self.d.moved(to, &at.deeper(1));
                    let moved = self.d.b.mk(Node::Coe([z, end, along, inner]));
                    out.push([self.d.moved(psi, at), moved]);
                }
                let cap = self.read(cap, at, 0);
                let cap = self.d.b.mk(Node::Coe([r, s, line, cap]));
                self.d.b.mk(Node::HCom([r, s, landing, cap], &out))
            }
            // coe in the motive along the coercion's own filler
            Node::FCoe([from, to, line, inner]) => {
                let (far, z) = (self.d.b.var(n), self.d.b.var(0));
                let filler = self.d.b.mk(Node::FCoe([from, far, line, inner]));
                let filled = self.d.moved_with(filler, &at.deeper(1), Some(z));
                let motive = self.motive_at(line, &at.bound(1), filled);
                let (r, s) = (self.d.moved(from, at), self.d.moved(to, at));
                let inner = self.read(inner, at, 0);
                self.d.b.mk(Node::Coe([r, s, motive, inner]))
            }
            _ => unreachable!("a boundary"),
        }
    }
}
