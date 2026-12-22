// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Declarations: the rules that go by shape, and what is derived from a data declaration (theory-data.md, 17 to 19).
//! All of it reads text that nothing has typed yet.

use crate::globals::{Con, ConId, Data, DataId, Decl, Field, Globals, ItemId, Tele};
use crate::hash::{Map, Set};
use crate::limit::{Limit, Meter, No, Res, limit, want};
use crate::machine::Machine;
use crate::term::{Binder, Builder, Levels, Node, Pen, SYM, Terms, Tm};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::OnceLock;

pub struct DataInfo {
    pub sorts: Box<[SortInfo]>,
    /// the types of the parameters, motives and methods, which all eliminators take first
    shared: OnceLock<Tele>,
    /// its own levels and the motives' universe, as what is derived on demand names them
    levels: (Levels, Tm),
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

/// The rules of shape and the derivation, on trust too, as soon as the declaration is in the table.
pub fn install(g: &Globals, pen: &mut Pen, meter: &mut Meter, item: ItemId) -> Res {
    match &g.item(item.0).decl {
        Decl::Def(_) | Decl::Symbol(_) => unreachable!(),
        Decl::Record(record) => {
            let mut b = g.terms.build(pen);
            let universe = b.mk(Node::Type(record.universe));
            let former_ty = b.pis(&record.params, universe);
            record.derived.get_or_init(|| RecordInfo { former_ty });
            Ok(())
        }
        Decl::Data(data) => {
            let info = Deriver::new(g, pen, meter, DataId(item.0)).derive()?;
            data.derived.get_or_init(|| info);
            Ok(())
        }
    }
}

impl Machine<'_> {
    pub fn elim_type(&mut self, d: DataId, sort: u32) -> Tm {
        let info = self.data_decl(d).info();
        let cell = &info.sorts[sort as usize].elim_ty;
        if cell.get().is_none() {
            // No task is charged for what the first one makes, and none waits for another with a builder in hand.
            let made = catch_unwind(AssertUnwindSafe(|| {
                if info.shared.get().is_none() {
                    let meter = &mut self.meter.beside(ON_DEMAND);
                    let made = Deriver::new(self.g, &mut self.pen, meter, d).shared();
                    info.shared.get_or_init(|| made);
                }
                let meter = &mut self.meter.beside(ON_DEMAND);
                Deriver::new(self.g, &mut self.pen, meter, d).elim_type(info.shared.wait(), sort)
            }));
            let made = match made {
                Err(payload) if payload.downcast_ref() != Some(&Limit::Steps) => {
                    resume_unwind(payload)
                }
                made => made.unwrap_or(Tm(0)),
            };
            cell.get_or_init(|| made);
        }
        match *cell.wait() {
            Tm(0) => limit(Limit::Rows),
            known => known,
        }
    }
}

/// The rule by which an eliminator computes on a constructor: the fields' types, and the two sides, which abstract
/// the dimensions. They stand under the shared arguments and each sort's eliminator at those.
pub struct Rule {
    pub fields: Vec<Tm>,
    pub sides: [Tm; 2],
}

impl Machine<'_> {
    /// Each sort's eliminator at the shared arguments, under those and the eliminators before it; and the rules.
    pub fn rules_of(&mut self, d: DataId) -> (Vec<Tm>, Vec<Rule>) {
        let meter = &mut self.meter.beside(u64::MAX);
        let mut deriver = Deriver::new(self.g, &mut self.pen, meter, d);
        let heads = Vec::from_iter((0..deriver.ns()).map(|sort| deriver.eliminator(sort)));
        let rules = (self.g.data(d).cons.iter().zip(0..)).map(|(con, c)| deriver.rule(con, c));
        (heads, rules.collect())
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

/// The work that an eliminator's type may take; none is made (0) of a declaration that needs more.
const ON_DEMAND: u64 = 1 << 24;
const SIGNATURE: &str = "InvalidSignature";

struct Deriver<'a> {
    g: &'a Globals,
    b: Builder<'a>,
    meter: &'a mut Meter,
    own: DataId,
    data: &'a Data,
    sym: u8,
    /// the declaration's level parameters
    levels: Levels,
    motives: Tm,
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
        let (mut b, data, sym) = (g.terms.build(pen), g.data(own), g.sym(own.0));
        let (levels, motives) = data.derived.get().map_or_else(
            || {
                // (so that the list lasts, which the check of what is derived names)
                b.identity(data.levels + 1);
                let kappa = b.level_param(data.levels);
                (b.identity(data.levels), b.mk(Node::Type(kappa)))
            },
            |info| info.levels,
        );
        Deriver {
            g,
            b,
            meter,
            own,
            data,
            sym,
            levels,
            motives,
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
        let (n, mask) = (self.g.terms.loose(t), self.g.terms.mask(t));
        let used = |ix: u32| ix >= 63 || mask >> ix & 1 == 1;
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
        let former = self.b.mk_flagged(former, self.sym);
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
                sort,
                indices,
            } => {
                let (doms, inner) = self.tele(doms, at);
                let indices = self.all_moved(indices, &inner);
                let end = self.sort_at(*sort, inner.depth, &indices);
                self.b.pis(&doms, end)
            }
        }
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
        let mut shared = self.data.params.to_vec();
        for sort in 0..self.ns() {
            let doms = self.family(sort, self.np() + sort);
            shared.push(self.b.pis(&doms, self.motives));
        }
        for (con, c) in self.data.cons.iter().zip(0..) {
            shared.push(self.method(con, c).expect("a boundary that was read"));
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
        self.b.pis(&[shared, &doms].concat(), end)
    }

    fn eliminator(&mut self, sort: u32) -> Tm {
        let shared = self.np() + self.ns() + self.data.cons.len() as u32;
        let indices = self.data.sorts[sort as usize].indices.len() as u32;
        let levels = self.b.identity(self.data.levels + 1);
        let head = Node::Elim(self.own, sort, levels, shared, indices);
        let (head, args) = (
            self.b.mk_flagged(head, self.sym),
            self.vars(shared + sort, 0..shared),
        );
        self.b.app(head, &args)
    }

    fn rule(&mut self, con: &Con, c: u32) -> Rule {
        let (np, ns) = (self.np(), self.ns());
        let shared = np + ns + self.data.cons.len() as u32;
        let (first, nf) = (shared + ns, con.fields.len() as u32);
        let (mut at, mut beside) = (Place::new(first, np), Place::new(first + nf, np));
        let (mut fields, mut args) = (Vec::new(), Vec::new());
        for (field, k) in con.fields.iter().zip(first..) {
            fields.push(self.field_type(field, &at));
            args.push(self.var(beside.depth, k));
            match field {
                Field::Ext(_) => [&mut at, &mut beside].map(|place| place.of.push(k))[0],
                Field::Rec {
                    doms,
                    sort,
                    indices,
                } => {
                    let (_, body) = self.over(doms, indices, &beside, shared + sort, k);
                    args.push(self.b.lams(doms.len() as u32, body));
                }
            }
            at.depth += 1;
        }
        let method = self.var(beside.depth, np + ns + c);
        let inner = at.deeper(con.dims);
        let built = self.built(con, c, inner.depth, first..inner.depth);
        let mut on = self.all_moved(&con.indices, &inner);
        on.push(built);
        let head = self.var(inner.depth, shared + con.sort);
        let left = self.b.app(head, &on);
        let left = (0..con.dims).fold(left, |t, _| self.b.mk(Node::ExtLam(t)));
        let sides = [left, self.b.app(method, &args)];
        Rule { fields, sides }
    }

    /// Constructor number c at the fields and dimensions that stand at these positions.
    fn built(&mut self, con: &Con, c: u32, depth: u32, at: impl IntoIterator<Item = u32>) -> Tm {
        let (id, own) = (ConId(self.data.first_con.0 + c), self.vars(depth, at));
        if con.dims == 0 {
            return self.b.mk(Node::Con(id, &own));
        }
        let constant = self.b.mk_flagged(Node::PathCon(id, self.levels), self.sym);
        let params = self.vars(depth, 0..self.np());
        self.b.app(constant, &[params, own].concat())
    }

    fn derive(mut self) -> Res<DataInfo> {
        let (data, np) = (self.data, self.np());
        want(self.ns() > 0, SIGNATURE)?;
        let counted = |sort: u32, n| {
            data.sorts
                .get(sort as usize)
                .is_some_and(|s| s.indices.len() == n)
        };
        let mut cons = Vec::new();
        for (con, c) in data.cons.iter().zip(0..) {
            want(counted(con.sort, con.indices.len()), SIGNATURE)?;
            for field in &con.fields {
                if let Field::Rec { sort, indices, .. } = field {
                    want(counted(*sort, indices.len()), SIGNATURE)?;
                }
            }
            if !con.boundary.is_empty() {
                self.method(con, c)?;
            }
            cons.push(self.con(con));
        }
        let universe = self.b.mk(Node::Type(data.universe));
        let mut sorts = Vec::new();
        for sort in &data.sorts {
            self.meter.tick(np.into());
            let former_ty = self
                .b
                .pis(&[&data.params[..], &sort.indices].concat(), universe);
            let elim_ty = OnceLock::new();
            sorts.push(SortInfo { former_ty, elim_ty });
        }
        let indexed = data.sorts.iter().any(|s| !s.indices.is_empty());
        Ok(DataInfo {
            sorts: sorts.into(),
            shared: OnceLock::new(),
            levels: (self.levels, self.motives),
            cons: cons.into(),
            plain: !indexed && data.cons.iter().all(|c| c.dims == 0),
            closed: !indexed && np == 0,
        })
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
                    dependent.push(terms.mentions(self.meter, t, 0, earlier));
                    recs.push(None);
                    at.of.push(np + k);
                    beside.of.push(np + ns + k);
                }
                Field::Rec {
                    doms,
                    sort,
                    indices,
                } => {
                    let nd = doms.len() as u32;
                    let mut parts = (doms.iter().zip(0..)).chain(indices.iter().map(|e| (e, nd)));
                    dependent
                        .push(parts.any(|(&t, d)| terms.mentions(self.meter, t, d, d + earlier)));
                    let (_, body) = self.over(doms, indices, &beside, np + sort, np + ns + k);
                    let under = at.deeper(nf - k).bound(nd);
                    recs.push(Some(RecInfo {
                        sort: *sort,
                        doms: nd,
                        indices: self.all_moved(indices, &under).into(),
                        hypothesis: self.b.lams(nd, body),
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
            let ty = self
                .b
                .pis(&[&self.data.params, &fields[..], &dims].concat(), end);
            PathInfo { ty, target: end }
        });
        let target = self.all_moved(&con.indices, &at);
        let after = target.iter().fold(0, |mask, &e| mask | terms.mask(e));
        ConInfo {
            named: crate::check::named_later(terms, &fields, after).into(),
            target: target.into(),
            fields: fields.into(),
            recs: recs.into(),
            dependent: dependent.into(),
            path,
        }
    }

    /// The type of the method of constructor number c, under the parameters, the motives and the earlier methods.
    fn method(&mut self, con: &Con, c: u32) -> Res<Tm> {
        let (np, ns) = (self.np(), self.ns());
        self.face_equations(con)?;
        let (mut doms, mut at) = (Vec::new(), Place::new(np + ns + c, np));
        let mut all = at.clone();
        for field in &con.fields {
            doms.push(self.field_type(field, &at));
            all.of.push(at.depth);
            at.depth += 1;
            match field {
                Field::Ext(_) => at.of.push(at.depth - 1),
                Field::Rec {
                    doms: ys,
                    sort,
                    indices,
                } => {
                    let (ys, end) = self.over(ys, indices, &at, np + sort, at.depth - 1);
                    doms.push(self.b.pis(&ys, end));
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
            let dims = (0..whole.len())
                .map(|k| k >= whole.len() - con.dims)
                .collect();
            let (read, scopes, outside) = Default::default();
            let mut reader = Reader {
                d: self,
                con,
                c,
                dims,
                scope: 0,
                scopes,
                read,
                outside,
            };
            let face = |&[xi, m]: &[Tm; 2]| Ok([xi, reader.read(m, &whole, 0)?]);
            let faces = con.boundary.iter().map(face).collect::<Res<Vec<_>>>()?;
            end = self.b.mk(Node::Ext(con.dims, end, &faces));
        }
        Ok(self.b.pis(&doms, end))
    }

    /// S6: each face is one equation over the constructor's dimensions, not constant, and none is given twice.
    fn face_equations(&self, con: &Con) -> Res {
        let (terms, nd) = (&self.g.terms, con.dims);
        let end = |t| match terms.node(t) {
            Node::Zero => Ok(nd),
            Node::One => Ok(nd + 1),
            Node::Var(ix) if ix < nd => Ok(ix),
            _ => Err(No(SIGNATURE)),
        };
        let mut seen = Set::default();
        for &[xi, _] in &con.boundary {
            let Node::Eq(r, s) = terms.node(xi) else {
                return Err(No(SIGNATURE));
            };
            let (r, s) = (end(r)?, end(s)?);
            want(
                r != s && r.min(s) < nd && seen.insert((r.min(s), r.max(s))),
                SIGNATURE,
            )?;
        }
        Ok(())
    }
}

/// Reads the boundary of constructor number c: S7's grammar (17.3) and the dependent reading (19.2) in one pass.
struct Reader<'r, 'a> {
    d: &'r mut Deriver<'a>,
    con: &'r Con,
    c: u32,
    /// for each variable in scope, the outermost first, whether it is a dimension
    dims: Vec<bool>,
    /// a number for `dims`
    scope: u32,
    scopes: Map<(u32, bool), u32>,
    read: Map<(Tm, u32, usize), Tm>,
    /// nodes that name nothing of the declaration
    outside: Set<Tm>,
}

impl Reader<'_, '_> {
    /// Under `n` more variables.
    fn under<T>(&mut self, dim: bool, n: usize, f: impl FnOnce(&mut Self) -> T) -> T {
        let (outer, len) = (self.scope, self.dims.len());
        self.d.meter.tick(4 * len as u64);
        for _ in 0..n {
            let next = self.scopes.len() as u32 + 1;
            self.scope = *self.scopes.entry((self.scope, dim)).or_insert(next);
            self.dims.push(dim);
        }
        let out = f(self);
        self.dims.truncate(len);
        self.scope = outer;
        out
    }

    fn is_dim(&self, ix: u32) -> bool {
        self.dims[self.dims.len() - 1 - ix as usize]
    }

    /// Nothing that the declaration declares occurs in the text, nor a recursive field.
    fn keeps_off(&mut self, t: Tm) -> Res {
        let (g, own) = (self.d.g, self.d.own);
        let first = self.dims.len() as u32 - self.d.np();
        let beyond = first.saturating_sub(g.terms.loose(t));
        let mut fields = self.con.fields.iter().zip(0..).skip(beyond as usize);
        self.d.meter.tick(fields.size_hint().0 as u64 / 4);
        let field = fields.any(|(f, k)| {
            let rec = matches!(f, Field::Rec { .. });
            self.d.meter.tick(16 * u64::from(rec));
            rec && g.terms.mentions(self.d.meter, t, first - 1 - k, first - k)
        });
        let declared = |n: Node<'_>| match n {
            Node::Data(d, ..) | Node::Elim(d, ..) => d == own,
            Node::Con(c, _) | Node::PathCon(c, _) => g.con(c).data == own,
            _ => false,
        };
        want(
            !field && !any_node(&g.terms, t, &mut self.outside, declared),
            SIGNATURE,
        )
    }

    fn external(&mut self, t: Tm, at: &Place) -> Res<Tm> {
        use Node::*;
        let term = match self.d.g.terms.node(t) {
            Var(ix) => !self.is_dim(ix),
            Zero | One | Star | Top | Bot | Sym(_) | Eq(..) | And(..) | Or(..) => false,
            _ => true,
        };
        want(term, SIGNATURE)?;
        self.keeps_off(t)?;
        Ok(self.d.moved(t, at))
    }

    fn dim(&mut self, t: Tm, at: &Place) -> Res<Tm> {
        match self.d.g.terms.node(t) {
            Node::Zero | Node::One => Ok(t),
            Node::Var(ix) if self.is_dim(ix) => Ok(self.d.moved(t, at)),
            _ => Err(No(SIGNATURE)),
        }
    }

    fn at_the_parameters(&self, args: &[Tm]) -> bool {
        let (np, n) = (self.d.np(), self.dims.len() as u32);
        let param = |(&a, k): (&Tm, u32)| matches!(self.d.g.terms.node(a), Node::Var(ix) if ix == n - 1 - k);
        args.len() >= np as usize && args.iter().zip(0..np).all(param)
    }

    /// Of a sort of the declaration at the parameters and at indices ē: P ē x.
    fn motive_at(&mut self, ty: Tm, at: &Place, x: Tm) -> Res<Tm> {
        let (head, args) = spine(&self.d.g.terms, ty);
        let Node::Data(d, sort, levels) = self.d.g.terms.node(head) else {
            return Err(No(SIGNATURE));
        };
        let np = self.d.np();
        let own = d == self.d.own && levels == self.d.levels && self.at_the_parameters(&args);
        let count = || self.d.data.sorts[sort as usize].indices.len();
        want(own && args.len() == np as usize + count(), SIGNATURE)?;
        let index = |&e: &Tm| self.external(e, at);
        let mut args = args[np as usize..]
            .iter()
            .map(index)
            .collect::<Res<Vec<_>>>()?;
        args.push(x);
        let motive = self.d.var(at.depth, np + sort);
        Ok(self.d.b.app(motive, &args))
    }

    /// The method of an earlier constructor at these fields, each recursive one followed by its reading.
    fn method_at(&mut self, c: u32, args: &[Tm], at: &Place) -> Res<Tm> {
        let mut out = Vec::new();
        for (&a, field) in args.iter().zip(&self.d.data.cons[c as usize].fields) {
            match field {
                Field::Ext(_) => out.push(self.external(a, at)?),
                Field::Rec { doms, .. } => {
                    out.extend([self.d.moved(a, at), self.read(a, at, doms.len())?])
                }
            }
        }
        let method = self.d.var(at.depth, self.d.np() + self.d.ns() + c);
        Ok(self.d.b.app(method, &out))
    }

    /// The earlier constructor that this is, if it is one.
    fn earlier(&self, c: ConId) -> Res<(u32, &'_ Con)> {
        let c = self.d.g.con(c);
        want(c.data == self.d.own && c.at < self.c, SIGNATURE)?;
        Ok((c.at, &self.d.data.cons[c.at as usize]))
    }

    /// The reading of a boundary term that still takes `length` arguments.
    fn read(&mut self, m: Tm, at: &Place, length: usize) -> Res<Tm> {
        self.d.meter.probe();
        let key = (m, self.scope, length);
        if let Some(&known) = self.read.get(&key) {
            return Ok(known);
        }
        let out = self.read_anew(m, at, length)?;
        self.read.insert(key, out);
        Ok(out)
    }

    fn read_anew(&mut self, m: Tm, at: &Place, length: usize) -> Res<Tm> {
        let (terms, np, n) = (&self.d.g.terms, self.d.np(), at.len());
        let (head, args) = spine(terms, m);
        match terms.node(head) {
            Node::Var(ix) => {
                let field = (n - 1 - ix)
                    .checked_sub(np)
                    .and_then(|k| self.con.fields.get(k as usize));
                let Some(Field::Rec { doms, .. }) = field else {
                    return Err(No(SIGNATURE));
                };
                want(doms.len() == length + args.len(), SIGNATURE)?;
                let args = args
                    .iter()
                    .map(|&a| self.external(a, at))
                    .collect::<Res<Vec<_>>>()?;
                let hypothesis = self.d.var(at.depth, at.position(n - 1 - ix) + 1);
                Ok(self.d.b.app(hypothesis, &args))
            }
            Node::Lam(Binder::Term, _) if args.is_empty() && length > 0 => {
                let (mut body, mut k) = (m, 0);
                while let Node::Lam(Binder::Term, inner) = terms.node(body)
                    && k < length
                {
                    (body, k) = (inner, k + 1);
                }
                let body =
                    self.under(false, k, |r| r.read(body, &at.bound(k as u32), length - k))?;
                Ok(self.d.b.lams(k as u32, body))
            }
            _ if length > 0 => Err(No(SIGNATURE)),
            Node::Con(c, fields) if args.is_empty() => {
                let (c, con) = self.earlier(c)?;
                want(
                    con.dims == 0 && con.fields.len() == fields.len(),
                    "ConstructorArity",
                )?;
                self.method_at(c, fields, at)
            }
            Node::PathCon(c, levels) => {
                let (c, con) = self.earlier(c)?;
                let (first, dims) = (np as usize, np as usize + con.fields.len());
                want(
                    con.dims > 0 && args.len() == dims + con.dims as usize,
                    "ConstructorArity",
                )?;
                want(
                    levels == self.d.levels && self.at_the_parameters(&args),
                    SIGNATURE,
                )?;
                let method = self.method_at(c, &args[first..dims], at)?;
                let dims = args[dims..]
                    .iter()
                    .map(|&r| self.dim(r, at))
                    .collect::<Res<Vec<_>>>()?;
                Ok(self.d.b.mk(Node::ExtApp(method, &dims)))
            }
            // com in the motive along the composite's own filler
            Node::HCom([from, to, ty, cap], tubes) if args.is_empty() => {
                let far = self.d.b.var(n);
                let filler = self.d.b.mk(Node::HCom([from, far, ty, cap], tubes));
                let (r, s) = (self.dim(from, at)?, self.dim(to, at)?);
                let (whole, z) = (self.d.moved_with(filler, at, Some(s)), self.d.b.var(0));
                let landing = self.motive_at(ty, at, whole)?;
                let line = self.d.moved_with(filler, &at.deeper(1), Some(z));
                let line = self.motive_at(ty, &at.deeper(1), line)?;
                let mut out = Vec::new();
                for &[psi, body] in tubes {
                    want(terms.flags(psi) & SYM == 0, SIGNATURE)?;
                    // under its own face the filler is the tube
                    let itself = self.d.moved(body, &at.deeper(1).bound(1));
                    let along = self.motive_at(ty, &at.deeper(2), itself)?;
                    let inner = self.under(true, 1, |r| r.read(body, &at.bound(1), 0))?;
                    let end = self.dim(to, &at.deeper(1))?;
                    let moved = self.d.b.mk(Node::Coe([z, end, along, inner]));
                    out.push([self.d.moved(psi, at), moved]);
                }
                let cap = self.read(cap, at, 0)?;
                let cap = self.d.b.mk(Node::Coe([r, s, line, cap]));
                Ok(self.d.b.mk(Node::HCom([r, s, landing, cap], &out)))
            }
            // coe in the motive along the coercion's own filler
            Node::FCoe([from, to, line, inner]) if args.is_empty() => {
                want(spine(terms, line).1.len() > np as usize, SIGNATURE)?;
                let (far, z) = (self.d.b.var(n), self.d.b.var(0));
                let filler = self.d.b.mk(Node::FCoe([from, far, line, inner]));
                let filled = self.d.moved_with(filler, &at.deeper(1), Some(z));
                let motive = self.under(true, 1, |r| r.motive_at(line, &at.bound(1), filled))?;
                let (r, s, inner) = (
                    self.dim(from, at)?,
                    self.dim(to, at)?,
                    self.read(inner, at, 0)?,
                );
                Ok(self.d.b.mk(Node::Coe([r, s, motive, inner])))
            }
            _ => Err(No(SIGNATURE)),
        }
    }
}
