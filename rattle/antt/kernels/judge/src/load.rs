// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! From the bytes of a frame's part to terms and declarations: one pass reads the nodes and holds them to the grammar of
//! raw terms, one builds them.

use crate::close::Bits;
use crate::globals::*;
use crate::hash::{Map, Set};
use crate::level::MAX_WRITTEN;
use crate::limit::Grown;
use crate::limit::{Limit, Meter, No, Res, limit, want};
use crate::raw::words_as;
use crate::reads::MARKS;
use crate::term::tag::*;
use crate::term::*;
use std::collections::hash_map::Entry;
use std::mem::take;
use std::sync::OnceLock;

pub struct Reader<'a>(pub &'a [u8]);

/// The bytes are no frame.
pub const CUT: No = No("");

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Res<&'a [u8]> {
        let (it, rest) = self.0.split_at_checked(n).ok_or(CUT)?;
        self.0 = rest;
        Ok(it)
    }

    #[inline(always)]
    pub fn u8(&mut self) -> Res<u8> {
        let (&it, rest) = self.0.split_first().ok_or(CUT)?;
        self.0 = rest;
        Ok(it)
    }

    #[inline(always)]
    pub fn uint(&mut self) -> Res<u64> {
        match *self.0 {
            // one byte or two, told apart without a branch
            [a, b, ..] if a & b < 128 => {
                let more = a >> 7;
                self.0 = &self.0[1 + usize::from(more)..];
                Ok(u64::from(a & 127) | u64::from(b * more) << 7)
            }
            _ => self.long(),
        }
    }

    #[inline(never)]
    fn long(&mut self) -> Res<u64> {
        let mut v = 0;
        for shift in (0..64).step_by(7) {
            let b = self.u8()?;
            v |= u64::from(b & 127) << shift;
            if b < 128 {
                return want(shift < 63 || b < 2, CUT.0).map(|()| v);
            }
        }
        Err(CUT)
    }

    #[inline(always)]
    pub fn u32(&mut self) -> Res<u32> {
        u32::try_from(self.uint()?).map_err(|_| CUT)
    }

    /// A number below `n`.
    #[inline(always)]
    pub fn below(&mut self, n: usize) -> Res<u32> {
        let k = self.u32()?;
        want((k as usize) < n, CUT.0).map(|()| k)
    }

    /// A child of node `i`.
    #[inline(always)]
    fn back(&mut self, i: u32) -> Res<u32> {
        i.checked_sub(self.u32()?).filter(|&k| k < i).ok_or(CUT)
    }

    pub fn bytes(&mut self) -> Res<&'a [u8]> {
        let n = usize::try_from(self.uint()?).map_err(|_| CUT)?;
        self.take(n)
    }

    pub fn text(&mut self) -> Res<&'a str> {
        str::from_utf8(self.bytes()?).map_err(|_| CUT)
    }

    /// How many names there are.
    pub fn texts(&mut self) -> Res<u32> {
        Ok(self.list(|r| r.text().map(drop))?.len() as u32)
    }

    fn rank(&mut self) -> Res<u128> {
        let mut v = 0;
        for shift in (0..128).step_by(7) {
            let b = self.u8()?;
            v |= u128::from(b & 127) << shift;
            if b < 128 {
                return want(shift < 126 || b < 4, CUT.0).map(|()| v);
            }
        }
        Err(CUT)
    }

    pub fn list<T>(&mut self, mut one: impl FnMut(&mut Self) -> Res<T>) -> Res<Vec<T>> {
        let n = self.uint()?;
        // (each takes a byte; lengths are kept, and up to three added, in 32 bits)
        if n.min(self.0.len() as u64) >> 30 != 0 {
            limit(Limit::Rows)
        }
        (0..n).map(|_| one(self)).collect()
    }
}

// The places at which text may stand (raw-terms.md, section 2).
pub const T: u8 = 1;
pub const K: u8 = 2;
const D: u8 = 4;
const N: u8 = 8;
const R: u8 = 16;
const PHI: u8 = 32;
const S: u8 = 64;
const TERM: u8 = T | K | D | N;

/// The tag of a node that is a definition's declared type, past its first k binders.
const STATED: u8 = 53;
/// Set on such a node's number in `named`: the item is a definition that the type names, which the frame does not read.
const LISTED: u32 = 1 << 31;

/// A node of the frame. Its children (of a reference: its operands) lie in `Buffers::kids` from `at` on; those of an application are `at` and `len`.
#[derive(Clone, Copy, Default)]
struct Raw {
    tag: u8,
    /// the places at which it may stand
    places: u8,
    /// if it may stand nowhere for another reason than its class, that among `WHY`
    why: u8,
    /// the operand that is no child; of an application, how many arguments its node has; of a reference, its flags
    n: u32,
    at: u32,
    len: u32,
    tm: u32,
    /// how many arguments a node with this head may have
    room: u32,
    /// 0, or 1 if it names a sort of its own declaration, or 2 + the last own constructor that it names
    own: u32,
}

const WHY: [&str; 10] = [
    "IllSorted",
    "InvalidLiteral",
    "ConstructorArity",
    "ExpectedCofibration",
    "LevelTooLarge",
    "LevelScope",
    "LevelArity",
    "UnknownData",
    "UnboundVariable",
    "InvalidSignature",
];
const LITERAL: u8 = 1;
const ARITY: u8 = 2;
const SYMBOL: u8 = 3;
const LARGE: u8 = 4;
const SCOPE: u8 = 5;
const LEVELS: u8 = 6;
const UNKNOWN: u8 = 7;
const UNBOUND: u8 = 8;
const SIGNATURE: u8 = 9;

/// The node of a reference or universe, with the item that it names and the level parameters that it needs in scope.
#[derive(Clone, Copy, Default)]
struct Seen {
    /// tag, id and place on the wire; how many levels or fields, and the levels
    key: [u64; 2],
    node: Raw,
    item: u32,
    scope: u32,
}

impl Told {
    pub fn len(&self) -> [usize; 2] {
        [self.names.len(), self.levels.len()]
    }
}

const SEEN: usize = 1 << 12;

/// What a door has been told. None: a level that is too large to write.
#[derive(Default)]
pub struct Told {
    names: Vec<Name>,
    levels: Vec<Option<Level>>,
    /// how many of each stand before the place that is being read
    met: [usize; 2],
}

/// The declaration that is being read, as its own boundaries may name it.
#[derive(Default)]
struct Own<'a> {
    outer: u32,
    id: u32,
    levels: u32,
    sorts: u32,
    /// the number of fields, and whether there are dimensions
    cons: &'a [(u32, bool)],
    first: u32,
}

#[derive(Clone, Copy, PartialEq)]
enum Class {
    Term,
    Dim,
    Cof,
    Proof,
}

/// The classes of the variables in scope, and what has been walked under them.
#[derive(Default)]
struct Scope {
    /// class, the id of the list up to here, and how many term variables stand after the last one of another class
    bound: Vec<(Class, u32, u32)>,
    /// which of the last 64 variables are dimensions, and which cofibrations; a proof counts as both
    window: [u64; 2],
    lists: Map<(u32, u8), u32>,
    /// the classes under which each term was walked first, and those under which it was walked again
    first: Map<Tm, [u64; 2]>,
    again: Set<(Tm, [u64; 2])>,
    /// how many rows `lists` and `again` may each have
    room: usize,
}

/// A table with so many rows may get one more.
fn one_more<E>(rows: usize, room: usize, reserved: Result<(), E>) {
    if rows >= room {
        limit(Limit::Bytes)
    }
    reserved.unwrap_or_else(|_| limit(Limit::Memory))
}

impl Scope {
    fn clear(&mut self) {
        self.bound.clear();
        self.lists.clear();
        self.first.clear();
        self.again.clear();
    }

    fn push(&mut self, class: Class) {
        let (_, list, terms) = self
            .bound
            .last()
            .copied()
            .unwrap_or((Class::Term, 0, u32::MAX / 2));
        one_more(self.lists.len(), self.room, self.lists.try_reserve(1));
        let fresh = self.lists.len() as u32 + 1;
        let list = *self.lists.entry((list, class as u8)).or_insert(fresh);
        let terms = if class == Class::Term { terms + 1 } else { 0 };
        self.bound.push((class, list, terms));
        let [dims, cofs] = self.window.map(|w| w << 1);
        self.window = [
            dims | u64::from(matches!(class, Class::Dim | Class::Proof)),
            cofs | u64::from(matches!(class, Class::Cof | Class::Proof)),
        ];
    }

    fn under(
        &mut self,
        g: &Globals,
        meter: &mut Meter,
        class: Class,
        n: u32,
        t: Tm,
        place: u8,
    ) -> Res {
        let (len, window) = (self.bound.len(), self.window);
        (0..n).for_each(|_| self.push(class));
        let walked = self.walk(g, meter, t, place);
        self.bound.truncate(len);
        self.window = window;
        walked
    }

    /// First walks are linear in the term, so only the others are charged. None: it has been walked under these classes.
    fn price(&mut self, t: Tm, key: [u64; 2]) -> Option<u64> {
        match self.first.entry(t) {
            Entry::Vacant(it) => return Some((it.insert(key), 0).1),
            Entry::Occupied(it) if *it.get() == key => return None,
            Entry::Occupied(_) => {}
        }
        one_more(self.again.len(), self.room, self.again.try_reserve(1));
        self.again.insert((t, key)).then_some(1)
    }

    /// Each variable has the class that its place asks for. All else was asked when the term was built.
    fn walk(&mut self, g: &Globals, meter: &mut Meter, t: Tm, place: u8) -> Res {
        let (node, loose) = (g.terms.node(t), g.terms.loose(t));
        if let Node::Var(ix) = node {
            let ok = match self.bound[self.bound.len() - 1 - ix as usize].0 {
                Class::Term => place & TERM != 0,
                Class::Dim => place & (R | N) != 0,
                Class::Cof => place & (PHI | N) != 0,
                Class::Proof => false,
            };
            return want(ok, "IllSorted");
        }
        let (_, list, terms) = self.bound.last().copied().unwrap_or((Class::Term, 0, 0));
        let is_term = |&ix: &u32| self.bound[self.bound.len() - 1 - ix as usize].0 == Class::Term;
        let key = match loose {
            ..64 => self.window.map(|w| w & g.terms.mask(t)),
            _ if loose <= terms => [0; 2],
            _ if g.terms.far(t).is_some_and(|far| far.iter().all(is_term)) => {
                self.window.map(|w| w & g.terms.mask(t) & !DEEP)
            }
            _ => [list.into(), u64::MAX],
        };
        if key == [0; 2] && g.terms.flags(t) & DIM == 0 && !cfg!(antt_plain_way) {
            return Ok(());
        }
        // (as the line of a `tcoe`, an application takes no dimension; this bit is free in every key)
        let line = if place == S { DEEP } else { 0 };
        let Some(price) = self.price(t, [key[0] | line, key[1]]) else {
            return Ok(());
        };
        meter.probe();
        meter.tick_steps(price);
        let class = match node {
            Node::Pi(a, _) => match g.terms.node(a) {
                Node::Interval => Class::Dim,
                Node::CofSort => Class::Cof,
                Node::PrfSort(_) => Class::Proof,
                _ => Class::Term,
            },
            Node::Lam(Binder::Cof, _) => Class::Cof,
            Node::Lam(Binder::Proof(_), _) => Class::Proof,
            Node::Lam(Binder::Term, _) | Node::Let(..) | Node::RecTy(..) => Class::Term,
            _ => Class::Dim,
        };
        if let Node::RecTy(_, fields) = node {
            let (len, window) = (self.bound.len(), self.window);
            meter.tick_steps(price * fields.len() as u64);
            for &c in fields {
                self.walk(g, meter, c, T)?;
                self.push(class);
            }
            self.bound.truncate(len);
            self.window = window;
            return Ok(());
        }
        if let Node::Ext(n, family, faces) = node {
            let (len, window) = (self.bound.len(), self.window);
            meter.tick_steps(u64::from(n) + price * faces.len() as u64);
            (0..n).for_each(|_| self.push(class));
            self.walk(g, meter, family, T)?;
            for &[face, part] in faces {
                self.walk(g, meter, face, PHI)?;
                self.walk(g, meter, part, T)?;
            }
            self.bound.truncate(len);
            self.window = window;
            return Ok(());
        }
        for (k, (c, n)) in g.terms.kids(t).enumerate() {
            meter.tick_steps(price);
            let place = match node {
                Node::App(..) if place == S => [S, T][k.min(1)],
                Node::App(..) if k > 0 => N,
                Node::Eq(..) => R,
                Node::And(..) | Node::Or(..) | Node::PrfSort(_) => PHI,
                Node::Lam(Binder::Proof(_), _) if k == 0 => PHI,
                Node::Sub(..) if k == 1 => PHI,
                Node::Sys(_) if k % 2 == 0 => PHI,
                Node::ExtApp(..) if k > 0 => R,
                Node::V(_) | Node::VIn(_) | Node::VProj(_) if k == 0 => R,
                Node::TCoe(..) if k == 2 => S,
                Node::Coe(_) | Node::FCoe(_) | Node::TCoe(..) if k < 2 => R,
                Node::HCom(..) | Node::Cap(..) | Node::Box(..) if k < 2 => R,
                Node::HCom(..) | Node::Cap(..) if k >= 4 && k % 2 == 0 => PHI,
                Node::Box(..) if k >= 4 && k % 3 == 1 => PHI,
                _ => T,
            };
            self.under(g, meter, class, n, c, place)?;
        }
        Ok(())
    }
}

/// What is kept from part to part.
#[derive(Default)]
pub struct Buffers {
    pub pen: Pen,
    nodes: Grown<Raw>,
    kids: Grown<u32>,
    /// a bit for each node that is more than the head of an application or the inside of an extension type
    todo: Grown<u64>,
    order: Grown<u32>,
    ops: Grown<u32>,
    spine: Grown<u32>,
    seen: Vec<Seen>,
    /// lists of levels, by their hashes
    lists: Vec<u32>,
    vars: Vec<Raw>,
    /// the references whose nodes are to be built, each with its node
    new: Grown<(u32, Seen)>,
    /// each node that names an item, with the item
    named: Grown<(u32, u32)>,
    scope: Scope,
}

impl Buffers {
    /// What a large part needed is given back.
    pub fn shrink(&mut self) {
        if self.nodes.capacity().max(self.scope.again.capacity()) > 1 << 14 {
            *self = Buffers {
                pen: take(&mut self.pen),
                seen: take(&mut self.seen),
                lists: take(&mut self.lists),
                vars: take(&mut self.vars),
                ..Buffers::default()
            };
        }
    }
}

pub struct Loader<'a, 'b> {
    pub g: &'a Globals,
    pub buf: &'a mut Buffers,
    pub told: &'a mut Told,
    pub meter: &'a mut Meter,
    /// where the nodes begin, and how much the door had been told there
    start: (&'b [u8], [usize; 2]),
    /// how many level parameters the nodes need in scope
    need: u32,
    flags: u8,
    /// a variable may be of another class than terms, or be asked to
    cube: bool,
    /// a node is the type of a definition that lists the definitions which it names
    whole: bool,
    /// it is to hold the body of a seal
    pub holds: bool,
    /// of a seal: its face and its term
    pub opening: Option<[u32; 2]>,
    /// whether the variables in the terms of the faces have their classes: to be asked after the declaration's shape
    pub faces: Res,
}

type RawTele = Vec<u32>;

enum RawField {
    Ext(u32),
    Rec(RawTele, u32, Vec<u32>),
}

struct RawCon {
    fields: Vec<RawField>,
    sort: u32,
    indices: Vec<u32>,
    dims: u32,
    boundary: Vec<u32>,
}

/// Node `k` is to be built, if it is `wanted` and has not been.
#[inline(always)]
fn want_node(todo: &mut [u64], k: u32, raw: &Raw, wanted: bool) {
    todo[k as usize / 64] |= u64::from(wanted & (raw.tm == 0)) << (k % 64);
}

impl<'a, 'b> Loader<'a, 'b> {
    pub fn new(
        g: &'a Globals,
        buf: &'a mut Buffers,
        told: &'a mut Told,
        meter: &'a mut Meter,
        bytes: u64,
    ) -> Self {
        buf.scope.clear();
        // (128 bytes a row, while the tables grow; the ids of lists have 32 bits)
        buf.scope.room = (bytes / 128).clamp(1 << 16, 1 << 31) as usize;
        told.met = told.len();
        Loader {
            g,
            buf,
            told,
            meter,
            start: (&[], [0; 2]),
            need: 0,
            flags: 0,
            cube: false,
            whole: false,
            holds: false,
            opening: None,
            faces: Ok(()),
        }
    }

    #[inline(always)]
    fn name_at(told: &mut Told, b: &mut Builder, r: &mut Reader) -> Res<Name> {
        let at = r.u32()? as usize;
        if at == told.met[0] {
            let name = b.name(r.text()?.as_bytes());
            told.names.extend((at == told.names.len()).then_some(name));
            told.met[0] += 1;
        }
        told.names[..told.met[0]].get(at).copied().ok_or(CUT)
    }

    fn level(b: &mut Builder, r: &mut Reader) -> Res<Option<Level>> {
        let (n, pairs) = (r.uint()?, r.list(|r| Ok((r.u32()?, r.uint()?)))?);
        want(pairs.iter().all(|x| x.1 <= 1 << 62) && n <= 1 << 62, CUT.0)?;
        let small = n <= MAX_WRITTEN && pairs.iter().all(|x| x.1 <= MAX_WRITTEN && x.0 < u32::MAX);
        Ok(small.then(|| b.level(n, pairs)))
    }

    #[inline(always)]
    fn level_at(told: &mut Told, b: &mut Builder, r: &mut Reader) -> Res<Option<Level>> {
        let at = r.u32()? as usize;
        if at == told.met[1] {
            let level = Self::level(b, r)?;
            told.levels
                .extend((at == told.levels.len()).then_some(level));
            told.met[1] += 1;
        }
        told.levels[..told.met[1]].get(at).copied().ok_or(CUT)
    }

    /// The node of a reference or universe, whose operands take the place of its levels at the end of `kids`; of a
    /// constructor at `count` fields, the node as far as the name tells.
    fn reference(
        &self,
        mut it: Raw,
        [outer, k, count, l]: [u32; 4],
        kids: &mut Grown<u32>,
        own: Option<&Own>,
    ) -> Res<Seen> {
        let (g, tag) = (self.g, it.tag);
        let table = match tag {
            DEF | COFSYM => 0,
            RECORDTY => 2,
            _ => 1,
        };
        let id = match own {
            _ if tag == TYPE => 0,
            Some(own) => own.id,
            None => g.standing(table, outer).ok_or(CUT)?.0,
        };
        let large = l == u32::MAX;
        let levels = kids.drain(it.at as usize..).filter(|_| !large);
        let needs = levels.map(|l| g.terms.level_scope(Level(l))).max();
        fn ops<const N: usize>(takes: u32, all: [u32; N]) -> Result<(u32, [u32; 5], usize), u8> {
            Ok((takes, std::array::from_fn(|k| all[k % N]), N))
        }
        let con = |shape: Option<(u32, bool)>, first: u32, takes: u32| match (tag, shape) {
            (_, None) => Err(UNKNOWN),
            (CON, Some(shape)) if shape == (count, false) => ops(count, [first + k]),
            (PATHCON, Some((_, true))) => ops(takes, [first + k, l]),
            _ => Err(ARITY),
        };
        let found = match (
            tag,
            own,
            (own.is_none() && tag != TYPE).then(|| &g.item(id).decl),
        ) {
            (TYPE, ..) => ops(1, [l]),
            (DEF, _, Some(Decl::Def(d))) => ops(d.levels, [id, l]),
            (COFSYM, _, Some(Decl::Symbol(_))) => ops(0, [id]),
            (RECORDTY, _, Some(Decl::Record(d))) => ops(d.levels, [id, l]),
            (DATATY | ELIM, _, Some(Decl::Data(d))) if k as usize >= d.sorts.len() => Err(UNKNOWN),
            (DATATY, _, Some(Decl::Data(d))) => ops(d.levels, [id, k, l]),
            (ELIM, _, Some(Decl::Data(d))) => {
                it.room = (d.params.len() + d.sorts.len() + d.cons.len()) as u32;
                let indices = d.sorts[k as usize].indices.len() as u32;
                ops(d.levels + 1, [id, k, l, it.room, indices])
            }
            (_, _, Some(Decl::Data(d))) => con(
                d.cons
                    .get(k as usize)
                    .map(|c| (c.fields.len() as u32, c.dims > 0)),
                d.first_con.0,
                d.levels,
            ),
            (DATATY, Some(o), _) if k < o.sorts => ops(o.levels, [id, k, l]),
            (CON | PATHCON, Some(o), _) => con(o.cons.get(k as usize).copied(), o.first, o.levels),
            (_, Some(_), _) => Err(SIGNATURE),
            _ => Err(SYMBOL),
        };
        it.own = match tag {
            _ if own.is_none() => 0,
            CON | PATHCON => k.saturating_add(2),
            _ => 1,
        };
        let mut scope = 0;
        match found {
            Err(why) => it.why = why,
            Ok((takes, ..)) if takes != count => it.why = LEVELS,
            Ok(_) if large => it.why = LARGE,
            Ok((_, ops, _)) if tag == CON => (it.n, it.places) = (ops[0], TERM),
            Ok((_, ops, len)) => {
                scope = needs.unwrap_or(0);
                let sym = match own {
                    _ if tag == TYPE => 0,
                    Some(_) => self.flags,
                    None => g.sym(id),
                };
                (it.n, it.len) = ((sym | if scope > 0 { LEVEL } else { 0 }).into(), len as u32);
                it.places = if tag == COFSYM { PHI | N } else { TERM };
                kids.extend(&ops[..len]);
            }
        }
        Ok(Seen {
            key: [0; 2],
            node: it,
            item: id,
            scope,
        })
    }

    /// Reads a part's nodes, finds where each may stand, and builds some that have no children. `own`: the id of the
    /// data declaration that follows.
    pub fn nodes(&mut self, r: &mut Reader<'b>, own: Option<u32>) -> Res {
        self.start = (r.0, self.told.met);
        let own = own.map(|outer| Own {
            outer,
            ..Own::default()
        });
        self.pass(r, u32::MAX, own.as_ref())
    }

    fn pass(&mut self, r: &mut Reader<'b>, arity: u32, own: Option<&Own>) -> Res {
        let mut buf = std::mem::take(self.buf);
        let read = self.read(r, &mut buf, arity, own);
        *self.buf = buf;
        read
    }

    pub fn root_number(&self, r: &mut Reader) -> Res<u32> {
        r.below(self.buf.nodes.len())
    }

    /// Builds the roots under so many level parameters. The nodes are read again if that, or `own`, tells more of them.
    fn build_under(&mut self, roots: &[u32], arity: u32, own: Option<&Own>) -> Res {
        if self.need > arity || own.is_some() {
            self.told.met = self.start.1;
            self.pass(&mut Reader(self.start.0), arity, own)?;
        }
        self.build(roots);
        Ok(())
    }

    /// Closed terms, each at its place. Each has a walk of its own, under the whole limit.
    pub fn closed<const N: usize>(&mut self, roots: [(u32, u8); N], arity: u32) -> Res<[Tm; N]> {
        self.build_under(&roots.map(|x| x.0), arity, None)?;
        let (mut all, mut last) = ([Tm(0); N], roots[0].0);
        for (t, (k, place)) in all.iter_mut().zip(roots) {
            if std::mem::replace(&mut last, k) != k {
                self.buf.scope.clear();
            }
            self.meter.reset();
            *t = self.root(k, place, 0, 0)?;
        }
        Ok(all)
    }

    /// The items that the nodes under these name; with none given, all nodes.
    pub fn mentions(&mut self, under: &[u32]) -> Box<[u32]> {
        self.named(under, [true, false])
    }

    /// What an item keeps of those, and of the `rest`. A small definition is walked when its definitions are asked for.
    pub fn kept(&mut self, under: &[u32], rest: bool) -> Mentions {
        let whole = under.is_empty() || self.buf.nodes.len() > 512 || self.whole;
        let rest = if rest {
            self.named(&[], [whole; 2])
        } else {
            Box::default()
        };
        Mentions::new(&self.named(under, [whole; 2]), &rest, whole)
    }

    fn named(&mut self, under: &[u32], [defs, listed]: [bool; 2]) -> Box<[u32]> {
        let Buffers {
            nodes,
            kids,
            named,
            todo,
            ..
        } = &mut *self.buf;
        let bit = |k: u32| (k as usize / 64, 1u64 << (k % 64));
        if let Some(&root) = under.iter().max() {
            todo.fill(0);
            under.iter().for_each(|&k| todo[bit(k).0] |= bit(k).1);
            for i in (0..=root).rev() {
                let (it, pair) = (
                    &nodes[i as usize],
                    [nodes[i as usize].at, nodes[i as usize].len],
                );
                let below = match it.tag {
                    _ if todo[bit(i).0] & bit(i).1 == 0 => &[],
                    APP => &pair[..],
                    VAR | TYPE | DEF | DATATY | ELIM | PATHCON | RECORDTY | COFSYM | LIT => &[],
                    _ => &kids[it.at as usize..][..it.len as usize],
                };
                below.iter().for_each(|&k| todo[bit(k).0] |= bit(k).1);
            }
        }
        let reached = |x: &&(u32, u32)| {
            let at = x.0 % LISTED;
            (defs || nodes[at as usize].tag != DEF)
                && (listed || at == x.0)
                && (under.is_empty() || todo[bit(at).0] & bit(at).1 != 0)
        };
        let mut all = Vec::from_iter(named.iter().filter(reached).map(|x| x.1));
        all.sort_unstable();
        all.dedup();
        all.into()
    }

    fn read(
        &mut self,
        r: &mut Reader<'b>,
        buf: &mut Buffers,
        arity: u32,
        own: Option<&Own>,
    ) -> Res {
        let Buffers {
            nodes,
            kids,
            todo,
            pen,
            seen,
            lists,
            vars,
            new,
            named,
            ..
        } = buf;
        let (g, size) = (self.g, r.0.len());
        seen.resize(SEEN, Seen::default());
        lists.resize(SEEN, 0);
        vars.resize(64, Raw::default());
        named.clear();
        let term = |ok: bool| if ok { TERM } else { 0 };
        let either = |t: bool, k: bool| term(t) | if k { K | D } else { 0 };
        let (b, count) = (&mut g.terms.build(pen), r.below(r.0.len())?);
        if count >= LISTED {
            limit(Limit::Rows)
        }
        b.hold();
        nodes.resize(count as usize, Raw::default());
        kids.clear();
        new.clear();
        todo.clear();
        todo.resize(count as usize / 64 + 1, 0);
        for i in 0..count {
            let (nodes, [it, ..]) = nodes.split_at_mut(i as usize) else {
                unreachable!()
            };
            let tag = r.u8()?;
            *it = Raw {
                tag,
                at: kids.len() as u32,
                room: MAX_ARGS as u32,
                ..Raw::default()
            };
            let leaf = |it: Raw, places: u8, t: Result<Tm, u8>| match t {
                Ok(t) => Raw {
                    places,
                    tm: t.0,
                    ..it
                },
                Err(why) => Raw { why, ..it },
            };
            let mut kid = |r: &mut Reader| {
                let k = r.back(i)?;
                want_node(todo, k, &nodes[k as usize], true);
                kids.push(k);
                Ok(())
            };
            let count = match tag {
                APP => {
                    (it.at, it.len) = (r.back(i)?, r.back(i)?);
                    let (f, x) = (&nodes[it.at as usize], &nodes[it.len as usize]);
                    let (spine, full) = (f.tag == APP, f.n >= f.room);
                    it.n = if spine & !full { f.n + 1 } else { 1 };
                    it.room = if spine & full { it.room } else { f.room };
                    want_node(todo, it.at, f, it.n == 1);
                    want_node(todo, it.len, x, true);
                    it.places = term((f.places & T != 0) & (x.places & N != 0));
                    (it.own, it.why) = (f.own.max(x.own), f.why.max(x.why));
                    continue;
                }
                VAR => {
                    let ix = r.u32()?;
                    match vars.get(ix as usize).filter(|x| x.tm != 0) {
                        Some(near) => *it = *near,
                        None => {
                            *it = leaf(
                                *it,
                                TERM | R | PHI,
                                (ix as usize <= size).then(|| b.var(ix)).ok_or(UNBOUND),
                            );
                            if let Some(slot) = vars.get_mut(ix as usize) {
                                *slot = *it;
                            }
                        }
                    }
                    continue;
                }
                LIT => {
                    let (of, payload) = (extension(r.bytes()?).ok_or(CUT)?, r.bytes()?);
                    let sort = g
                        .sort_of(of)
                        .inspect(|sort| named.push((i, sort.0 | crate::reads::LITERAL)));
                    self.flags |= sort.map_or(0, |_| SYM);
                    *it = leaf(
                        *it,
                        TERM,
                        sort.and_then(|d| literal(b, of, payload, g.sym(d.0)))
                            .ok_or(LITERAL),
                    );
                    continue;
                }
                STATED => {
                    let id = g.standing(0, r.u32()?).ok_or(CUT)?.0;
                    let (Decl::Def(def), its) = (&g.item(id).decl, &g.item(id).mentions) else {
                        return Err(CUT);
                    };
                    let mut ty = def.ty;
                    for _ in 0..r.u32()? {
                        let Node::Pi(_, a) = g.terms.node(ty) else {
                            return Err(CUT);
                        };
                        self.meter.tick(1);
                        ty = a;
                    }
                    want(g.terms.closed(ty), CUT.0)?;
                    let def_of = |it: u32| matches!(g.item(it & !MARKS).decl, Decl::Def(_));
                    let listed = |it: u32| if its.whole() && def_of(it) { LISTED } else { 0 };
                    named.extend(its.own().iter().map(|&it| (i | listed(it), it)));
                    named.push((i, id));
                    (self.whole, self.need) = (self.whole | its.whole(), self.need.max(def.levels));
                    it.tag = LIT;
                    *it = leaf(*it, K, (def.levels <= arity).then_some(ty).ok_or(SCOPE));
                    continue;
                }
                ITYPE | COFTYPE | I0 | I1 | COFTOP | COFBOT | PRF => {
                    self.cube |= matches!(tag, ITYPE | COFTYPE);
                    let places = match tag {
                        ITYPE | COFTYPE => D,
                        I0 | I1 => R | N,
                        PRF => N,
                        _ => PHI | N,
                    };
                    let t = b.node(tag, 0, &[]);
                    *it = leaf(*it, places, Ok(Tm(t)));
                    continue;
                }
                TYPE | DEF | DATATY | ELIM | PATHCON | RECORDTY | COFSYM | CON => {
                    let outer = if tag == TYPE { 0 } else { r.u32()? };
                    let k = if matches!(tag, DATATY | ELIM | PATHCON | CON) {
                        r.u32()?
                    } else {
                        0
                    };
                    let count = match tag {
                        TYPE => 1,
                        COFSYM => 0,
                        _ => r.u32()?,
                    };
                    for _ in 0..if tag == CON { 0 } else { count } {
                        kids.push(Self::level_at(self.told, b, r)?.map_or(u32::MAX, |l| l.0));
                    }
                    let l = match kids[it.at as usize..] {
                        [] => 0,
                        [l] if tag == TYPE => l,
                        ref all if all.contains(&u32::MAX) => u32::MAX,
                        ref all => {
                            let row = all.iter().fold(0, |h, &l| step(h, l)) as usize % SEEN;
                            if g.terms.list(List(lists[row])) != all || cfg!(antt_plain_way) {
                                lists[row] = b.list(all).0;
                            }
                            lists[row]
                        }
                    };
                    let key = [
                        u64::from(tag) | u64::from(k.min(1 << 24)) << 7 | u64::from(outer) << 32,
                        u64::from(count) << 32 | u64::from(l),
                    ];
                    let own = own.filter(|o| {
                        o.outer == outer && matches!(tag, DATATY | ELIM | PATHCON | CON)
                    });
                    let keyed = own.is_none() && k < 1 << 24;
                    let row = &mut seen[step(
                        step(outer, k << 6 | u32::from(tag)),
                        key[1] as u32 ^ (key[1] >> 31) as u32,
                    ) as usize
                        % SEEN];
                    let mut found = *row;
                    if keyed && found.key == key && found.node.places != 0 && !cfg!(antt_plain_way)
                    {
                        kids.truncate(it.at as usize);
                        found.node.at = it.at;
                    } else {
                        found = Seen {
                            key,
                            ..self.reference(*it, [outer, k, count, l], kids, own)?
                        };
                        match tag {
                            _ if !keyed || found.node.places == 0 => {}
                            CON => *row = found,
                            _ => new.push((i, found)),
                        }
                    }
                    *it = found.node;
                    self.need = self.need.max(found.scope);
                    if found.scope > arity {
                        (it.places, it.why, it.tm) = (0, SCOPE, 0);
                    }
                    if tag != TYPE && own.is_none() {
                        let met = match tag {
                            CON => crate::reads::LITERAL,
                            ELIM => crate::reads::MARKS,
                            _ => 0,
                        };
                        named.push((i, found.item | met));
                        // (a declaration's flag goes by its own text: whatever it names may read symbols)
                        self.flags |= SYM;
                    }
                    if tag != CON {
                        continue;
                    }
                    count
                }
                EXT => {
                    // its child is what stands inside the whole run of binders
                    let (_, k) = (Self::name_at(self.told, b, r)?, r.back(i)?);
                    let inside = nodes[k as usize];
                    let run = inside.tag == EXT;
                    kids.push(if run { kids[inside.at as usize] } else { k });
                    it.n = if run { inside.n + 1 } else { 1 };
                    0
                }
                RECTY | REC => {
                    let mut names = Vec::new();
                    for _ in 0..r.u32()? {
                        names.push(Self::name_at(self.told, b, r)?);
                        kid(r)?;
                    }
                    it.n = b.labels(&names).0;
                    0
                }
                PROJ => {
                    kid(r)?;
                    it.n = Self::name_at(self.told, b, r)?.0;
                    0
                }
                LET | PI | LAM | BIND | ILAM | CLAM | EXTLAM => {
                    Self::name_at(self.told, b, r)?;
                    match tag {
                        LET => 3,
                        PI => 2,
                        _ => 1,
                    }
                }
                PRFTYPE | INS | OUTS => 1,
                THE | COFEQ | COFAND | COFOR | LAMP | EXTBODY => 2,
                SUBTY => 3,
                COE | FCOE | VTY => 4,
                EXTAPP | SYS | TCOE | SPEC | HCOM | VIN | VPROJ | BOX | CAP => {
                    let n = r.u32()?;
                    let counted = match tag {
                        EXTAPP => n >= 2,
                        SYS => n % 2 == 0,
                        TCOE => n >= 4,
                        SPEC => n >= 1,
                        HCOM | CAP => n >= 4 && n % 2 == 0,
                        BOX => n >= 4 && n % 3 == 1,
                        _ => n == if tag == VIN { 6 } else { 5 },
                    };
                    want(counted, CUT.0).map(|()| n)?
                }
                _ => return Err(CUT),
            };
            for _ in 0..count {
                let k = r.back(i)?;
                want_node(todo, k, &nodes[k as usize], true);
                kids.push(k);
            }
            it.len = kids.len() as u32 - it.at;
            let ks = &kids[it.at as usize..];
            let raw = |k: usize| &nodes[ks[k] as usize];
            let part = |x: &Raw, k: usize| &nodes[kids[x.at as usize + k] as usize];
            let at = |k: usize, place: u8| raw(k).places & place != 0;
            // a bound position: a `Bind` must stand there
            let bound =
                |k: usize, place: u8| raw(k).tag == BIND && part(raw(k), 0).places & place != 0;
            let all = |from: usize, place: u8| (from..ks.len()).all(|k| at(k, place));
            let (n, ends) = (ks.len(), || at(0, R) && at(1, R));
            it.places = match tag {
                CON if it.places == 0 => 0,
                LAM | ILAM | CLAM | EXTLAM | PROJ | INS | OUTS | CON | RECTY | REC => {
                    term(all(0, T))
                }
                PI => either(all(0, T), at(0, D) && at(1, K)),
                LET => either(at(0, K) && all(1, T), at(0, K) && at(1, T) && at(2, K)),
                THE => term(at(0, K) && at(1, T)),
                PRFTYPE if at(0, PHI) => D,
                COFEQ if ends() => PHI | N,
                COFAND | COFOR if all(0, PHI) => PHI | N,
                LAMP => term(at(0, PHI) && at(1, T)),
                SUBTY => either(false, at(0, K) && at(1, PHI) && at(2, T)),
                SYS if (0..n).step_by(2).all(|k| at(k, PHI)) => {
                    let parts = |place| (1..n).step_by(2).all(|k| at(k, place));
                    either(parts(T), parts(K))
                }
                EXT if raw(0).tag == EXTBODY => {
                    let (family, faces) = (part(raw(0), 0), part(raw(0), 1));
                    term(family.places & faces.places & T != 0 && faces.tag == SYS)
                }
                EXTAPP => term(at(0, T) && all(1, R)),
                COE | FCOE => term(ends() && bound(2, T) && at(3, T)),
                TCOE => term(ends() && bound(2, S) && all(3, T)),
                SPEC if raw(0).tag == DATATY && all(0, T) => S,
                HCOM | CAP | BOX if ends() && at(2, T) && at(3, T) => {
                    let width = if tag == BOX { 3 } else { 2 };
                    let tube = |k| at(k, PHI) && bound(k + 1, T) && (width == 2 || at(k + 2, T));
                    term((4..n).step_by(width).all(tube))
                }
                VTY | VIN | VPROJ => term(at(0, R) && all(1, T)),

                _ => 0,
            };
            // Variables of other classes than terms: bound here, or asked for.
            self.cube |= match tag {
                PRFTYPE | COFAND | COFOR | LAMP | SUBTY | SYS => (0..n).any(|k| raw(k).tag == VAR),
                INS | OUTS => false,
                _ => tag >= COFEQ,
            };
            (it.own, it.why) = (0..n).fold((it.own, it.why), |(own, why), k| {
                (own.max(raw(k).own), why.max(raw(k).why))
            });
        }
        Ok(())
    }

    /// Builds the roots and what they need, of the nodes that may stand somewhere.
    fn build(&mut self, roots: &[u32]) {
        let Buffers {
            nodes,
            kids,
            todo,
            order,
            ops,
            spine,
            pen,
            seen,
            new,
            ..
        } = &mut *self.buf;
        let (terms, b) = (&self.g.terms, &mut self.g.terms.build(pen));
        b.hold();
        roots
            .iter()
            .for_each(|&k| want_node(todo, k, &nodes[k as usize], true));
        let bits = |(k, &word): (u32, &u64)| Bits(word).map(move |bit| 64 * k + bit);
        order.clear();
        order.extend((0..).zip(&*todo).flat_map(bits));
        for i in order.iter().map(|&i| i as usize) {
            let it = nodes[i];
            let part = |x: &Raw, k: usize| &nodes[kids[x.at as usize + k] as usize];
            ops.clear();
            let made = match it.tag {
                _ if it.places == 0 => 0,
                APP => {
                    spine.resize(spine.len().max(it.n as usize + 1), 0);
                    let ops = &mut spine[..=it.n as usize];
                    let (mut head, mut whole) = (&it, true);
                    for op in ops[1..].iter_mut().rev() {
                        (*op, head) = (nodes[head.len as usize].tm, &nodes[head.at as usize]);
                        whole &= *op != 0;
                    }
                    ops[0] = head.tm;
                    if whole && head.tm != 0 {
                        b.node(APP, 0, ops)
                    } else {
                        0
                    }
                }
                TYPE | DEF | DATATY | ELIM | PATHCON | RECORDTY | COFSYM => b.node(
                    it.tag,
                    it.n as u8,
                    &kids[it.at as usize..][..it.len as usize],
                ),
                tag => {
                    let ks = &kids[it.at as usize..][..it.len as usize];
                    let inside = |k: u32| {
                        Some(&nodes[k as usize]).map(|x| if x.tag == BIND { part(x, 0) } else { x })
                    };
                    let body = ks.last().and_then(|&k| inside(k)).map_or(0, |x| x.tm);
                    match tag {
                        LAM | ILAM | CLAM | LAMP => {
                            let (n, inner) = terms.lams(Tm(body));
                            ops.extend([n + 1, inner.0]);
                        }
                        RECTY | REC | PROJ | CON | EXT => ops.push(it.n),
                        _ => {}
                    }
                    let from = ops.len();
                    if tag == EXT {
                        let (family, faces) = (
                            part(&nodes[ks[0] as usize], 0),
                            part(&nodes[ks[0] as usize], 1),
                        );
                        let faces = &kids[faces.at as usize..][..faces.len as usize];
                        ops.extend(
                            [family.tm]
                                .into_iter()
                                .chain(faces.iter().map(|&k| nodes[k as usize].tm)),
                        );
                    } else {
                        ops.extend(ks.iter().filter_map(|&k| inside(k)).map(|x| x.tm));
                    }
                    // a proof variable may stand nowhere: the mask tells, or else the walk
                    let proof = tag == LAMP || tag == PI && nodes[ks[0] as usize].tag == PRFTYPE;
                    let exact = terms.flags(Tm(body)) & FUZZY == 0;
                    self.cube |= proof && !exact;
                    match tag {
                        _ if ops[from..].contains(&0)
                            || proof && exact && terms.mask(Tm(body)) & 1 == 1 =>
                        {
                            0
                        }
                        SPEC => b.app(Tm(ops[0]), words_as(&ops[1..])).0,
                        _ => b.node(tag, 0, ops),
                    }
                }
            };
            // (these copy what other nodes may copy too)
            let copied = match it.tag {
                APP => it.n as usize,
                EXT => ops.len(),
                _ => 0,
            };
            self.meter
                .tick_steps(copied.saturating_sub(MAX_ARGS) as u64);
            nodes[i].tm = made;
            if made == 0 {
                nodes[i].places = 0;
            }
        }
        for (i, found) in new.drain(..).filter(|x| nodes[x.0 as usize].tm != 0) {
            let [a, levels] = found.key;
            let (outer, k, tag) = ((a >> 32) as u32, a as u32 >> 7, a as u32 & 63);
            let row = step(
                step(outer, k << 6 | tag),
                levels as u32 ^ (levels >> 31) as u32,
            );
            seen[row as usize % SEEN] = Seen {
                node: nodes[i as usize],
                ..found
            };
        }
    }

    /// Node `k` as a root at this place, under the variables of `self.buf.scope` if it keeps them, `depth` in number.
    fn root(&mut self, k: u32, place: u8, depth: usize, own: u32) -> Res<Tm> {
        let it = self.buf.nodes[k as usize];
        // (in a constructor's face the grammar of boundary terms speaks first)
        let why = |why| match why {
            0 | UNBOUND if own > 0 => WHY[usize::from(SIGNATURE)],
            _ => WHY[usize::from(why)],
        };
        want(it.places & place != 0, why(it.why))?;
        want(
            it.own <= own,
            WHY[usize::from(if own == 0 { UNKNOWN } else { SIGNATURE })],
        )?;
        let t = Tm(it.tm);
        want(self.g.terms.loose(t) as usize <= depth, why(UNBOUND))?;
        if self.cube || it.tag == VAR || cfg!(antt_plain_way) {
            self.buf.scope.bound.truncate(depth);
            (self.buf.scope.bound.len()..depth).for_each(|_| self.buf.scope.push(Class::Term));
            let last = || self.buf.scope.bound.iter().rev().take(64).rev();
            let of = |class| last().fold(0, |w, x| w << 1 | u64::from(x.0 == class));
            self.buf.scope.window = [of(Class::Dim), of(Class::Cof)];
            let walked = self.buf.scope.walk(self.g, self.meter, t, place);
            match own > 0 && place == T {
                true => self.faces = self.faces.and(walked),
                false => walked.map_err(|_| No(why(0)))?,
            }
        }
        self.flags |= self.g.terms.flags(t);
        Ok(t)
    }

    fn tele(&mut self, tele: &[u32], depth: usize) -> Res<Tele> {
        (tele.iter().zip(depth..))
            .map(|(&k, d)| self.root(k, T, d, 0))
            .collect()
    }

    fn terms(&mut self, ks: &[u32], depth: usize) -> Res<Tele> {
        ks.iter().map(|&k| self.root(k, T, depth, 0)).collect()
    }

    /// `ty`: the nodes that make a definition's interface.
    fn item(&mut self, outer: u32, ty: &[u32], decl: Decl) -> Item {
        let mentions = self.kept(ty, !ty.is_empty());
        Item {
            outer: outer.into(),
            mentions,
            flags: self.flags,
            decl,
        }
    }

    pub fn def(&mut self, r: &mut Reader<'b>, outer: u32) -> Res<Item> {
        self.nodes(r, None)?;
        let (levels, rank, kind, first) = (r.texts()?, r.rank()?, r.u8()?, self.root_number(r)?);
        want(kind <= 5, CUT.0)?;
        self.holds = kind == 5;
        if kind == 3 {
            want(levels == 0, "InvalidSeal")?;
            let [bound] = self.closed([(first, PHI)], 0)?;
            self.flags |= SYM;
            return Ok(self.item(
                outer,
                &[first],
                Decl::Symbol(Symbol {
                    bound,
                    rank: [(rank >> 64) as u64, rank as u64],
                    derived: OnceLock::new(),
                }),
            ));
        }
        let (ty, body) = if kind == 0 {
            let [ty, body] = self.closed([(first, K), (self.root_number(r)?, T)], levels)?;
            (ty, Body::Defined(body))
        } else {
            (
                self.closed([(first, K)], levels)?[0],
                [Body::Axiom, Body::Sealed, Body::Late][usize::from(kind) / 2],
            )
        };
        // (a body that comes later may read symbols, and all others are to look the same)
        self.flags |= SYM;
        let (gift, (native, face, shape)) =
            ((body == Body::Late).then(Box::default), Default::default());
        let def = Def {
            levels,
            ty,
            body,
            rank: [(rank >> 64) as u64, rank as u64],
            gift,
            native,
            face,
            shape,
        };
        // (of a seal, not what it hides)
        let whole = self.buf.nodes[first as usize];
        let parts = match whole.tag {
            SUBTY if body == Body::Sealed => {
                let [a, face, term] = [0, 1, 2].map(|k| self.buf.kids[whole.at as usize + k]);
                self.opening = Some([face, term]);
                [a, face]
            }
            _ => [first; 2],
        };
        Ok(self.item(outer, &parts, Decl::Def(def)))
    }

    /// The level names' number and the universe.
    fn universe(&mut self, r: &mut Reader) -> Res<(u32, Res<Level>)> {
        let (arity, l) = (
            r.texts()?,
            Self::level(&mut self.g.terms.build(&mut self.buf.pen), r)?,
        );
        let scoped = |l| {
            want(
                self.g.terms.level_scope(l) <= arity,
                WHY[usize::from(SCOPE)],
            )
            .map(|()| l)
        };
        Ok((arity, l.ok_or(No(WHY[usize::from(LARGE)])).and_then(scoped)))
    }

    pub fn record(&mut self, r: &mut Reader<'b>, outer: u32) -> Res<Item> {
        self.nodes(r, None)?;
        let (levels, universe) = self.universe(r)?;
        let mut tele = || r.list(|r| Ok((r.text()?, self.root_number(r)?)));
        let (params, fields) = (tele()?, tele()?);
        let (names, roots): (Vec<_>, Vec<_>) = params.iter().chain(&fields).copied().unzip();
        let mut b = self.g.terms.build(&mut self.buf.pen);
        let names = Vec::from_iter(names.iter().map(|s| b.name(s.as_bytes())));
        let labels = b.labels(&names[params.len()..]);
        drop(b);
        let mut seen = Set::default();
        want(
            names.iter().all(|&n| seen.insert(n)),
            WHY[usize::from(SIGNATURE)],
        )?;
        let (universe, np) = (universe?, params.len());
        self.build_under(&roots, levels, None)?;
        let (params, fields) = (self.tele(&roots[..np], 0)?, self.tele(&roots[np..], np)?);
        let record = Record {
            levels,
            universe,
            params,
            labels,
            fields,
            derived: OnceLock::new(),
        };
        Ok(self.item(outer, &[], Decl::Record(Box::new(record))))
    }

    /// `id`: the place in the table that the item is to have.
    pub fn data(&mut self, r: &mut Reader<'b>, outer: u32, id: ItemId) -> Res<Item> {
        self.nodes(r, Some(outer))?;
        let ((arity, universe), count, mut roots) =
            (self.universe(r)?, self.buf.nodes.len(), Vec::new());
        let mut root = |r: &mut Reader| r.below(count).inspect(|&k| roots.push(k));
        let params = r.list(|r| r.text().and_then(|_| root(r)))?;
        let sorts = r.list(|r| r.list(|r| r.text().and_then(|_| root(r))))?;
        let cons = r.list(|r| {
            let fields = r.list(|r| match (r.u8()?, r.text()?) {
                (0, _) => Ok(RawField::Ext(root(r)?)),
                (1, _) => {
                    let doms = r.list(|r| r.text().and_then(|_| root(r)))?;
                    Ok(RawField::Rec(doms, r.u32()?, r.list(&mut root)?))
                }
                _ => Err(CUT),
            })?;
            let (sort, indices, dims, boundary) =
                (r.u32()?, r.list(&mut root)?, r.texts()?, r.list(&mut root)?);
            want(boundary.len().is_multiple_of(2), CUT.0)?;
            Ok(RawCon {
                fields,
                sort,
                indices,
                dims,
                boundary,
            })
        })?;
        let known = |sort: u32| (sort as usize) < sorts.len();
        let field = |f: &RawField| !matches!(*f, RawField::Rec(_, sort, _) if !known(sort));
        let sorted = cons
            .iter()
            .all(|c| known(c.sort) && c.fields.iter().all(field));
        want(sorted && !sorts.is_empty(), WHY[usize::from(SIGNATURE)])?;
        let universe = universe?;
        let shapes = Vec::from_iter(cons.iter().map(|c| (c.fields.len() as u32, c.dims > 0)));
        let first_con = self.g.new_cons(DataId(id.0), &shapes);
        self.cube |= cons.iter().any(|c| c.dims > 0);
        let own = Own {
            outer,
            id: id.0,
            levels: arity,
            sorts: sorts.len() as u32,
            cons: &shapes,
            first: first_con.0,
        };
        self.build_under(&roots, arity, Some(&own))?;
        let np = params.len();
        let params = self.tele(&params, 0)?;
        let sort = |s: &RawTele| {
            Ok(Sort {
                indices: self.tele(s, np)?,
            })
        };
        let sorts: Box<[Sort]> = sorts.iter().map(sort).collect::<Res<_>>()?;
        let mut all = Vec::new();
        for (c, k) in cons.iter().zip(0..) {
            let (mut depth, mut fields) = (np, Vec::new());
            for f in &c.fields {
                fields.push(match f {
                    &RawField::Ext(ty) => {
                        depth += 1;
                        Field::Ext(self.root(ty, T, depth - 1, 0)?)
                    }
                    RawField::Rec(doms, sort, indices) => Field::Rec {
                        indices: self.terms(indices, depth + doms.len())?,
                        doms: self.tele(doms, depth)?,
                        sort: *sort,
                    },
                });
            }
            let indices = self.terms(&c.indices, depth)?;
            let terms = np + fields.len();
            (self.buf.scope.bound.len()..terms).for_each(|_| self.buf.scope.push(Class::Term));
            self.buf.scope.bound.truncate(terms);
            (0..c.dims).for_each(|_| self.buf.scope.push(Class::Dim));
            let depth = terms + c.dims as usize;
            let face = |&[p, m]: &[u32; 2]| {
                Ok([
                    self.root(p, PHI, depth, k + 1)?,
                    self.root(m, T, depth, k + 1)?,
                ])
            };
            let boundary = c
                .boundary
                .as_chunks()
                .0
                .iter()
                .map(face)
                .collect::<Res<_>>()?;
            self.buf.scope.bound.truncate(terms);
            all.push(Con {
                fields: fields.into(),
                sort: c.sort,
                indices,
                dims: c.dims,
                boundary,
            });
        }
        let data = Data {
            levels: arity,
            universe,
            params,
            cons: all.into(),
            sorts,
            first_con,
            derived: OnceLock::new(),
        };
        Ok(self.item(outer, &[], Decl::Data(Box::new(data))))
    }
}

/// Takes in the names and levels of the parts that are left, and nothing else. `met`: how many stood before them.
pub fn skim(g: &Globals, pen: &mut Pen, told: &mut Told, met: [usize; 2], r: &mut Reader) -> Res {
    let b = &mut g.terms.build(pen);
    let numbers = |r: &mut Reader, n: u64| (0..n).try_for_each(|_| r.rank().map(drop));
    let run = |r: &mut Reader| r.uint().and_then(|n| numbers(r, n));
    let tele = |r: &mut Reader| r.list(|r| r.text().and_then(|_| numbers(r, 1))).map(drop);
    told.met = met;
    while !r.0.is_empty() {
        let part = r.u8()?;
        match part {
            0 => numbers(r, 1).and_then(|()| r.text().map(drop))?,
            6 | 7 => r.text().and_then(|_| numbers(r, u64::from(part) - 5))?,
            8 => numbers(r, 1)?,
            1..=5 | 9 | 17..=20 => numbers(r, u64::from(part != 5))?,
            _ => return Err(CUT),
        }
        for _ in 0..if matches!(part, 0 | 6..=8) {
            0
        } else {
            r.uint()?
        } {
            let tag = r.u8()?;
            let mut name = |r: &mut Reader| Loader::name_at(told, b, r).map(drop);
            match tag {
                TYPE => _ = Loader::level_at(told, b, r)?,
                DEF | RECORDTY | DATATY | ELIM | PATHCON => {
                    numbers(r, 1 + u64::from(!matches!(tag, DEF | RECORDTY)))?;
                    r.list(|r| Loader::level_at(told, b, r))?;
                }
                RECTY | REC => _ = r.list(|r| name(r).and_then(|()| numbers(r, 1)))?,
                PROJ => numbers(r, 1).and_then(|()| name(r))?,
                LET | PI => name(r).and_then(|()| numbers(r, 2 + u64::from(tag == LET)))?,
                LAM | BIND | ILAM | CLAM | EXT | EXTLAM => name(r).and_then(|()| numbers(r, 1))?,
                LIT => _ = (r.bytes()?, r.bytes()?),
                CON => numbers(r, 2).and_then(|()| run(r))?,
                ITYPE | I0 | I1 | COFTYPE | COFTOP | COFBOT | PRF => {}
                VAR | COFSYM | PRFTYPE | INS | OUTS => numbers(r, 1)?,
                THE | APP | COFEQ | COFAND | COFOR | LAMP | EXTBODY | STATED => numbers(r, 2)?,
                SUBTY => numbers(r, 3)?,
                COE | FCOE | VTY => numbers(r, 4)?,
                EXTAPP | SYS | TCOE | HCOM | VIN | VPROJ | BOX | CAP | SPEC => run(r)?,
                _ => return Err(CUT),
            }
        }
        match part % 16 {
            1 => {
                let kind = (r.texts()?, r.rank()?, r.u8()?).2;
                numbers(r, 1 + u64::from(kind == 0))?
            }
            2 | 3 => {
                r.texts()?;
                numbers(r, 1)?;
                r.list(|r| numbers(r, 2))?;
                tele(r)?;
                if part % 16 == 3 {
                    tele(r)?;
                    continue;
                }
                r.list(tele)?;
                let field = |r: &mut Reader| match (r.u8()?, r.text()?) {
                    (0, _) => numbers(r, 1),
                    _ => tele(r).and_then(|()| numbers(r, 1)).and_then(|()| run(r)),
                };
                r.list(|r| {
                    r.list(field)?;
                    numbers(r, 1).and_then(|()| run(r))?;
                    r.texts().and_then(|_| run(r))
                })?;
            }
            4 | 9 => numbers(r, 1)?,
            5 => {
                let kind = (run(r)?, r.texts()?, r.u8()?).2;
                numbers(r, 2 + u64::from(kind == 2))?
            }
            _ => {}
        }
    }
    Ok(())
}

pub fn extension(name: &[u8]) -> Option<Extension> {
    match name {
        b"nat" => Some(Extension::Nat),
        b"char" => Some(Extension::Char),
        b"string" => Some(Extension::String),
        _ => None,
    }
}

/// The literal, if it is canonical.
fn literal(b: &mut Builder, x: Extension, payload: &[u8], sym: u8) -> Option<Tm> {
    match x {
        Extension::Nat if payload.last() == Some(&0) => None,
        Extension::Nat => {
            let digit = |c: &[u8]| c.iter().rev().fold(0, |w, &b| w << 8 | u64::from(b));
            if payload.len() <= 8 && digit(payload) < SMALL {
                return Some(b.mk(Node::Nat(digit(payload))));
            }
            let digits = Vec::from_iter(payload.chunks(4).map(|c| digit(c) as u32));
            Some(b.mk(Node::Big(&digits)))
        }
        Extension::Char => {
            let mut chars = str::from_utf8(payload).ok()?.chars();
            let c = chars.next().filter(|_| chars.next().is_none())?;
            Some(b.mk_flagged(Node::Char(c), sym))
        }
        Extension::String => {
            str::from_utf8(payload).ok()?;
            let s = b.name(payload);
            Some(b.mk_flagged(Node::Str(s), sym))
        }
    }
}

#[cfg(all(test, target_pointer_width = "64"))]
mod tests {
    use super::*;
    use std::panic::{AssertUnwindSafe, catch_unwind};

    #[test]
    fn no_count_passes_its_bits() {
        let full = |work: &mut dyn FnMut() -> Res| {
            let met = catch_unwind(AssertUnwindSafe(work));
            met.is_err_and(|it| it.downcast_ref() == Some(&Limit::Rows))
        };
        // (zeros that are not touched take no memory)
        let mut frame = vec![0; (1 << 31) + 8];
        frame[..5].copy_from_slice(&[128, 128, 128, 128, 4]);
        assert!(full(&mut || Reader(&frame).texts().map(drop)));
        assert_eq!(Reader(&frame[..1 << 10]).texts(), Err(CUT));
        frame[4] = 8;
        let g = Globals::new(1 << 16);
        let (mut buf, mut told, mut meter) = Default::default();
        let mut l = Loader::new(&g, &mut buf, &mut told, &mut meter, 0);
        assert!(full(&mut || l.nodes(&mut Reader(&frame), None)));
    }
}
