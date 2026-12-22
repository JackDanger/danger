// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Terms: one hash-consed store for all threads. Equal ids are equal terms, and the other way round.
//!
//! A node is three words (tag, flags, weight and length; the mask of its free variables; a link), then its operands.
//! If it is long, or a variable from 31 on is free, the second word has the length; bound and mask lie behind the operands.

use crate::globals::{ConId, DataId, DefId, RecId, SymId};
use crate::limit::{Grown, filled};
use crate::limit::{Limit, Meter, limit};
use crate::raw::{Apart, Chunk, LONGEST, Near, Table, Words, as_words, words_as, zeroed};
use std::hash::{BuildHasher, RandomState};
use std::sync::atomic::{AtomicU32, AtomicU64, AtomicUsize, Ordering::*};
use std::sync::{Arc, Mutex, RwLock, RwLockReadGuard};

macro_rules! ids {
    ($($(#[$doc:meta])* $name:ident),*) => { $(
        $(#[$doc])*
        #[derive(Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord, Debug, Default)]
        #[repr(transparent)]
        pub struct $name(pub u32);
    )* };
}
pub(crate) use ids;
ids!(
    Tm,
    /// An interned string: a label, an item's name, or a text literal.
    Name,
    /// An interned level (level.rs).
    Level,
    /// An interned list of levels.
    Levels,
    /// An interned list of names.
    Labels,
    /// An interned list of words, for whoever wants one id for it in all threads.
    List
);

impl Levels {
    pub const NONE: Levels = Levels(0);

    /// The list is known to be the first parameters in order: such lists fill the first chunk of the store.
    pub fn stand_for_themselves(self) -> bool {
        self.0 < 1 << 10
    }
}

/// Numerals below this are [`Node::Nat`], the others [`Node::Big`].
pub const SMALL: u64 = 1 << 59;
/// An application has at most this many arguments, or, of an eliminator, its parameters, motives and methods; only with
/// that many is it the head of another.
pub const MAX_ARGS: usize = 64;

/// The text holds a former of the cube (a dimension, a face, a Kan operation, an extension type, a subtype or a system).
pub const DIM: u8 = 1;
/// The text names a symbol, or an item that has this flag: a definition, or a declaration that names another item or a literal.
pub const SYM: u8 = 2;
/// The text names a level parameter.
pub const LEVEL: u8 = 4;
/// The mask may hold variables that do not occur, and those past it are not listed.
pub const FUZZY: u8 = 8;

/// What a λ binds.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Binder {
    Term,
    Dim,
    Cof,
    Proof(Tm),
}

/// A node as it is read and made. ↑: under one more variable. Variables of all classes share one numbering.
#[derive(Clone, Copy, Debug)]
pub enum Node<'a> {
    Var(u32),
    Def(DefId, Levels),
    /// type, value, body ↑
    Let(Tm, Tm, Tm),
    /// type, term
    The(Tm, Tm),
    Type(Level),
    /// domain, codomain ↑
    Pi(Tm, Tm),
    /// body ↑; [`Terms::lams`] sees through a run of them
    Lam(Binder, Tm),
    App(Tm, &'a [Tm]),
    /// field k is under the k earlier ones
    RecTy(Labels, &'a [Tm]),
    Rec(Labels, &'a [Tm]),
    Proj(Tm, Name),
    Data(DataId, u32, Levels),
    /// declaration, sort, levels, and how many parameters, motives and methods it takes, and how many indices
    Elim(DataId, u32, Levels, u32, u32),
    Con(ConId, &'a [Tm]),
    PathCon(ConId, Levels),
    Record(RecId, Levels),
    Nat(u64),
    /// the digits in base 2³², the least first, the last not zero
    Big(&'a [u32]),
    Char(char),
    Str(Name),
    Interval,
    Zero,
    One,
    CofSort,
    Eq(Tm, Tm),
    And(Tm, Tm),
    Or(Tm, Tm),
    Top,
    Bot,
    Sym(SymId),
    PrfSort(Tm),
    Star,
    /// the number of dimensions, and under them the family and the faces [φ, u]
    Ext(u32, Tm, &'a [[Tm; 2]]),
    /// body ↑
    ExtLam(Tm),
    ExtApp(Tm, &'a [Tm]),
    /// A, φ, u
    Sub(Tm, Tm, Tm),
    InS(Tm),
    OutS(Tm),
    Sys(&'a [[Tm; 2]]),
    /// r, s, line ↑, term
    Coe([Tm; 4]),
    FCoe([Tm; 4]),
    /// r, s, line ↑ (a sort at its parameters), term; indices
    TCoe([Tm; 4], &'a [Tm]),
    /// r, s, A, cap; tubes [φ, u ↑]
    HCom([Tm; 4], &'a [[Tm; 2]]),
    /// r, s, A, term; tubes [φ, B ↑]
    Cap([Tm; 4], &'a [[Tm; 2]]),
    /// r, s, A, cap; sides [φ, B ↑, u]
    Box([Tm; 4], &'a [[Tm; 3]]),
    /// r, A, B, e
    V([Tm; 4]),
    /// r, A, B, e, u, v
    VIn([Tm; 6]),
    /// r, A, B, e, t
    VProj([Tm; 5]),
    // Never read from a frame.
    /// the term in the environment made of these, outermost first
    Moved(Tm, &'a [Tm]),
    /// a partial element whose proof takes no index
    Delay(Tm),
    /// evaluated when its head form is needed
    Later(Tm),
    /// an operation of kan.rs on the values of these
    Prim(u32, &'a [Tm]),
}

/// The tags of nodes: those of the wire, then the store's own.
pub(crate) mod tag {
    macro_rules! tags { ($($name:ident),*) => { #[allow(clippy::upper_case_acronyms, clippy::enum_variant_names)] enum T { $($name),* } $(pub const $name: u8 = T::$name as u8;)* } }
    tags!(
        VAR, DEF, LET, THE, TYPE, PI, LAM, APP, RECTY, REC, PROJ, DATATY, CON, ELIM, PATHCON,
        RECORDTY, ITYPE, I0, I1, COFTYPE, COFEQ, COFAND, COFOR, COFTOP, COFBOT, PRFTYPE, PRF, BIND,
        ILAM, CLAM, LAMP, EXT, EXTBODY, EXTLAM, EXTAPP, SUBTY, INS, OUTS, SYS, COE, FCOE, TCOE,
        HCOM, VTY, VIN, VPROJ, BOX, CAP, LIT, COFSYM, SPEC, NAT, BIG, CHAR, STR, MOVED, DELAY,
        LATER, PRIM, LIST, BYTES, MAX
    );
}
use tag::*;

/// How many operands at the front are no children.
#[inline(always)]
fn plain(tag: u8, len: usize) -> usize {
    match tag {
        LAM | ILAM | CLAM | LAMP => 2,
        RECTY | REC | PROJ | CON | EXT | MOVED | PRIM => 1,
        LIST | VAR | DEF | TYPE | DATATY | ELIM | PATHCON | RECORDTY | NAT | BIG | CHAR | STR
        | COFSYM | BYTES | MAX => len,
        _ => 0,
    }
}

/// How many more variables are bound over child `k`.
#[inline(always)]
fn binds(tag: u8, first: u32, k: usize) -> u32 {
    match tag {
        LAM | ILAM | CLAM | EXTLAM => 1,
        PI | LAMP => u32::from(k == 1),
        LET | COE | FCOE | TCOE => u32::from(k == 2),
        RECTY => k as u32,
        EXT => first,
        HCOM | CAP => u32::from(k >= 4 && k % 2 == 1),
        BOX => u32::from(k >= 4 && k % 3 == 2),
        _ => 0,
    }
}

const HEAD: usize = 3;
/// In the link of a node: it is in a draft.
const DRAFT: u32 = 1 << 31;
/// In the second word: the node's bound and mask lie behind its operands.
const WIDE: u32 = 1 << 31;
/// In the place of a length that is this or more.
const LONG: u32 = (1 << 14) - 1;
pub const DEEP: u64 = 1 << 63;
/// A node lists its variables from 63 on behind its operands, if they are no more than this.
const MAX_FAR: usize = 128;
const DOORS: usize = 32;
/// Places that a builder reserves in the table at a time.
const BATCH: usize = 1 << 10;

/// The nodes by their hashes. A row has a node's hash above its id.
struct Rows {
    rows: Table<AtomicU64>,
}

impl Rows {
    fn new(len: usize) -> Option<Arc<Rows>> {
        zeroed(len).map(|rows| Arc::new(Rows { rows }))
    }

    /// Where the search for a node begins.
    #[inline(always)]
    fn home(&self, hash: u32) -> usize {
        ((u64::from(hash) * self.rows.len() as u64) >> 32) as usize
    }

    /// The row's node, if it may have this hash; 0 of a free row.
    #[inline(always)]
    fn node(row: u64, hash: u32) -> Option<u32> {
        ((row >> 32) as u32 == hash || row == 0).then_some(row as u32)
    }
}

pub struct Terms {
    words: Words,
    /// behind each of these doors, so that threads do not meet at one lock
    table: [Apart<RwLock<Arc<Rows>>>; DOORS],
    growing: Mutex<()>,
    /// the room of drafts that were dropped, beyond what their pens keep
    spare: Mutex<Vec<Chunk>>,
    pens: AtomicUsize,
    /// of the session, so that no text can be written to crowd the table
    seed: u32,
    /// places of the table that are taken or reserved
    taken: Apart<AtomicUsize>,
}

/// One step of a hash.
#[inline(always)]
pub(crate) fn step(h: u32, x: u32) -> u32 {
    let z = h.wrapping_mul(0x9E37_79B1).wrapping_add(x);
    let z = (z ^ z >> 16).wrapping_mul(0x85EB_CA6B);
    z ^ z >> 13
}

/// The operands of a name's node.
fn spelled(bytes: &[u8]) -> impl Iterator<Item = u32> {
    let (whole, rest) = bytes.as_chunks();
    let last = rest.iter().rev().fold(0, |w, &b| w << 8 | u32::from(b));
    let words = whole.iter().map(|&c| u32::from_le_bytes(c));
    [bytes.len() as u32].into_iter().chain(words).chain([last])
}

/// How many operands the node has.
#[inline(always)]
fn len(it: Near) -> usize {
    match it.word(0) >> 18 {
        LONG => (it.word(1) % WIDE) as usize,
        short => short as usize,
    }
}

impl Terms {
    /// With room for so many words.
    pub fn new(words: usize) -> Terms {
        let words = Words::new(words);
        let table = Rows::new(8 * BATCH).unwrap_or_else(|| limit(Limit::Memory));
        let terms = Terms {
            growing: Mutex::default(),
            spare: Mutex::default(),
            pens: AtomicUsize::new(0),
            seed: RandomState::new().hash_one(0) as u32,
            words,
            table: std::array::from_fn(|_| Apart(RwLock::new(table.clone()))),
            taken: Apart(AtomicUsize::new(0)),
        };
        // a pen of their own, which no other list is written with
        let pen = &mut Pen::default();
        assert!((1..=24).all(|n| terms.build(pen).identity(n).stand_for_themselves()));
        terms
    }

    #[inline(always)]
    fn head(&self, t: u32) -> u32 {
        self.words.word(t as usize)
    }

    #[inline(always)]
    fn ops(&self, t: u32) -> &[u32] {
        let it = self.words.near(t as usize);
        it.run(HEAD, len(it))
    }

    fn hash(&self, tag: u8, ops: &[u32]) -> u32 {
        (ops.iter()).fold(self.seed ^ u32::from(tag), |h, &w| step(h, w))
    }

    /// The first node that was made to last over this one as its youngest child.
    #[inline(always)]
    #[allow(unsafe_code)]
    fn first_over(&self, t: u32) -> &AtomicU32 {
        // SAFETY: it is a node's third word, which `write` lays before the id is known, and no other reader of this file takes.
        unsafe { self.words.cell(t as usize + 2) }
    }

    /// [`DIM`], [`SYM`], [`LEVEL`].
    #[inline(always)]
    pub fn flags(&self, t: Tm) -> u8 {
        (self.head(t.0) >> 6) as u8 & 15
    }

    /// Bit i: the variable i occurs, i < 63. Bit 63: a later one does. Of a [`FUZZY`] node it may have more bits.
    #[inline(always)]
    pub fn mask(&self, t: Tm) -> u64 {
        match self.words.word(t.0 as usize + 1) {
            narrow @ ..WIDE => narrow.into(),
            _ => {
                let [low, high] = [1, 2].map(|k| self.words.word(self.behind(t) + k));
                u64::from(low) | u64::from(high) << 32
            }
        }
    }

    /// Fetches these nodes into the cache, since they are about to be read.
    #[inline(always)]
    pub fn ahead(&self, all: &[Tm]) {
        (all.iter()).for_each(|t| self.words.near(t.0 as usize).fetch());
    }

    /// Of a wide node.
    #[inline]
    fn behind(&self, t: Tm) -> usize {
        t.0 as usize + HEAD + (self.words.word(t.0 as usize + 1) % WIDE) as usize
    }

    /// The free variables from 63 on, in order, of a term that has some; None if it is [`FUZZY`].
    #[inline]
    pub fn far(&self, t: Tm) -> Option<&[u32]> {
        let end = self.behind(t) + 3;
        (self.flags(t) & FUZZY == 0).then(|| self.words.get(end + 1, self.words.word(end) as usize))
    }

    /// One more than the largest free variable; 0 if the term is closed.
    #[inline(always)]
    pub fn loose(&self, t: Tm) -> u32 {
        match self.words.word(t.0 as usize + 1) {
            narrow @ ..WIDE => 32 - narrow.leading_zeros(),
            _ => self.words.word(self.behind(t)),
        }
    }

    #[inline(always)]
    pub fn closed(&self, t: Tm) -> bool {
        self.loose(t) == 0
    }

    /// The size of the term as a tree, or 255 if that is less.
    #[inline(always)]
    pub fn weight(&self, t: Tm) -> u8 {
        (self.head(t.0) >> 10) as u8
    }

    /// Of a λ: how many λs of any class it begins with, and the body under them.
    #[inline(always)]
    pub fn lams(&self, t: Tm) -> (u32, Tm) {
        let it = self.words.near(t.0 as usize);
        match it.word(0) as u8 & 63 {
            LAM | ILAM | CLAM | LAMP => (it.word(HEAD), Tm(it.word(HEAD + 1))),
            _ => (0, t),
        }
    }

    /// The children, each with the number of variables bound over it. (Of `Moved`: the environment alone.)
    pub fn kids(&self, t: Tm) -> impl Iterator<Item = (Tm, u32)> {
        let (tag, o) = (self.head(t.0) as u8 & 63, self.ops(t.0));
        let first = o.first().copied().unwrap_or(0);
        let each = move |(k, &c)| (Tm(c), binds(tag, first, k));
        o[plain(tag, o.len())..].iter().enumerate().map(each)
    }

    /// Whether a variable in `lo..hi` occurs: exact, whatever the mask says.
    pub fn mentions(&self, meter: &mut Meter, t: Tm, lo: u32, hi: u32) -> bool {
        let mut seen = crate::hash::Set::default();
        let mut work = vec![(t, 0)];
        while let Some((t, d)) = work.pop() {
            let (lo, hi) = (lo + d, (hi + d).min(self.loose(t)));
            if lo >= hi {
                continue;
            }
            if hi == self.loose(t) {
                return true;
            }
            if hi <= 63 {
                let some = self.mask(t) >> lo & !(u64::MAX << (hi - lo)) != 0;
                if !some || self.flags(t) & FUZZY == 0 {
                    if some {
                        return true;
                    }
                    continue;
                }
            }
            if seen.insert((t, d)) {
                let before = work.len();
                work.extend(self.kids(t).map(|(c, k)| (c, d + k)));
                meter.tick((work.len() - before) as u64);
            }
        }
        false
    }

    pub fn levels(&self, l: Levels) -> &[Level] {
        words_as(self.ops(l.0))
    }

    pub fn labels(&self, l: Labels) -> &[Name] {
        words_as(self.ops(l.0))
    }

    pub fn list(&self, l: List) -> &[u32] {
        self.ops(l.0)
    }

    /// The constant, then each parameter with its offset; a number is two words.
    pub(crate) fn level_words(&self, l: Level) -> &[u32] {
        self.ops(l.0)
    }

    pub fn bytes(&self, n: Name) -> Vec<u8> {
        let o = self.ops(n.0);
        o[1..]
            .iter()
            .flat_map(|w| w.to_le_bytes())
            .take(o[0] as usize)
            .collect()
    }

    /// The operands of a node of this tag. (These five read a form or two without the whole match.)
    #[inline(always)]
    fn tagged<const N: usize>(&self, t: Tm, tag: u8) -> Option<[u32; N]> {
        let it = self.words.near(t.0 as usize);
        (it.word(0) as u8 & 63 == tag).then(|| std::array::from_fn(|k| it.word(HEAD + k)))
    }

    #[inline(always)]
    pub fn var(&self, t: Tm) -> Option<u32> {
        self.tagged(t, VAR).map(|[x]| x)
    }

    #[inline(always)]
    pub fn nat(&self, t: Tm) -> Option<u64> {
        self.tagged(t, NAT)
            .map(|[low, high]| u64::from(low) | u64::from(high) << 32)
    }

    #[inline(always)]
    pub fn def(&self, t: Tm) -> Option<(DefId, Levels)> {
        self.tagged(t, DEF).map(|[d, ls]| (DefId(d), Levels(ls)))
    }

    #[inline(always)]
    pub fn app(&self, t: Tm) -> Option<(Tm, &[Tm])> {
        let it = self.words.near(t.0 as usize);
        let args = || words_as(it.run(HEAD + 1, len(it).wrapping_sub(1)));
        (it.word(0) as u8 & 63 == APP).then(|| (Tm(it.word(HEAD)), args()))
    }

    /// Of an eliminator at arguments: its sort, how many indices it takes, and the arguments.
    #[inline(always)]
    pub fn cases(&self, t: Tm) -> Option<(u32, usize, &[Tm])> {
        let (e, args) = self.app(t)?;
        self.tagged(e, ELIM)
            .map(|[_, sort, _, _, indices]| (sort, indices as usize, args))
    }

    #[inline(always)]
    pub fn node(&self, t: Tm) -> Node<'_> {
        use Node::*;
        // (no arm can fail, so that a match on a few forms reads those alone)
        let it = self.words.near(t.0 as usize);
        let w = |k: usize| it.word(HEAD + k);
        let o = |k: usize| Tm(w(k));
        let from = |k: usize| words_as::<Tm>(it.run(HEAD + k, len(it).wrapping_sub(k)));
        let four = || [o(0), o(1), o(2), o(3)];
        match it.word(0) as u8 & 63 {
            VAR => Var(w(0)),
            DEF => Def(DefId(w(0)), Levels(w(1))),
            LET => Let(o(0), o(1), o(2)),
            THE => The(o(0), o(1)),
            TYPE => Type(Level(w(0))),
            PI => Pi(o(0), o(1)),
            LAM => Lam(Binder::Term, o(2)),
            ILAM => Lam(Binder::Dim, o(2)),
            CLAM => Lam(Binder::Cof, o(2)),
            LAMP => Lam(Binder::Proof(o(2)), o(3)),
            APP => App(o(0), from(1)),
            RECTY => RecTy(Labels(w(0)), from(1)),
            REC => Rec(Labels(w(0)), from(1)),
            PROJ => Proj(o(1), Name(w(0))),
            DATATY => Data(DataId(w(0)), w(1), Levels(w(2))),
            ELIM => Elim(DataId(w(0)), w(1), Levels(w(2)), w(3), w(4)),
            CON => Con(ConId(w(0)), from(1)),
            PATHCON => PathCon(ConId(w(0)), Levels(w(1))),
            RECORDTY => Record(RecId(w(0)), Levels(w(1))),
            NAT => Nat(u64::from(w(0)) | u64::from(w(1)) << 32),
            BIG => Big(as_words(from(0))),
            CHAR => Char(char::from_u32(w(0)).unwrap_or_default()),
            STR => Str(Name(w(0))),
            ITYPE => Interval,
            I0 => Zero,
            I1 => One,
            COFTYPE => CofSort,
            COFEQ => Eq(o(0), o(1)),
            COFAND => And(o(0), o(1)),
            COFOR => Or(o(0), o(1)),
            COFTOP => Top,
            COFBOT => Bot,
            COFSYM => Sym(SymId(w(0))),
            PRFTYPE => PrfSort(o(0)),
            PRF => Star,
            EXT => Ext(w(0), o(1), from(2).as_chunks().0),
            EXTLAM => ExtLam(o(0)),
            EXTAPP => ExtApp(o(0), from(1)),
            SUBTY => Sub(o(0), o(1), o(2)),
            INS => InS(o(0)),
            OUTS => OutS(o(0)),
            SYS => Sys(from(0).as_chunks().0),
            COE => Coe(four()),
            FCOE => FCoe(four()),
            TCOE => TCoe(four(), from(4)),
            HCOM => HCom(four(), from(4).as_chunks().0),
            CAP => Cap(four(), from(4).as_chunks().0),
            BOX => Box(four(), from(4).as_chunks().0),
            VTY => V(four()),
            VIN => VIn([0, 1, 2, 3, 4, 5].map(o)),
            VPROJ => VProj([0, 1, 2, 3, 4].map(o)),
            MOVED => Moved(o(0), from(1)),
            DELAY => Delay(o(0)),
            LATER => Later(o(0)),
            PRIM => Prim(w(0), from(1)),
            _ => unreachable!("no term"),
        }
    }

    /// A builder. It holds up the table's growth while it lives: keep it for a short run of calls, and never make two.
    pub fn build<'a>(&'a self, pen: &'a mut Pen) -> Builder<'a> {
        Builder {
            terms: self,
            table: None,
            pen,
        }
    }

    /// Puts a new node into the store.
    fn write(&self, pen: &mut Pen, drafted: bool, tag: u8, flags: u8, ops: &[u32]) -> u32 {
        let (mut flags, mut mask, mut loose, mut weight) = (flags, 0, 0, 1u8);
        let first = ops.first().copied().unwrap_or(0);
        let most = if matches!(tag, BYTES | BIG) {
            LONGEST
        } else {
            LONGEST / 2
        };
        if ops.len() + HEAD >= most || tag == VAR && first >= (1 << 24) - 1 {
            limit(Limit::Rows)
        }
        let tidy = |far: &mut Vec<u32>| {
            if !far.is_sorted_by(|a, b| a < b) {
                far.sort_unstable();
                far.dedup();
            }
            if far.len() > MAX_FAR { FUZZY } else { 0 }
        };
        let [mut far, mut whole] = std::mem::take(&mut pen.wide);
        far.clear();
        if tag == VAR {
            (mask, loose) = (1 << first.min(63), first + 1);
            far.extend((first >= 63).then_some(first));
        }
        if matches!(tag, ITYPE..=CAP | COFSYM | PRIM) {
            flags |= DIM;
        }
        for (k, &c) in ops[plain(tag, ops.len())..].iter().enumerate() {
            let (c, under) = (Tm(c), binds(tag, first, k));
            let (m, l) = (self.mask(c), self.loose(c).saturating_sub(under));
            flags |= self.flags(c);
            (weight, loose) = (weight.saturating_add(self.weight(c)), loose.max(l));
            if m < DEEP {
                mask |= m.checked_shr(under).unwrap_or(0);
            } else if let Some(known) = self.far(c) {
                mask |= (m - DEEP).checked_shr(under).unwrap_or(0);
                for x in known.iter().filter_map(|x| x.checked_sub(under)) {
                    mask |= 1 << x.min(63);
                    far.extend((x >= 63 && flags & FUZZY == 0).then_some(x));
                }
                if far.len() > 4 * MAX_FAR {
                    flags |= tidy(&mut far);
                }
            } else if l > 0 {
                // of the variables from 63 on it is known only that they lie below the bound
                let unknown = 63u32.saturating_sub(under)..l.min(63);
                let ones = |n: u32| (1u64 << n) - 1;
                mask |= (m - DEEP).checked_shr(under).unwrap_or(0) | if l > 63 { DEEP } else { 0 };
                mask |= ones(unknown.end.max(unknown.start)) - ones(unknown.start);
            }
        }
        if mask == 0 {
            flags &= !FUZZY;
        } else if mask >= DEEP {
            flags |= tidy(&mut far);
        }
        let len = ops.len() as u32;
        let head = u32::from(tag) | u32::from(flags) << 6 | u32::from(weight) << 10;
        let wide = loose > 31 || len >= LONG;
        assert!(wide || loose == 64 - mask.leading_zeros());
        let second = if wide { WIDE | len } else { mask as u32 };
        let link = if drafted { DRAFT } else { 0 };
        let head = [head | len.min(LONG) << 18, second, link];
        if wide {
            let far = if flags & FUZZY == 0 { &far[..] } else { &[] };
            whole.clear();
            whole.extend_from_slice(ops);
            whole.extend([loose, mask as u32, (mask >> 32) as u32, far.len() as u32]);
            whole.extend_from_slice(far);
        }
        let (tail, low) = (if wide { &whole } else { ops }, matches!(tag, LIST | MAX));
        let chunk = &mut pen.chunks[if drafted { 2 } else { usize::from(low) }];
        if chunk.room() < HEAD + tail.len() {
            // (the least that is large enough, so that a draft that comes again needs no more)
            let least = |all: &mut Vec<Chunk>| {
                let fit = (0..all.len()).filter(|&k| all[k].room() >= HEAD + tail.len());
                fit.min_by_key(|&k| all[k].room()).map(|k| all.remove(k))
            };
            let shared = || least(&mut self.spare.lock().expect("spare"));
            let spare = drafted.then(|| least(&mut pen.draft.spare).or_else(shared));
            let new = (spare.flatten())
                .or_else(|| self.words.chunk(low && !drafted, HEAD + tail.len()))
                .or_else(shared);
            let none = || {
                // (much room in small pieces is no full store: a new session would have it whole)
                let left: usize = self
                    .spare
                    .lock()
                    .expect("spare")
                    .iter()
                    .map(Chunk::room)
                    .sum();
                let full = self.words.ended() && left < LONGEST;
                limit(if full { Limit::Ids } else { Limit::Memory })
            };
            let full = std::mem::replace(chunk, new.unwrap_or_else(none));
            pen.draft.filled.extend(drafted.then_some(full));
        }
        // SAFETY: no id that is in use names the free part of a pen's chunk: it is new, or held a draft that was dropped.
        #[allow(unsafe_code)]
        let t = unsafe { self.words.push(chunk, &head, tail) };
        if whole.capacity() < 1 << 12 {
            pen.wide = [far, whole];
        }
        t
    }

    /// Reserves a batch of places in the table. Once it is three quarters full, one thread makes a wider one, and the others go on up to seven eighths.
    fn reserve(&self, door: usize) {
        let taken = self.taken.0.fetch_add(BATCH, Relaxed) + BATCH;
        let len = || self.table[door].0.read().expect("the table").rows.len();
        let fits = |eighths| taken * 8 <= len() * eighths;
        if fits(6) {
            return;
        }
        let alone = match self.growing.try_lock().ok() {
            None if fits(7) => return,
            it => it.unwrap_or_else(|| self.growing.lock().expect("the table")),
        };
        if fits(6) {
            return;
        }
        let wider = Rows::new(2 * len().max(taken)).or_else(|| Rows::new(taken / 2 * 3));
        let Some(wider) = wider else {
            drop(alone);
            limit(Limit::Memory)
        };
        // (each page of 4 KiB is touched before the doors are shut, and the old table is unmapped after they open)
        (wider.rows.iter().step_by(512)).for_each(|row| row.store(0, Relaxed));
        let mut doors = (self.table.each_ref()).map(|door| door.0.write().expect("the table"));
        let old = doors[0].clone();
        for row in old
            .rows
            .iter()
            .map(|row| row.load(Relaxed))
            .filter(|&row| row != 0)
        {
            let mut at = wider.home((row >> 32) as u32);
            while wider.rows[at].load(Relaxed) != 0 {
                at = if at + 1 < wider.rows.len() { at + 1 } else { 0 };
            }
            wider.rows[at].store(row, Relaxed);
        }
        doors.iter_mut().for_each(|door| **door = wider.clone());
        drop(doors);
    }
}

/// What a thread keeps between its builders.
#[derive(Default)]
pub struct Pen {
    /// for what lasts, for what is low, and for the nodes of a draft
    chunks: [Chunk; 3],
    draft: Draft,
    reserved: usize,
    door: Option<usize>,
    ops: Vec<u32>,
    /// room in which a wide node is laid out
    wide: [Vec<u32>; 2],
    seen: Vec<([u32; 3], u32)>,
}

/// Nodes that no other pen can find until they are kept, and whose room is used again if they are not.
#[derive(Default)]
struct Draft {
    open: bool,
    /// of a task's pen: its levels and lists are the draft, once it has asked for many
    lists: bool,
    asked: u32,
    /// a node's hash above its id; a power of two of them, and those that are taken
    table: Vec<u64>,
    taken: Grown<u32>,
    rows: Grown<u32>,
    /// the chunks that it has written in and left
    filled: Vec<Chunk>,
    spare: Vec<Chunk>,
}

impl Draft {
    fn put(&mut self, it: u64) {
        self.rows.push(it as u32);
        let mut old = Vec::new();
        if 2 * self.taken.len() >= self.table.len() {
            let wider = filled(4 * (self.taken.len() + 1).next_power_of_two(), 0);
            old = std::mem::replace(&mut self.table, wider);
            self.taken.clear();
        }
        let last = self.table.len() - 1;
        for it in old.into_iter().filter(|&it| it != 0).chain([it]) {
            let mut at = (it >> 32) as usize & last;
            while self.table[at] != 0 {
                at = (at + 1) & last;
            }
            // (in this order, since the list may find no room)
            self.taken.push(at as u32);
            self.table[at] = it;
        }
    }

    fn close(&mut self) {
        match self.table.len() {
            ..=4096 => (self.taken.iter()).for_each(|&at| self.table[at as usize] = 0),
            _ => (self.table, self.taken) = Default::default(),
        }
        self.taken.clear();
        self.rows.clear();
        self.filled.clear();
        self.open = false;
    }
}

impl Pen {
    /// From now on nodes with children, and literals, are a draft.
    pub fn begin_draft(&mut self) {
        assert!(!self.draft.open);
        self.chunks[2].mark();
        self.draft.open = true;
    }

    /// For a task, which may compute any number of levels and sets of symbols.
    pub fn begin_task(&mut self, terms: &Terms) {
        if self.draft.open {
            self.seen.clear();
        }
        self.drop_draft(terms);
        (self.draft.lists, self.draft.asked) = (true, 0);
    }

    fn draft_lists(&mut self, terms: &Terms) -> bool {
        self.draft.asked += 1;
        if self.draft.asked > 1 << 10 || terms.words.low_taken() > 1 << 22 {
            self.begin_draft();
        }
        self.draft.open
    }

    /// The ids of the draft's nodes will name other nodes.
    pub fn drop_draft(&mut self, terms: &Terms) {
        if self.draft.open {
            if let Some(first) = self.draft.filled.first_mut() {
                std::mem::swap(first, &mut self.chunks[2]);
            }
            self.chunks[2].take_back();
            for mut chunk in self.draft.filled.drain(..) {
                chunk.take_back();
                // (a few of the usual size keep their pages)
                if self.draft.spare.len() >= 8 || chunk.room() > 1 << 16 {
                    // SAFETY: what named this draft's nodes has ended with its part.
                    #[allow(unsafe_code)]
                    unsafe {
                        terms.words.recycle(&mut chunk)
                    };
                    terms.spare.lock().expect("spare").push(chunk);
                } else {
                    self.draft.spare.push(chunk);
                }
            }
            self.draft.close();
        }
    }
}

pub struct Builder<'a> {
    pub terms: &'a Terms,
    table: Option<RwLockReadGuard<'a, Arc<Rows>>>,
    pen: &'a mut Pen,
}

impl Builder<'_> {
    /// The id of the node with this tag and these operands; `flags` are its own, beside its children's.
    fn intern(&mut self, tag: u8, flags: u8, front: &[u32], rest: &[u32]) -> u32 {
        let mut ops = std::mem::take(&mut self.pen.ops);
        ops.clear();
        ops.extend(front.iter().chain(rest));
        let t = self.node(tag, flags, &ops);
        self.pen.ops = ops;
        t
    }

    /// Takes hold of the table, with room for a new node.
    pub(crate) fn hold(&mut self) {
        let terms = self.terms;
        let door = *(self.pen.door).get_or_insert_with(|| terms.pens.fetch_add(1, Relaxed) % DOORS);
        self.table = None;
        if self.pen.reserved == 0 {
            terms.reserve(door);
            self.pen.reserved = BATCH;
        }
        self.table = Some(terms.table[door].0.read().expect("the table"));
    }

    /// What `make` gives, which is a function of the key.
    #[inline]
    pub(crate) fn again(&mut self, key: [u32; 3], make: impl FnOnce(&mut Self) -> u32) -> u32 {
        self.pen.seen.resize(512, ([0; 3], 0));
        let row = step(step(key[0], key[1]), key[2]) as usize % 512;
        if self.pen.seen[row].0 != key || cfg!(antt_plain_way) {
            self.pen.seen[row] = (key, make(self));
        }
        self.pen.seen[row].1
    }

    /// The id of the node with this tag and these operands; `flags` are its own, beside its children's.
    #[inline]
    pub(crate) fn node(&mut self, tag: u8, flags: u8, ops: &[u32]) -> u32 {
        let (terms, kids) = (self.terms, &ops[plain(tag, ops.len())..]);
        // What a task derives is apart from what frames write, so that no draft depends on when it was derived.
        let apart = self.pen.draft.lists && !kids.is_empty();
        let same = |t: u32| terms.head(t) as u8 & 63 == tag && terms.ops(t) == ops;
        // A node over a child in the draft can only be in the draft; the first is noted in its youngest drafted child.
        let new = |kid: &&u32| terms.first_over(**kid).load(Relaxed) >= DRAFT;
        let open = self.pen.draft.open && !self.pen.draft.lists;
        let over_new = kids.iter().take_while(|_| open).filter(new).max();
        match over_new.map(|&kid| (kid, terms.first_over(kid).load(Relaxed) - DRAFT)) {
            Some((kid, 0)) => {
                let t = terms.write(self.pen, true, tag, flags, ops);
                terms.first_over(kid).store(DRAFT | t, Relaxed);
                self.pen.draft.rows.push(t);
                return t;
            }
            Some((_, t)) if same(t) => return t,
            _ => {}
        }
        let hash = terms.hash(tag, ops) ^ if apart { !0 } else { 0 };
        let is = |it: u64| (it >> 32) as u32 == hash && same(it as u32);
        let youngest = kids.iter().max().filter(|_| !apart);
        let drafted = match tag {
            LIST | MAX => {
                self.pen.draft.lists && (self.pen.draft.open || self.pen.draft_lists(terms))
            }
            _ if self.pen.draft.lists => false,
            _ => self.pen.draft.open && (!kids.is_empty() || matches!(tag, NAT..=STR)),
        };
        if !drafted {
            return self.lasting(
                youngest,
                || hash,
                same,
                |pen| terms.write(pen, false, tag, flags, ops),
            );
        }
        if self.table.is_none() {
            self.hold();
        }
        let (table, draft) = (self.table.as_ref().expect("held"), &self.pen.draft.table);
        let all = (table.home(hash)..table.rows.len())
            .chain(0..)
            .filter_map(|at| Rows::node(table.rows[at].load(Acquire), hash));
        let own = (u64::from(hash)..).map_while(|at| {
            draft
                .get(at as usize & draft.len().wrapping_sub(1))
                .copied()
        });
        // (its own first: what another pen adds meanwhile must not give a level a second id here)
        let found = own.take_while(|&it| it != 0).find(|&it| is(it));
        if let Some(it) = found {
            return it as u32;
        }
        if over_new.is_none() {
            let first = youngest.map(|&kid| terms.first_over(kid).load(Acquire));
            if let Some(t) = first.filter(|&t| t != 0 && same(t)) {
                return t;
            }
            if first != Some(0)
                && let Some(t) = all.take_while(|&t| t != 0).find(|&t| same(t))
            {
                return t;
            }
        }
        let t = terms.write(self.pen, true, tag, flags, ops);
        self.pen.draft.put(u64::from(hash) << 32 | u64::from(t));
        t
    }

    /// The node that `same` accepts, or else the one that `make` gives: the first over its youngest child is noted
    /// there, the others in the table.
    #[inline]
    fn lasting(
        &mut self,
        youngest: Option<&u32>,
        hash: impl Fn() -> u32,
        same: impl Fn(u32) -> bool,
        make: impl FnOnce(&mut Pen) -> u32,
    ) -> u32 {
        let Some(first) = youngest.map(|&kid| self.terms.first_over(kid)) else {
            return self.publish(hash(), same, make);
        };
        match first.load(Acquire) {
            0 => {
                let t = make(self.pen);
                match first.compare_exchange(0, t, AcqRel, Acquire) {
                    Ok(_) => t,
                    Err(other) if same(other) => other,
                    Err(_) => self.publish(hash(), same, |_| t),
                }
            }
            t if same(t) => t,
            _ => self.publish(hash(), same, make),
        }
    }

    /// The node that `same` accepts; if the table has none, the one that `make` gives is put into it.
    #[inline]
    fn publish(
        &mut self,
        hash: u32,
        same: impl Fn(u32) -> bool,
        make: impl FnOnce(&mut Pen) -> u32,
    ) -> u32 {
        if self.pen.reserved == 0 || self.table.is_none() {
            self.hold();
        }
        let table = self.table.as_ref().expect("held");
        let (mut at, mut make, mut made) = (table.home(hash), Some(make), 0);
        loop {
            let mut row = table.rows[at].load(Acquire);
            if row == 0 {
                if let Some(make) = make.take() {
                    made = make(self.pen);
                }
                let new = u64::from(hash) << 32 | u64::from(made);
                match table.rows[at].compare_exchange(0, new, AcqRel, Acquire) {
                    Ok(_) => {
                        self.pen.reserved -= 1;
                        return made;
                    }
                    Err(other) => row = other,
                }
            }
            if let Some(t) = Rows::node(row, hash).filter(|&t| same(t)) {
                return t;
            }
            at = if at + 1 < table.rows.len() { at + 1 } else { 0 };
        }
    }

    /// The draft's nodes last, and other pens find them. Where another pen has kept the same node meanwhile, that one
    /// takes its place, in `roots` too.
    pub fn keep_draft<'r>(&mut self, roots: impl IntoIterator<Item = &'r mut Tm>) {
        if !self.pen.draft.open {
            return;
        }
        // (whatever happens from here on, its room is not used again)
        let mut rows = std::mem::take(&mut self.pen.draft.rows);
        let (mut filled, mut passed) = (std::mem::take(&mut self.pen.draft.filled), 0);
        self.pen.draft.close();
        self.hold();
        let (terms, mut other) = (self.terms, crate::hash::Map::default());
        (rows.iter()).for_each(|&t| terms.first_over(t).store(0, Relaxed));
        for &t in &rows {
            if !other.is_empty() {
                let (tag, len) = (terms.head(t) as u8 & 63, terms.ops(t).len());
                let inner = usize::from(matches!(tag, LAM | ILAM | CLAM | LAMP));
                passed += filled[passed..]
                    .iter()
                    .take_while(|c| !c.since_mark(t as usize))
                    .count();
                let chunk = filled.get_mut(passed).unwrap_or(&mut self.pen.chunks[2]);
                for at in (plain(tag, len) - inner..len).map(|k| t as usize + HEAD + k) {
                    if let Some(&kept) = other.get(&terms.words.word(at)) {
                        // SAFETY: no other pen has this node's id yet, and no borrow of its operands is held here.
                        #[allow(unsafe_code)]
                        unsafe {
                            terms.words.mend(chunk, at, kept)
                        };
                    }
                }
            }
            let same = |a: u32| terms.head(a) == terms.head(t) && terms.ops(a) == terms.ops(t);
            let (tag, ops) = (terms.head(t) as u8 & 63, terms.ops(t));
            let youngest = ops[plain(tag, ops.len())..].iter().max();
            let kept = self.lasting(youngest, || terms.hash(tag, ops), same, |_| t);
            if kept != t {
                other.insert(t, kept);
            }
        }
        roots
            .into_iter()
            .for_each(|t| t.0 = *other.get(&t.0).unwrap_or(&t.0));
        rows.clear();
        self.pen.draft.rows = rows;
    }

    pub fn name(&mut self, bytes: &[u8]) -> Name {
        let mut ops = std::mem::take(&mut self.pen.ops);
        ops.clear();
        ops.extend(spelled(bytes));
        let name = self.node(BYTES, 0, &ops);
        self.pen.ops = ops;
        Name(name)
    }

    pub fn list(&mut self, words: &[u32]) -> List {
        List(if words.is_empty() {
            0
        } else {
            self.intern(LIST, 0, words, &[])
        })
    }

    pub fn labels(&mut self, names: &[Name]) -> Labels {
        Labels(self.list(as_words(names)).0)
    }

    pub fn levels(&mut self, levels: &[Level]) -> Levels {
        Levels(self.list(as_words(levels)).0)
    }

    pub(crate) fn level_node(&mut self, words: &[u32]) -> Level {
        Level(self.intern(MAX, 0, words, &[]))
    }

    fn open(&self, levels: Levels) -> u8 {
        let open = |&l| self.terms.level_scope(l) > 0;
        if self.terms.levels(levels).iter().any(open) {
            LEVEL
        } else {
            0
        }
    }

    pub fn var(&mut self, ix: u32) -> Tm {
        self.mk(Node::Var(ix))
    }

    /// `f` applied to `args`; `f` itself if there is none.
    pub fn app(&mut self, mut f: Tm, args: &[Tm]) -> Tm {
        let terms = self.terms;
        let room = |f| match terms.node(f) {
            Node::Elim(.., shared, _) => shared as usize,
            _ => MAX_ARGS,
        };
        let (all, mut args) = (&mut Vec::new(), args);
        if let Node::App(g, before) = terms.node(f)
            && before.len() < room(g)
            && !args.is_empty()
        {
            *all = [before, args].concat();
            (f, args) = (g, all);
        }
        while !args.is_empty() {
            let (now, later) = args.split_at(args.len().min(room(f)));
            (f, args) = (Tm(self.intern(APP, 0, &[f.0], as_words(now))), later);
        }
        f
    }

    /// Π over `doms`, the outermost first.
    pub fn pis(&mut self, doms: &[Tm], cod: Tm) -> Tm {
        doms.iter().rev().fold(cod, |b, &a| self.mk(Node::Pi(a, b)))
    }

    pub fn lams(&mut self, n: u32, body: Tm) -> Tm {
        (0..n).fold(body, |b, _| self.mk(Node::Lam(Binder::Term, b)))
    }

    /// The former of `t`, a text of a frame that has children, over other children.
    pub fn remake(&mut self, t: Tm, kids: &[Tm]) -> Tm {
        let (tag, ops) = (self.terms.head(t.0) as u8 & 63, self.terms.ops(t.0));
        match self.terms.node(t) {
            Node::Lam(Binder::Proof(_), _) => self.mk(Node::Lam(Binder::Proof(kids[0]), kids[1])),
            Node::Lam(binder, _) => self.mk(Node::Lam(binder, kids[0])),
            _ => Tm(self.intern(tag, 0, &ops[..plain(tag, ops.len())], as_words(kids))),
        }
    }

    pub fn mk(&mut self, n: Node<'_>) -> Tm {
        self.mk_flagged(n, 0)
    }

    /// A reference takes the [`SYM`] flag of what it names, a character or a text that of its sort:
    /// [`crate::globals::Globals::sym`].
    pub fn mk_flagged(&mut self, n: Node<'_>, flags: u8) -> Tm {
        use Node::*;
        let w = as_words::<Tm>;
        let mut go = |tag, front: &[u32], rest: &[u32]| Tm(self.intern(tag, 0, front, rest));
        match n {
            Var(ix) => go(VAR, &[ix], &[]),
            Let(a, t, u) => go(LET, w(&[a, t, u]), &[]),
            The(a, t) => go(THE, w(&[a, t]), &[]),
            Pi(a, b) => go(PI, w(&[a, b]), &[]),
            RecTy(l, ts) => go(RECTY, &[l.0], w(ts)),
            Rec(l, ts) => go(REC, &[l.0], w(ts)),
            Proj(t, l) => go(PROJ, &[l.0, t.0], &[]),
            Con(c, ts) => go(CON, &[c.0], w(ts)),
            Nat(n) => go(NAT, &[n as u32, (n >> 32) as u32], &[]),
            Big(digits) => go(BIG, digits, &[]),
            Char(c) => Tm(self.intern(CHAR, flags, &[c.into()], &[])),
            Str(s) => Tm(self.intern(STR, flags, &[s.0], &[])),
            Interval => go(ITYPE, &[], &[]),
            Zero => go(I0, &[], &[]),
            One => go(I1, &[], &[]),
            CofSort => go(COFTYPE, &[], &[]),
            Eq(a, b) => go(COFEQ, w(&[a, b]), &[]),
            And(a, b) => go(COFAND, w(&[a, b]), &[]),
            Or(a, b) => go(COFOR, w(&[a, b]), &[]),
            Top => go(COFTOP, &[], &[]),
            Bot => go(COFBOT, &[], &[]),
            Sym(p) => Tm(self.intern(COFSYM, SYM, &[p.0], &[])),
            PrfSort(a) => go(PRFTYPE, &[a.0], &[]),
            Star => go(PRF, &[], &[]),
            Ext(n, a, faces) => go(EXT, &[n, a.0], w(faces.as_flattened())),
            ExtLam(t) => go(EXTLAM, &[t.0], &[]),
            ExtApp(t, rs) => go(EXTAPP, &[t.0], w(rs)),
            Sub(a, c, u) => go(SUBTY, w(&[a, c, u]), &[]),
            InS(t) => go(INS, &[t.0], &[]),
            OutS(t) => go(OUTS, &[t.0], &[]),
            Sys(faces) => go(SYS, w(faces.as_flattened()), &[]),
            Coe(o) => go(COE, w(&o), &[]),
            FCoe(o) => go(FCOE, w(&o), &[]),
            TCoe(o, ix) => go(TCOE, w(&o), w(ix)),
            HCom(o, ts) => go(HCOM, w(&o), w(ts.as_flattened())),
            Cap(o, ts) => go(CAP, w(&o), w(ts.as_flattened())),
            Box(o, ts) => go(BOX, w(&o), w(ts.as_flattened())),
            V(o) => go(VTY, w(&o), &[]),
            VIn(o) => go(VIN, w(&o), &[]),
            VProj(o) => go(VPROJ, w(&o), &[]),
            Delay(t) => go(DELAY, &[t.0], &[]),
            Later(t) => go(LATER, &[t.0], &[]),
            Prim(op, ts) => go(PRIM, &[op], w(ts)),
            App(f, args) => self.app(f, args),
            Moved(t, at) => Tm(self.intern(MOVED, self.terms.flags(t) & !FUZZY, &[t.0], w(at))),
            Lam(binder, body) => {
                let (n, inner) = self.terms.lams(body);
                let (tag, kids): (_, &[Tm]) = match binder {
                    Binder::Term => (LAM, &[body]),
                    Binder::Dim => (ILAM, &[body]),
                    Binder::Cof => (CLAM, &[body]),
                    Binder::Proof(c) => (LAMP, &[c, body]),
                };
                Tm(self.intern(tag, 0, &[n + 1, inner.0], w(kids)))
            }
            Type(l) => {
                let open = if self.terms.level_scope(l) > 0 {
                    LEVEL
                } else {
                    0
                };
                Tm(self.intern(TYPE, open, &[l.0], &[]))
            }
            Def(d, l) => Tm(self.intern(DEF, flags | self.open(l), &[d.0, l.0], &[])),
            Record(r, l) => Tm(self.intern(RECORDTY, flags | self.open(l), &[r.0, l.0], &[])),
            PathCon(c, l) => Tm(self.intern(PATHCON, flags | self.open(l), &[c.0, l.0], &[])),
            Data(d, s, l) => Tm(self.intern(DATATY, flags | self.open(l), &[d.0, s, l.0], &[])),
            Elim(d, s, l, n, k) => {
                Tm(self.intern(ELIM, flags | self.open(l), &[d.0, s, l.0, n, k], &[]))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn threads_find_one_id_while_the_table_grows() {
        let terms = &Terms::new(1 << 24);
        let ids = |from: u64| {
            let pen = &mut Pen::default();
            let mut all = vec![Tm(0); 200_000];
            for n in (from..200_000).chain(0..from) {
                all[n as usize] = terms.build(pen).mk(Node::Nat(n));
            }
            all
        };
        let all = std::thread::scope(|s| {
            [0, 1, 2, 3, 3, 3]
                .map(|k| s.spawn(move || ids(k * 50_000)))
                .map(|it| it.join())
        });
        let last = ids(0);
        assert!(all.into_iter().all(|it| it.expect("no panic") == last));
    }

    #[test]
    fn the_room_of_a_dropped_draft_serves_all() {
        let (terms, pen) = (Terms::new(1 << 22), &mut Pen::default());
        let zero = terms.build(pen).mk(Node::Zero);
        pen.begin_draft();
        let fill = || (0..1 << 22).fold(zero, |t, _| terms.build(pen).mk(Node::InS(t)));
        assert!(std::panic::catch_unwind(std::panic::AssertUnwindSafe(fill)).is_err());
        pen.drop_draft(&terms);
        let other = &mut Pen::default();
        (0..500_000).fold(zero, |t, _| terms.build(other).mk(Node::OutS(t)));
    }

    #[test]
    fn a_draft_that_comes_again_takes_no_more_room() {
        let (terms, pen) = (Terms::new(1 << 22), &mut Pen::default());
        let zero = terms.build(pen).mk(Node::Zero);
        let tops = [(); 4].map(|()| {
            pen.begin_draft();
            let mut b = terms.build(pen);
            let wide = b.mk(Node::ExtApp(zero, &vec![zero; 70_000]));
            let less = b.mk(Node::ExtApp(wide, &vec![zero; 66_000]));
            b.mk(Node::InS(less));
            drop(b);
            pen.drop_draft(&terms);
            terms.words.top()
        });
        assert_eq!(tops[0], tops[3]);
    }
}
