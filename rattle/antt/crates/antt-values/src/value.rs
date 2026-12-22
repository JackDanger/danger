// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value is one word: a small numeral, another immediate, or an offset into the thread's heap.
//!
//! Bit 0 set: a numeral below 2⁶³ in the other bits. Else bits 1 to 4 are the tag, bit 5 says that a
//! term variable may occur, bits 6 to 21 are for dimensions, blanks and symbols, and the rest is the payload. An object
//! lies in the heap as [cells] row header parts… (machine.rs says what the row is for), and the offset is that of its first
//! part. Every part is a value, but for the bytes of a literal.

use crate::held::Held;
use crate::term::Levels;
use std::cell::Cell;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Val(pub u64);

/// The low bits tell objects apart too, for a table that goes by them.
impl std::hash::Hash for Val {
    #[inline(always)]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        state.write_u64(self.0 ^ self.0 >> SHIFT);
    }
}

/// From `Pi` on an object has a cell; from `Var` on it is neutral; from `Call` on it may compute.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Tag {
    Imm = 0,
    Nat = 1,
    Dim = 2,
    /// a constructor with no field
    Con0 = 4,
    /// a wide numeral or a text
    Lit = 6,
    Con = 8,
    /// whatever takes an argument and is not neutral
    Lam = 10,
    Rec = 12,
    Data = 14,
    /// the other head forms: the header's kind says which
    Obj = 16,
    Pi = 18,
    Var = 20,
    /// stuck: a rigid head, or an elimination of a stuck value
    Ne = 22,
    /// a definition at arguments, folded
    Call = 24,
    /// a computation put off
    Cell = 26,
    /// an elimination that waits for the head form of what it eliminates
    Flex = 28,
}

/// The immediates of `Tag::Imm`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Imm {
    None,
    Star,
    Interval,
    CofSort,
    Top,
    Bot,
    Type,
    CofVar,
    Symbol,
    Char,
}

macro_rules! kinds {
    ($($(#[$doc:meta])* $name:ident => $tag:ident,)*) => {
        /// What a heap object is. "Closure" means: aux is a node, the parts are a `Lenv`, the values of
        /// the node's free variables, the innermost first.
        #[derive(Clone, Copy, PartialEq, Eq, Debug)]
        pub enum Kind { $($(#[$doc])* $name,)* }
        impl Kind {
            const ALL: &[Kind] = &[$(Kind::$name,)*];
            pub const fn tag(self) -> Tag { match self { $(Kind::$name => Tag::$tag,)* } }
        }
    };
}

impl Kind {
    #[inline(always)]
    pub fn is_closure(self) -> bool {
        use Kind::*;
        matches!(self, Clo | Line | Cases | RecTy | Ext | Pi | Thunk | Unmet)
    }
}

kinds! {
    /// little-endian limbs of a numeral from 2⁶³ up, the last not zero
    Big => Lit,
    /// aux: length in bytes; parts: the bytes
    Str => Lit,
    /// aux: constructor; parts: fields
    Con => Con,
    /// closure of a λ of any class
    Clo => Lam,
    /// closure of a term under one more variable, which is the argument
    Line => Lam,
    /// aux: a dimension variable, which is abstracted; [value, substitution that waits]
    DimClo => Lam,
    /// aux: an operation of `kan`; parts: what it has captured
    Native => Lam,
    /// [thunk]: ignores its argument; a partial element
    Delay => Lam,
    /// closure of an eliminator at its parameters, motives and methods
    Cases => Lam,
    /// aux: declaration; [lenv, sort, arguments…], short of some
    ElimPart => Lam,
    DataPart => Lam,
    /// aux: record; [lenv, arguments…], short of some
    RecordPart => Lam,
    /// aux: constructor; [lenv, arguments…], short of some
    PathConPart => Lam,
    /// aux: labels; parts: fields
    Rec => Rec,
    /// aux: declaration; [lenv, sort, parameters…, indices…]
    Data => Data,
    /// aux: record; [lenv, parameters…]
    Record => Obj,
    /// closure
    RecTy => Obj,
    /// closure
    Ext => Obj,
    /// aux: the dimension's name; [function of the dimension]
    ExtLam => Obj,
    /// [A, φ, partial element]
    Sub => Obj,
    /// [value]
    InS => Obj,
    /// [φ]
    ProofSort => Obj,
    /// [r, s], [φ, ψ], [φ, ψ]
    CofEq => Obj,
    CofAnd => Obj,
    CofOr => Obj,
    /// laid out by `subst`
    Subst => Obj,
    /// [i, A, B, e]
    V => Obj,
    /// [i, u, v, A, B, e]; the last three are for readings alone, and may be `NONE`
    VIn => Obj,
    /// [r, s, cap, the tuple of A and (φ, line)…, (φ, side)…]; the same of the tuple
    Box => Obj,
    /// [r, s, type, cap, (φ, tube)…]
    HComType => Obj,
    FHCom => Obj,
    /// [r, s, line, argument]
    FCoe => Obj,
    /// aux: constructor; [lenv, parameters…, fields…, dimensions…]
    PathCon => Obj,
    /// [the context below, type, value]: names a context of the checker
    Entry => Obj,
    /// aux: node; [context, hypotheses, expected type or mode, lenv]: a judgment of the checker; the cell keeps its answer
    Asked => Pi,
    /// closure; the cell keeps the domain
    Pi => Pi,
    /// aux: that of part 0; [closure or cases, arguments…]: no value, but the key to what that came to
    Memo => Pi,
    /// the same, of its value with calls folded
    Unrolled => Pi,
    /// aux: de Bruijn level; [type, binder]
    Var => Var,
    /// aux: a blank; [the environment at which it stands, lenv]
    Blank => Ne,
    /// aux: how many entries, over a mark; [the entries before, the last entry, earlier links…]: scope.rs
    Link => Obj,
    /// aux: definition; [lenv, arguments…]: an axiom, a sealed constant outside its face, or an operation that does not answer
    Rigid => Ne,
    /// as `FCoe` and `FHCom`; [r, s, line, argument, indices…]
    StuckCoe => Ne,
    StuckHCom => Ne,
    StuckTCoe => Ne,
    /// closure of a system in which no face holds, as under a hypothesis that has not been assumed
    Unmet => Ne,
    /// aux: definition; [lenv, arguments…]
    Call => Call,
    /// the same of a sealed native operation at all its arguments
    Op => Call,
    /// closure of any term; the cell keeps its value, which may be folded
    Thunk => Cell,
    /// [value, substitution]
    Moved => Cell,
    /// [a cell that stands for its value, arguments…], or with aux, one more than a label, its field
    Put => Cell,
    Coe => Cell,
    HCom => Cell,
    TCoe => Cell,
    // Eliminations: part 0 is what is eliminated. The tag is `Ne` where that is stuck.
    /// [f, arguments…]; f is no `App`
    App => Flex,
    /// aux: label; [record]
    Proj => Flex,
    /// [e, dimensions…]
    ExtApp => Flex,
    /// [v]
    OutS => Flex,
    /// [v, i, A, B, e]
    VProj => Flex,
    /// [v, r, s, type, (φ, line)…]
    Cap => Flex,
    /// aux: sort; [scrutinee, a `Cases` or an `ElimPart` at the same arguments, indices…]
    Elim => Flex,
}

const SHIFT: u32 = 22;
pub const OPEN: u64 = 1 << 5;
/// The value may change when more symbols hold.
pub const SYM: u64 = 1 << 21;
pub const ATOMS: u64 = 0x3fff << 6;
/// A blank occurs, or did: a term's or a level's.
pub const META: u64 = 1 << 20;
const FLAGS: u64 = OPEN | SYM | ATOMS | META;

/// In place of the sort of what is not made: a `let` of cases, whose text is the payload;
pub(crate) const CASES: u32 = 1023;
/// an argument, whose text and environment lie at this place of the stack until its value does.
pub(crate) const ARGUMENT: u32 = 1022;

/// The aux of a `Delay` that is a line.
pub(crate) const CONSTANT: u32 = 1;

/// A dimension or cofibration variable.
pub type Atom = u32;

/// The atoms below this have a bit of their own, and the others share one.
pub const EXACT: Atom = 13;

pub const fn atom_bit(x: Atom) -> u64 {
    1 << (6 + if x < EXACT { x } else { EXACT })
}

impl Val {
    pub const NONE: Val = Val::imm(Imm::None, 0);
    /// In an environment: a place that a blank does not read.
    pub const DEAD: Val = Val::imm(Imm::None, 1);
    pub const STAR: Val = Val::imm(Imm::Star, 0);
    pub const INTERVAL: Val = Val::imm(Imm::Interval, 0);
    pub const COF_SORT: Val = Val::imm(Imm::CofSort, 0);
    pub const TOP: Val = Val::imm(Imm::Top, 0);
    pub const BOT: Val = Val::imm(Imm::Bot, 0);
    pub const ZERO: Val = Val(Tag::Dim as u64);
    pub const ONE: Val = Val(1 << SHIFT | Tag::Dim as u64);
    pub const MAX_NAT: u64 = u64::MAX >> 1;

    pub const fn imm(kind: Imm, n: u32) -> Val {
        let flags = match kind {
            Imm::CofVar => atom_bit(n),
            Imm::Symbol => SYM,
            _ => 0,
        };
        Val(((n as u64) << 4 | kind as u64) << SHIFT | flags)
    }

    pub fn nat(n: u64) -> Val {
        assert!(n <= Val::MAX_NAT);
        Val(n << 1 | 1)
    }

    pub const fn dim(x: Atom) -> Val {
        Val((x as u64 + 2) << SHIFT | atom_bit(x) | Tag::Dim as u64)
    }

    pub const fn con0(con: u32) -> Val {
        Val((con as u64) << SHIFT | Tag::Con0 as u64)
    }

    pub(crate) const fn object(at: usize, tag: Tag, flags: u64) -> Val {
        Val((at as u64) << SHIFT | flags | tag as u64)
    }

    /// The offset of an object; 0 of an immediate.
    #[inline(always)]
    pub(crate) fn offset(self) -> usize {
        if self.0 & 1 == 0 && self.0 & 31 >= Tag::Lit as u64 {
            self.payload()
        } else {
            0
        }
    }

    /// Its like at another offset.
    #[inline(always)]
    pub(crate) const fn moved_to(self, at: usize) -> Val {
        Val((at as u64) << SHIFT | self.0 & ((1 << SHIFT) - 1))
    }

    #[inline(always)]
    pub fn tag(self) -> Tag {
        match self.0 & 31 {
            0 => Tag::Imm,
            2 => Tag::Dim,
            4 => Tag::Con0,
            6 => Tag::Lit,
            8 => Tag::Con,
            10 => Tag::Lam,
            12 => Tag::Rec,
            14 => Tag::Data,
            16 => Tag::Obj,
            18 => Tag::Pi,
            20 => Tag::Var,
            22 => Tag::Ne,
            24 => Tag::Call,
            26 => Tag::Cell,
            28 | 30 => Tag::Flex,
            _ => Tag::Nat,
        }
    }

    /// `OPEN`, `SYM`, `META` and the bits of `ATOMS` that may occur.
    #[inline(always)]
    pub fn flags(self) -> u64 {
        self.0 & FLAGS & (self.0 & 1).wrapping_sub(1)
    }

    /// Forcing may change it.
    #[inline(always)]
    pub fn waits(self) -> bool {
        self.0 & 25 == 24
    }

    /// A variable or another stuck value.
    #[inline(always)]
    pub fn stuck(self) -> bool {
        self.0 & 29 == 20
    }

    /// Stuck, with a blank in it, so that it may have come to something since.
    #[inline(always)]
    pub fn stale(self) -> bool {
        self.0 & (31 | META) == Tag::Ne as u64 | META
    }

    /// A blank occurs, or did.
    #[inline(always)]
    pub fn meta(self) -> bool {
        self.0 & (1 | META) == META
    }

    #[inline(always)]
    pub fn some(self) -> Option<Val> {
        (self != Val::NONE).then_some(self)
    }

    pub const fn cof_var(x: Atom) -> Val {
        Val::imm(Imm::CofVar, x)
    }

    pub fn neutral(self) -> bool {
        self.tag() >= Tag::Var
    }

    #[inline(always)]
    pub fn as_nat(self) -> Option<u64> {
        (self.0 & 1 == 1).then_some(self.0 >> 1)
    }

    /// The offset of an object, or the constructor of a `Con0`.
    #[inline(always)]
    pub fn payload(self) -> usize {
        (self.0 >> SHIFT) as usize
    }

    /// The number that `imm` put beside the kind.
    #[inline(always)]
    pub(crate) fn number(self) -> u32 {
        (self.0 >> (SHIFT + 4)) as u32
    }

    pub fn as_imm(self) -> Option<(Imm, u32)> {
        use Imm::*;
        const ALL: [Imm; 10] = [
            None, Star, Interval, CofSort, Top, Bot, Type, CofVar, Symbol, Char,
        ];
        (self.tag() == Tag::Imm).then(|| (ALL[self.payload() & 15], self.number()))
    }

    /// What stands in a frame, just after a recursive field, for the hypothesis that has not been made.
    pub(crate) fn unmade(cases: Val, sort: u32) -> Val {
        Val(u64::from(sort) << 54 | cases.0 | 30)
    }

    /// The same for `CASES` or an `ARGUMENT`.
    pub(crate) fn unmade_text(kind: u32, payload: usize) -> Val {
        Val::unmade(Val::object(payload, Tag::Lam, 0), kind)
    }

    /// Its cases and sort.
    #[inline(always)]
    pub(crate) fn as_unmade(self) -> Option<(Val, u32)> {
        let cases = Val(self.0 & ((1 << 54) - 32) | Tag::Lam as u64);
        (self.0 & 31 == 30).then_some((cases, (self.0 >> 54) as u32))
    }

    /// The variable that a dimension is, if it is no endpoint.
    pub fn atom(self) -> Option<Atom> {
        assert!(self.tag() == Tag::Dim);
        self.payload().checked_sub(2).map(|x| x as Atom)
    }
}

/// What a closed text is evaluated under: level arguments, and the symbols that hold.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct Lenv(u64);

impl Lenv {
    pub const NONE: Lenv = Lenv::new(Levels::NONE, Held::NONE);

    #[inline(always)]
    pub const fn new(levels: Levels, held: Held) -> Lenv {
        assert!(held.0 >> 31 == 0);
        Lenv((held.0 as u64) << 33 | (levels.0 as u64) << 1 | 1)
    }

    #[inline(always)]
    pub fn levels(self) -> Levels {
        Levels((self.0 >> 1) as u32)
    }

    #[inline(always)]
    pub fn held(self) -> Held {
        Held((self.0 >> 33) as u32)
    }

    /// As a part of an object: a numeral.
    #[inline(always)]
    pub fn word(self) -> Val {
        Val(self.0)
    }

    #[inline(always)]
    pub fn of(word: Val) -> Lenv {
        Lenv(word.0)
    }
}

/// The values of the variables in scope: index i lies at `top - 1 - i` of the machine's stack.
#[derive(Clone, Copy, Debug)]
pub struct Env {
    pub top: usize,
    pub lv: Lenv,
}

/// Values that lie side by side in the heap or on the stack.
#[derive(Clone, Copy)]
pub struct Run<'h>(pub(crate) &'h [Cell<u64>]);

impl std::fmt::Debug for Run<'_> {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        f.debug_list().entries(self.iter()).finish()
    }
}

impl<'h> Run<'h> {
    pub const EMPTY: Run<'static> = Run(&[]);

    #[inline(always)]
    pub fn get(self, k: usize) -> Val {
        Val(self.0[k].get())
    }

    pub fn len(self) -> usize {
        self.0.len()
    }

    pub fn is_empty(self) -> bool {
        self.0.is_empty()
    }

    pub fn from(self, k: usize) -> Run<'h> {
        Run(&self.0[k..])
    }

    pub fn to(self, k: usize) -> Run<'h> {
        Run(&self.0[..k])
    }

    pub fn iter(self) -> impl DoubleEndedIterator<Item = Val> + ExactSizeIterator + Clone + 'h {
        self.0.iter().map(|w| Val(w.get()))
    }

    pub fn to_vec(self) -> Vec<Val> {
        self.iter().collect()
    }

    pub fn same(self, other: Run) -> bool {
        self.len() == other.len() && self.iter().eq(other.iter())
    }
}

/// An object's first word: kind, number of parts, and one more number.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Header(pub(crate) u64);

impl Header {
    pub const MAX_PARTS: usize = 1 << 24;

    #[inline(always)]
    pub(crate) fn new(kind: Kind, parts: usize, aux: u32) -> Header {
        Header(u64::from(aux) << 32 | (parts as u64) << 8 | kind as u64)
    }

    #[inline(always)]
    pub fn kind(self) -> Kind {
        Kind::ALL[(self.0 & 255) as usize]
    }

    #[inline(always)]
    pub fn len(self) -> usize {
        (self.0 >> 8 & 0xff_ffff) as usize
    }

    #[inline(always)]
    pub fn aux(self) -> u32 {
        (self.0 >> 32) as u32
    }
}
