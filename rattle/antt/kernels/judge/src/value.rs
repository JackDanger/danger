// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value is one word: a small numeral, another immediate, or an offset into the thread's heap.
//!
//! Bit 0 set: a numeral below 2⁶³ in the other bits. Else bits 1 to 4 are the tag, bit 5 says that a
//! term variable may occur, bits 6 to 21 are the mask that substitution reads, the next 36 are the
//! payload, and four from bit 58 on tell the levels of those variables apart. An object lies in the heap as [cells] row header parts… (machine.rs says what the row is for), and the offset is that of its first
//! part. Every part is a value, but for the bytes of a literal.

use crate::held::Held;
use crate::term::Levels;
use std::cell::Cell;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default)]
pub struct Val(pub(crate) u64);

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
        matches!(self, Clo | Line | Cases | RecTy | Ext | Pi | Thunk)
    }
}

kinds! {
    /// little-endian limbs of a numeral from 2⁶³ up, the last not zero
    Big => Lit,
    /// aux: length in bytes; parts: the bytes
    Str => Lit,
    /// aux: the same; [a `Str`, the place in it of the first byte, as a plain number]
    Slice => Lit,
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
    /// [function of the dimension]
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
    /// [i, u, v]
    VIn => Obj,
    /// [r, s, cap, (φ, side)…]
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
    /// aux: de Bruijn level; [type]
    Var => Var,
    /// aux: definition; [lenv, arguments…]: an axiom, or a sealed constant outside its face
    Rigid => Ne,
    /// as `FCoe` and `FHCom`; [r, s, line, argument, indices…]
    StuckCoe => Ne,
    StuckHCom => Ne,
    StuckTCoe => Ne,
    /// aux: definition; [lenv, arguments…]
    Call => Call,
    /// the same of a sealed native operation at all its arguments
    Op => Call,
    /// closure of any term; the cell keeps its value, which may be folded
    Thunk => Cell,
    /// [value, substitution]
    Moved => Cell,
    /// [a cell that stands for its value, or a closure; arguments…], or with aux, one more than a label, its field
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
/// The bits of an offset.
pub const PLACE: u32 = 36;
pub const OPEN: u64 = 1 << 5;
/// The value may change when more symbols hold.
pub const SYM: u64 = 1 << 21;
pub const ATOMS: u64 = 0x7fff << 6;
/// Bit k: a term variable whose level is k more than a multiple of four.
const LEVELS: u64 = 0xf << 58;
const FLAGS: u64 = OPEN | SYM | ATOMS | LEVELS;

pub const fn level_bit(level: usize) -> u64 {
    OPEN | 1 << (58 + level % 4)
}

/// A dimension or cofibration variable.
pub type Atom = u32;

/// The atoms below this have a bit of their own, and the others share one.
pub const EXACT: Atom = 14;
const _: () = assert!(EXACT.is_multiple_of(2));

/// A variable for the binder at this level of a context whose values have these flags. From `EXACT` on those of 𝔽 are odd
/// and those of 𝕀 even; it is fresh because each free one was bound at a lower level, and conversion begins at the
/// context's length.
pub fn fresh(flags: u64, level: usize, sort: Val) -> Atom {
    match (flags >> 6).trailing_ones() {
        free @ ..EXACT => free,
        _ => EXACT + 2 * level as Atom + Atom::from(sort == Val::COF_SORT),
    }
}

pub const fn atom_bit(x: Atom) -> u64 {
    1 << (6 + if x < EXACT { x } else { EXACT })
}

/// What is kept under a value or a key names no variable, atom or symbol that these do not, as far as flags tell.
#[inline(always)]
pub fn kept(owner: u64, it: Val) {
    // (the bit that many atoms share may outlast them)
    let more = it.flags() & !(owner | atom_bit(EXACT));
    assert!(more == 0, "it names what its owner does not");
}

impl Val {
    pub const NONE: Val = Val::imm(Imm::None, 0);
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
        Val(((x + 2) as u64) << SHIFT | atom_bit(x) | Tag::Dim as u64)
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
        Val((at as u64) << SHIFT | self.0 & (LEVELS | ((1 << SHIFT) - 1)))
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

    /// `OPEN`, `SYM` and the bits of `ATOMS` and `LEVELS` that may occur.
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
        (self.0 >> SHIFT & ((1 << PLACE) - 1)) as usize
    }

    pub fn as_imm(self) -> Option<(Imm, u32)> {
        use Imm::*;
        const ALL: [Imm; 10] = [
            None, Star, Interval, CofSort, Top, Bot, Type, CofVar, Symbol, Char,
        ];
        let it = self.0 >> SHIFT;
        (self.tag() == Tag::Imm).then(|| (ALL[it as usize & 15], (it >> 4) as u32))
    }

    /// What stands in a frame, just after a recursive field, for the hypothesis that has not been made.
    pub(crate) fn unmade(cases: Val, sort: u32) -> Val {
        assert!(sort < 4);
        Val(u64::from(sort) << 62 | cases.0 | 30)
    }

    /// Its cases and sort.
    #[inline(always)]
    pub(crate) fn as_unmade(self) -> Option<(Val, u32)> {
        let cases = Val(self.0 & ((1 << 62) - 32) | Tag::Lam as u64);
        (self.0 & 31 == 30).then_some((cases, (self.0 >> 62) as u32))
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
