// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The extensions `nat`, `char` and `string`: literals, and the operations that answer at literals.

use crate::eval::{Args, Mode, Next, done};
use crate::globals::{ConId, DefId, Extension};
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::shape::DefRow;
use crate::term::{Labels, Node, Tm};
use crate::value::*;
use num_bigint::BigUint;
use std::cell::Cell;
use std::cmp::Ordering;

macro_rules! ops { ($($name:ident = $text:literal),*) => {
    #[allow(clippy::upper_case_acronyms, non_camel_case_types)]
    enum Op { $($name),* }
    $(const $name: u8 = Op::$name as u8 + 1;)*
} }
ops!(
    ADD = "Nat.◌+◌",
    MUL = "Nat.◌*◌",
    SUB = "Nat.◌-◌",
    DIV = "Nat.◌/◌",
    MOD = "Nat.◌%◌",
    COMPARE = "Nat.compare",
    POW = "Nat.◌^◌",
    MIN = "Nat.min",
    MAX = "Nat.max",
    AND = "Nat.bit_and",
    OR = "Nat.bit_or",
    XOR = "Nat.bit_xor",
    SHL = "Nat.shift_left",
    SHR = "Nat.shift_right",
    LOG2 = "Nat.log2",
    LEN_UTF8 = "Char.len_utf8",
    APPEND = "String.◌++◌",
    LEN = "String.len",
    COUNT = "String.count",
    STR_COMPARE = "String.compare",
    CHAR_AT = "String.char_at",
    SLICE = "String.slice",
    FIND = "String.find"
);

/// The most bits that a power or a shift may give.
const MAX_BITS: u64 = 1 << 30;

/// `n`, or `usize::MAX` if it does not fit.
fn at_most(n: u64) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

/// Up to so many bits the factors of two are charged as a shift.
const SHIFTED: u64 = 1 << 23;
/// Up to so many limbs an operation is done again rather than remembered, and a product is made limb by limb.
const SHORT: usize = 16;

/// The extensions of an operation's arguments.
pub fn takes(op: u8) -> &'static [Extension] {
    use Extension::*;
    match op {
        LOG2 => &[Nat],
        LEN_UTF8 => &[Char],
        LEN | COUNT => &[String],
        APPEND | STR_COMPARE | FIND => &[String, String],
        CHAR_AT => &[String, Nat],
        SLICE => &[String, Nat, Nat],
        _ => &[Nat, Nat],
    }
}

/// The fields of a constructor that make its literal: a character's proof is not read.
pub fn made_of(x: Extension) -> &'static [Extension] {
    use Extension::*;
    match x {
        Nat | Char => &[Nat],
        String => &[Char, String],
    }
}

#[inline(always)]
pub fn arity(op: u8) -> usize {
    takes(op).len()
}

/// The extension's operation number k.
pub fn operation(x: Extension, k: u64) -> Option<u8> {
    let mut ops = match x {
        Extension::Nat => ADD..=LOG2,
        Extension::Char => LEN_UTF8..=LEN_UTF8,
        Extension::String => APPEND..=FIND,
    };
    ops.nth(usize::try_from(k).ok()?)
}

/// An operation on numerals below 2¹²⁸, if the answer is one too.
#[inline(always)]
fn narrow(op: u8, x: u128, y: u128) -> Option<u128> {
    Some(match op {
        ADD => x.checked_add(y)?,
        MUL => x.checked_mul(y)?,
        SUB => x.saturating_sub(y),
        DIV => x.checked_div(y).unwrap_or(0),
        MOD => x.checked_rem(y).unwrap_or(x),
        POW => x.checked_pow(u32::try_from(y).ok()?)?,
        MIN => x.min(y),
        MAX => x.max(y),
        AND => x & y,
        OR => x | y,
        XOR => x ^ y,
        SHL if y <= x.leading_zeros().min(127).into() => x << y,
        SHR if y < 128 => x >> y,
        SHR => 0,
        LOG2 => x.checked_ilog2().unwrap_or(0).into(),
        _ => return None,
    })
}

fn limb(r: Run, k: usize) -> u64 {
    r.0.get(k).map_or(0, Cell::get)
}

/// k, if the limbs are those of 2ᵏ.
fn log(r: Run) -> Option<u64> {
    let (top, below) = r.0.split_last().filter(|it| it.0.get().is_power_of_two())?;
    let zero = below.iter().fold(0, |all, w| all | w.get()) == 0;
    zero.then(|| 64 * below.len() as u64 + u64::from(top.get().ilog2()))
}

impl<'h> Machine<'h> {
    #[inline(always)]
    fn of_narrow(&mut self, n: u128) -> Val {
        match u64::try_from(n) {
            Ok(n) if n <= Val::MAX_NAT => Val::nat(n),
            _ => self.wide(2, |k| (n >> (64 * k)) as u64),
        }
    }

    #[inline(always)]
    fn as_narrow(&self, v: Val) -> Option<u128> {
        if let Some(n) = v.as_nat() {
            return Some(n.into());
        }
        let limbs = self.words_of(v);
        let high = if limbs.len() == 2 { limbs.get(1).0 } else { 0 };
        (limbs.len() <= 2).then(|| u128::from(high) << 64 | u128::from(limbs.get(0).0))
    }

    pub fn as_wide(&mut self, v: Val) -> BigUint {
        if let Some(n) = v.as_nat() {
            return n.into();
        }
        let limbs = self.words_of(v);
        self.meter.tick(limbs.len() as u64);
        BigUint::new(
            limbs
                .iter()
                .flat_map(|w| [w.0 as u32, (w.0 >> 32) as u32])
                .collect(),
        )
    }

    pub fn of_wide(&mut self, n: &BigUint) -> Val {
        let limbs = n.to_u64_digits();
        self.wide(limbs.len(), |k| limbs[k])
    }

    pub fn text(&mut self, bytes: &[u8]) -> Val {
        self.meter.tick(bytes.len() as u64 / 8);
        let word = |c: &[u8]| Val(c.iter().rev().fold(0, |w, &b| w << 8 | u64::from(b)));
        let len = u32::try_from(bytes.len()).unwrap_or_else(|_| self.meter.too_wide());
        self.mk(Kind::Str, len, bytes.chunks(8).map(word))
    }

    pub fn as_text(&mut self, v: Val) -> String {
        let len = self.aux(v) as usize;
        self.meter.tick(len as u64 / 8);
        let bytes = self.words_of(v).iter().flat_map(|w| w.0.to_le_bytes());
        String::from_utf8(bytes.take(len).collect()).expect("a text")
    }

    /// A wide numeral or a text that is written: made once.
    pub fn literal_text(&mut self, t: Tm) -> Val {
        let thunk = self.mk(Kind::Thunk, t.0, [Lenv::NONE.word()]);
        if self.cell(thunk) == Val::NONE {
            let v = match self.terms.node(t) {
                Node::Big(digits) => self.of_wide(&BigUint::from_slice(digits)),
                Node::Str(s) => self.text(&self.terms.bytes(s)),
                _ => unreachable!(),
            };
            self.set_cell(thunk, v);
        }
        self.cell(thunk)
    }

    /// Of two numerals from 2 up: the lesser, and each less that.
    pub fn shared_layers(&mut self, a: Val, b: Val) -> Option<(Val, Val, Val)> {
        let numeral = |v: Val| {
            v.as_nat()
                .map_or(self.kind_of(v) == Some(Kind::Big), |n| n > 1)
        };
        (numeral(a) && numeral(b)).then_some(())?;
        let (x, y) = (self.as_wide(a), self.as_wide(b));
        Some(match x <= y {
            true => (a, Val::nat(0), self.of_wide(&(y - x))),
            false => (b, self.of_wide(&(x - y)), Val::nat(0)),
        })
    }

    /// Whether two literals of one sort are equal.
    pub fn same_literal(&self, a: Val, b: Val) -> bool {
        let wide = a.tag() == Tag::Lit && b.tag() == Tag::Lit;
        a == b
            || wide && self.header(a) == self.header(b) && self.words_of(a).same(self.words_of(b))
    }

    /// Whether a wide numeral is one more than a value as it stands. No numeral is made.
    pub fn is_one_more(&self, wide: Val, than: Val) -> bool {
        let (limbs, mut carry) = (self.words_of(wide), true);
        let less = match than.as_nat() {
            Some(n) => return limbs.len() == 1 && limb(limbs, 0) == n + 1,
            None if self.kind_of(than) == Some(Kind::Big) => self.words_of(than),
            None => return false,
        };
        limbs.len().wrapping_sub(less.len()) <= 1
            && (0..limbs.len()).all(|k| {
                let sum;
                (sum, carry) = limb(less, k).overflowing_add(carry.into());
                sum == limb(limbs, k)
            })
    }

    pub fn is_literal(v: Val) -> bool {
        matches!(v.tag(), Tag::Nat | Tag::Lit) || matches!(v.as_imm(), Some((Imm::Char, _)))
    }

    /// The same, or the empty text as its constructor.
    pub fn is_native(&self, v: Val) -> bool {
        let nil = self.first_con(Extension::String);
        Self::is_literal(v) || nil.is_some_and(|c| v == Val::con0(c.0))
    }

    /// A literal with its outermost constructor written out.
    #[inline(always)]
    pub fn peel(&mut self, v: Val) -> (ConId, Run<'h>) {
        match v.as_nat() {
            Some(0) => (self.zero, Run::EMPTY),
            Some(n) => (ConId(self.zero.0 + 1), self.raw([Val::nat(n - 1)])),
            None => self.peel_slow(v),
        }
    }

    fn peel_slow(&mut self, v: Val) -> (ConId, Run<'h>) {
        if let Some((Imm::Char, c)) = v.as_imm() {
            let none = Labels(self.terms.build(&mut self.pen).list(&[]).0);
            let proof = self.mk(Kind::Rec, none.0, []);
            let con = self
                .first_con(Extension::Char)
                .expect("no data type is bound to these literals");
            return (con, self.raw([Val::nat(c.into()), proof]));
        }
        if self.kind(v) == Kind::Big {
            let less = self.as_wide(v) - 1u32;
            let less = self.of_wide(&less);
            return (ConId(self.zero.0 + 1), self.raw([less]));
        }
        let nil =
            (self.first_con(Extension::String)).expect("no data type is bound to these literals");
        let (words, len) = (self.words_of(v), self.aux(v));
        let word = |k: usize| words.0.get(k).map_or(0, |it| it.get());
        let first = word(0).to_le_bytes();
        let first = first[..len.min(4) as usize].utf8_chunks().next();
        let Some(c) = first.and_then(|it| it.valid().chars().next()) else {
            return (nil, Run::EMPTY);
        };
        if self.literals.get([v.0]) == 0 {
            // (priced as `wide` prices the limbs that it writes)
            let (by, len) = (8 * c.len_utf8() as u32, len - c.len_utf8() as u32);
            self.meter.tick(u64::from(len) / 32);
            let moved = |k| Val(word(k) >> by | word(k + 1) << (64 - by));
            let rest = self.mk(Kind::Str, len, (0..len.div_ceil(8) as usize).map(moved));
            self.literals.put([v.0], rest.0);
        }
        let rest = Val(self.literals.get([v.0]));
        (
            ConId(nil.0 + 1),
            self.raw([Val::imm(Imm::Char, c.into()), rest]),
        )
    }

    /// The numeral that `zero`, or `suc` of a small numeral, is.
    #[inline(always)]
    pub(crate) fn fold(&self, c: ConId, fields: Run) -> Option<Val> {
        match c.0.wrapping_sub(self.zero.0) {
            0 => Some(Val::nat(0)),
            1 => fields
                .get(0)
                .as_nat()
                .filter(|&n| n < Val::MAX_NAT)
                .map(|n| Val::nat(n + 1)),
            _ => None,
        }
    }

    /// For tactics: a constructor of a bound sort over what computes to literals is a literal.
    pub(crate) fn fold_computed(&mut self, c: ConId, fields: Run) -> Option<Val> {
        let is = |m: &Self, x, k| m.first_con(x).is_some_and(|first| c.0 == first.0 + k);
        let field =
            |m: &mut Self, k| Some(m.force(fields.get(k))).filter(|&it| Self::is_literal(it));
        if c.0 == self.zero.0 + 1 {
            let n = field(self, 0)?;
            return Some(self.arithmetic(ADD, n, Val::nat(1)));
        }
        if is(self, Extension::Char, 0) {
            let n = u32::try_from(field(self, 0)?.as_nat()?).ok()?;
            return Some(Val::imm(Imm::Char, char::from_u32(n)?.into()));
        }
        if is(self, Extension::String, 0) {
            return Some(self.text(&[]));
        }
        // (each link would copy the text)
        (is(self, Extension::String, 1) && !self.computes_at_length).then_some(())?;
        let (first, rest) = (
            char::from_u32(field(self, 0)?.as_imm()?.1)?,
            field(self, 1)?,
        );
        let text = format!("{first}{}", self.as_text(rest));
        Some(self.text(text.as_bytes()))
    }

    pub(crate) fn bound_zero(&self) -> ConId {
        self.first_con(Extension::Nat)
            .unwrap_or(ConId(u32::MAX - 1))
    }

    /// The literal that a value of a bound sort equals, if any.
    pub fn literal(&mut self, x: Extension, v: Val) -> Option<Val> {
        self.meter.probe();
        let (mut v, mut sucs, mut text) = (self.force(v), 0u64, String::new());
        let (mut marks, mut rests, mut links) = (Vec::new(), Vec::new(), 0u64);
        while !Self::is_literal(v) {
            self.tick();
            if let known @ 1.. = self.literals.get([v.0]) {
                v = Val(known);
                break;
            }
            if sucs % 16 == 8 {
                marks.push((v, sucs));
            }
            let (_, fields) = self.as_con(v)?;
            v = match (x, fields.len()) {
                (Extension::Nat, 0) => Val::nat(0),
                (Extension::Nat, _) => {
                    sucs += 1;
                    self.force(fields.get(0))
                }
                (Extension::Char, _) => {
                    let n = self.literal(Extension::Nat, fields.get(0))?.as_nat()?;
                    Val::imm(Imm::Char, char::from_u32(u32::try_from(n).ok()?)?.into())
                }
                (Extension::String, 0) => self.text(&[]),
                (Extension::String, _) => {
                    if links == 0 || links >= 16 && links.is_power_of_two() {
                        rests.push((v, text.len()));
                    }
                    links += 1;
                    let (_, c) = self.literal(Extension::Char, fields.get(0))?.as_imm()?;
                    text.push(char::from_u32(c)?);
                    self.force(fields.get(1))
                }
            };
        }
        // (a long run of constructors is not gone through again)
        for (link, above) in marks {
            let n = self.arithmetic(ADD, v, Val::nat(sucs - above));
            self.literals.put([link.0], n.0);
        }
        if sucs > 0 {
            v = self.arithmetic(ADD, v, Val::nat(sucs));
        }
        if !text.is_empty() {
            text += &self.as_text(v);
            for (link, from) in rests.into_iter().rev() {
                v = self.text(&text.as_bytes()[from..]);
                self.literals.put([link.0], v.0);
            }
        }
        Some(v)
    }

    fn ordering(&mut self, d: DefId, o: Ordering) -> Val {
        self.def_row(d).answer(o)
    }

    /// The first constructor of the type in which the operation `d` answers.
    pub(crate) fn first_answer(&mut self, d: DefId) -> ConId {
        let mut ty = self.type_text(d);
        loop {
            ty = match self.terms.node(ty) {
                Node::Sub(a, ..) | Node::Pi(_, a) => a,
                Node::Data(e, ..) => return self.data(e).first_con,
                _ => unreachable!("a data type"),
            }
        }
    }

    fn limbs(&mut self, v: Val) -> Run<'h> {
        match v.as_nat() {
            Some(0) => Run::EMPTY,
            Some(n) => self.raw([Val(n)]),
            None => {
                self.meter.tick(self.header(v).len() as u64 / 8);
                self.words_of(v)
            }
        }
    }

    fn order(&mut self, x: Val, y: Val) -> Ordering {
        let (a, b) = (self.limbs(x), self.limbs(y));
        let high_first = |r: Run<'h>| r.iter().rev().map(|w| w.0);
        a.len()
            .cmp(&b.len())
            .then_with(|| high_first(a).cmp(high_first(b)))
    }

    /// The answers that take one pass over the limbs.
    fn in_one_pass(&mut self, op: u8, x: Val, y: Val) -> Option<Val> {
        let (a, b) = (self.limbs(x), self.limbs(y));
        let left = |m: &mut Self, r: Run, by: u64| {
            if by + 64 * r.len() as u64 > MAX_BITS + 64 {
                limit(Limit::Steps)
            }
            let (words, bits, mut low) = (at_most(by / 64), by % 64, 0);
            m.wide(words + r.len() + 1, |k| {
                let high = limb(r, k.wrapping_sub(words));
                high << bits | std::mem::replace(&mut low, high) >> 1 >> (63 - bits)
            })
        };
        let right = |m: &mut Self, by: u64| {
            let (rest, bits) = (a.from(a.len().min(at_most(by / 64))), by % 64);
            m.wide(rest.len(), |k| {
                limb(rest, k) >> bits | limb(rest, k + 1) << 1 << (63 - bits)
            })
        };
        let (long, mut carry) = (a.len().max(b.len()), false);
        let mut step = |f: fn(u64, u64, bool) -> (u64, bool), k| {
            let word;
            (word, carry) = f(limb(a, k), limb(b, k), carry);
            word
        };
        Some(match op {
            ADD => self.wide(long + 1, |k| step(u64::carrying_add, k)),
            SUB if self.order(x, y).is_le() => Val::nat(0),
            SUB => self.wide(long, |k| step(u64::borrowing_sub, k)),
            MUL if let Some(k) = log(b) => left(self, a, k),
            MUL if let Some(k) = log(a) => left(self, b, k),
            MUL if a.len().min(b.len()) <= SHORT => {
                let mut carry = 0u128;
                self.meter.tick((a.len() * b.len()) as u64 / 4);
                self.wide(a.len() + b.len(), |k| {
                    let (mut sum, mut over) = (carry, 0u128);
                    for i in (k + 1).saturating_sub(b.len())..a.len().min(k + 1) {
                        let (more, past) = sum
                            .overflowing_add(u128::from(limb(a, i)) * u128::from(limb(b, k - i)));
                        (sum, over) = (more, over + u128::from(past));
                    }
                    carry = sum >> 64 | over << 64;
                    sum as u64
                })
            }
            DIV => right(self, log(b)?),
            MOD => {
                let (last, mask) = (b.len().checked_sub(1)?, (1 << (log(b)? % 64)) - 1);
                self.wide(b.len().min(a.len()), |k| {
                    limb(a, k) & if k == last { mask } else { !0 }
                })
            }
            POW if let Some(k) = log(a) => {
                let one = self.raw([Val(1)]);
                left(self, one, k.checked_mul(y.as_nat()?)?.min(2 * MAX_BITS))
            }
            MIN => {
                if self.order(x, y).is_le() {
                    x
                } else {
                    y
                }
            }
            MAX => {
                if self.order(x, y).is_ge() {
                    x
                } else {
                    y
                }
            }
            AND => self.wide(a.len().min(b.len()), |k| limb(a, k) & limb(b, k)),
            OR => self.wide(long, |k| limb(a, k) | limb(b, k)),
            XOR => self.wide(long, |k| limb(a, k) ^ limb(b, k)),
            SHL if a.is_empty() => x,
            SHL => left(self, a, y.as_nat().unwrap_or(u64::MAX).min(2 * MAX_BITS)),
            SHR => right(self, y.as_nat().unwrap_or(u64::MAX)),
            _ => return None,
        })
    }

    /// The steps that the extension charges for the operation (docs/native-extensions.md).
    fn cost_of(&mut self, op: u8, x: Val, y: Val) -> u64 {
        let (a, b) = (self.limbs(x), self.limbs(y));
        let bits = |r: Run| {
            64 * r.len() as u64 - u64::from(limb(r, r.len().wrapping_sub(1)).leading_zeros() % 64)
        };
        let [m, n] = [a, b].map(|r| bits(r).div_ceil(8) / 8 + 1);
        let square = |bits: u64| (bits / 64 + 1) * (bits / 64 + 1) / 3;
        let within = |bits: Option<u64>| bits.filter(|&all| all <= MAX_BITS);
        match op {
            LOG2 => 1,
            DIV | MOD if log(b).is_some() => (m * n).min(m + n),
            MUL if 64 * (m + n) <= SHIFTED && log(a).or(log(b)).is_some() => (m * n).min(m + n),
            MUL | DIV | MOD => m * n,
            POW if bits(a) > 1 => {
                let zeros = a.iter().take_while(|w| w.0 == 0).count();
                let twos = 64 * zeros as u64 + u64::from(limb(a, zeros).trailing_zeros());
                let times = |bits: u64| within(bits.checked_mul(y.as_nat()?));
                let odd = times(Some(bits(a) - twos).filter(|&odd| odd > 1).unwrap_or(0));
                match odd.zip(times(twos)) {
                    Some((odd, moved)) if odd + moved <= SHIFTED => {
                        m + n + square(odd) + moved / 64
                    }
                    Some((odd, moved)) if odd + moved + u64::from(odd == 0) <= MAX_BITS => {
                        m + n + square(odd + moved)
                    }
                    _ => u64::MAX,
                }
            }
            SHL if !a.is_empty() => match within(y.as_nat().map(|by| by + bits(a))) {
                Some(all) if all <= SHIFTED => n + all / 64,
                all => all.map_or(u64::MAX, square),
            },
            _ => m + n,
        }
    }

    fn arithmetic(&mut self, op: u8, x: Val, y: Val) -> Val {
        if let (Some(a), Some(b)) = (self.as_narrow(x), self.as_narrow(y))
            && let Some(n) = narrow(op, a, b)
        {
            return self.of_narrow(n);
        }
        let cost = self.cost_of(op, x, y);
        // (the limbs that are read and written make up the rest)
        self.meter.tick_steps(cost - cost / 8);
        if let Some(n) = self.in_one_pass(op, x, y) {
            return n;
        }
        let (a, b) = (self.as_wide(x), self.as_wide(y));
        let (small, zero) = (y.as_nat(), BigUint::ZERO);
        let within = |bits: Option<u64>| {
            bits.filter(|&n| n <= MAX_BITS)
                .unwrap_or_else(|| limit(Limit::Steps))
        };
        let n = match op {
            MUL => a * b,
            DIV if b == zero => zero,
            MOD if b == zero => a,
            DIV => a / b,
            MOD => a % b,
            POW if a.bits() <= 1 => a,
            POW => {
                let twos = a.trailing_zeros().expect("not zero");
                let (odd, e) = (a >> twos, within(small));
                within((odd.bits() + twos).checked_mul(e));
                odd.pow(e as u32) << (twos * e)
            }
            LOG2 => (a.bits() - 1).into(),
            _ => unreachable!(),
        };
        self.of_wide(&n)
    }

    /// The operation's answer at literals.
    #[inline(never)]
    fn answer(&mut self, op: u8, d: DefId, args: &[Val]) -> Val {
        self.answered(d);
        let count = |n: usize| Val::nat(n as u64);
        match op {
            COMPARE => {
                let o = self.order(args[0], args[1]);
                return self.ordering(d, o);
            }
            LOG2 => return self.arithmetic(op, args[0], Val::nat(0)),
            ..LOG2 => return self.arithmetic(op, args[0], args[1]),
            LEN_UTF8 => {
                let c = args[0].as_imm().and_then(|c| char::from_u32(c.1));
                return count(c.expect("a character").len_utf8());
            }
            LEN => return count(self.aux(args[0]) as usize),
            _ => {}
        }
        let (words, len) = (self.words_of(args[0]), self.aux(args[0]) as usize);
        let byte = |words: Run, at: usize| (limb(words, at / 8) >> (at % 8 * 8)) as u8;
        let boundary = |at: usize| at == len || byte(words, at) & 0xC0 != 0x80;
        let place = |k: usize| args[k].as_nat().map_or(len, |i| len.min(at_most(i)));
        let between = |from: usize, to: usize| Vec::from_iter((from..to).map(|at| byte(words, at)));
        match op {
            COUNT => count(self.as_text(args[0]).chars().count()),
            CHAR_AT => {
                let from = Some(place(1)).filter(|&at| at < len && boundary(at));
                let one = from
                    .map(|at| between(at, (at + 1..=len).find(|&at| boundary(at)).unwrap_or(len)));
                let c = one.and_then(|one| str::from_utf8(&one).ok()?.chars().next());
                Val::imm(Imm::Char, c.unwrap_or('\0').into())
            }
            SLICE => {
                let from = (place(1)..=len).find(|&at| boundary(at)).unwrap_or(len);
                let to = (0..=place(2)).rfind(|&at| boundary(at)).unwrap_or(0);
                self.text(&between(from, to))
            }
            STR_COMPARE => {
                let (others, other) = (self.words_of(args[1]), self.aux(args[1]) as usize);
                let same = words
                    .iter()
                    .zip(others.iter())
                    .take_while(|(a, b)| a == b)
                    .count();
                self.meter.tick(same as u64);
                let rest = |words, len: usize| {
                    (len.min(8 * same)..len.min(8 * same + 8)).map(move |at| byte(words, at))
                };
                let order = rest(words, len)
                    .cmp(rest(others, other))
                    .then(len.cmp(&other));
                self.ordering(d, order)
            }
            _ => {
                let (s, t) = (self.as_text(args[0]), self.as_text(args[1]));
                match op {
                    APPEND => self.text((s + &t).as_bytes()),
                    _ => count(s.find(&t).unwrap_or(s.len() + 1)),
                }
            }
        }
    }

    fn short(&self, v: Val) -> bool {
        v.tag() == Tag::Nat || v.tag() == Tag::Lit && self.header(v).len() <= SHORT
    }

    /// A whole call in a direct run: the arguments are forced from the left as long as they are numerals.
    #[inline(never)]
    pub(crate) fn direct_op(
        &mut self,
        d: DefId,
        row: &DefRow,
        lv: Lenv,
        before: Run<'h>,
        &args: &Args<'h>,
    ) -> Val {
        let head = |m: &mut Self, v| Some(m.force(v)).filter(|it| !it.stuck()).unwrap_or(v);
        let forced = |m: &mut Self, k: usize| {
            let third = i32::from(m.meter.mark().1 > 0);
            m.meter.thirds(third);
            let it = match (k.checked_sub(before.len()), args) {
                (None, _) => head(m, before.get(k)),
                (Some(k), Args::Values(vs)) => head(m, vs.get(k)),
                (Some(k), Args::Terms(env, ts)) => m.strictly(env, ts[k]),
            };
            m.meter.thirds(-third);
            it
        };
        if let Args::Terms(env, &[quotient, by]) = args
            && row.op == MOD
            && let Some(digits) = self.digits(env, (d, lv), quotient, by)
        {
            return digits;
        }
        let (x, from) = (forced(self, 0), self.sp);
        self.push(x);
        if row.op < LOG2 && matches!(x.tag(), Tag::Nat | Tag::Lit) {
            let y = forced(self, 1);
            if let (Some(a), Some(b)) = (x.as_nat(), y.as_nat()) {
                self.answered(d);
                let small = match row.op {
                    ADD => Some(a + b),
                    SUB => Some(a.saturating_sub(b)),
                    MUL => a.checked_mul(b),
                    DIV => Some(a.checked_div(b).unwrap_or(0)),
                    MOD => Some(a.checked_rem(b).unwrap_or(a)),
                    AND => Some(a & b),
                    COMPARE => return row.answer(a.cmp(&b)),
                    _ => None,
                };
                if let Some(n) = small.filter(|&n| n <= Val::MAX_NAT) {
                    return Val::nat(n);
                }
            }
            if self.short(x) && self.short(y) && !matches!(row.op, POW | SHL) {
                return self.answer(row.op, d, &[x, y]);
            }
            self.push(y);
        } else {
            self.push_args(Args::Values(before.from(before.len().min(1))));
            self.push_args(args.split(usize::from(before.is_empty())).1);
        }
        self.call(d, lv, self.pushed(from))
    }

    /// (x / y) % z of a long x; without the quotient, if y and z are powers of two.
    #[inline(never)]
    fn digits(&mut self, env: Env, (d, lv): (DefId, Lenv), quotient: Tm, by: Tm) -> Option<Val> {
        let (f, &[x, divisor]) = self.terms.app(quotient)? else {
            return None;
        };
        let (div, ls) = self
            .terms
            .def(f)
            .filter(|it| self.def_row(it.0).op == DIV)?;
        let x = self.fetch(env, self.terms.var(x)?);
        let x = Some(self.force(x)).filter(|&x| x.tag() == Tag::Lit && !self.short(x))?;
        let y = self.head(env, divisor, Mode::Direct);
        let z = match Self::is_literal(y) {
            true => self.head(env, by, Mode::Direct),
            false => self.later(env, by),
        };
        let [a, b] = [y, z].map(|v| Self::is_literal(v).then(|| log(self.limbs(v)))?);
        let (Some(a), Some(b)) = (a, b) else {
            let (under, args) = (self.lenv_of(env.lv, f, ls), self.raw([x, y]));
            let quotient = self.call(div, under, args);
            let args = self.raw([quotient, z]);
            return Some(self.call(d, lv, args));
        };
        self.answered(div);
        self.answered(d);
        Some(self.bits_from(self.words_of(x), a, b))
    }

    /// (x / 2ᵃ) % 2ᵇ of the numeral with these limbs.
    fn bits_from(&mut self, limbs: Run, a: u64, b: u64) -> Val {
        let (bits, last) = (a % 64, at_most(b / 64));
        let rest = limbs.from(limbs.len().min(at_most(a / 64)));
        self.wide(rest.len().min(last + 1), |k| {
            let mask = if k == last { (1 << (b % 64)) - 1 } else { !0 };
            (limb(rest, k) >> bits | limb(rest, k + 1) << 1 << (63 - bits)) & mask
        })
    }

    /// A call of an operation: its answer at literals, else its body where that is open, else stuck.
    pub(crate) fn operate(&mut self, call: Val, mode: Mode) -> Next {
        self.meter.probe();
        self.tick();
        let (d, parts) = (DefId(self.aux(call)), self.parts(call));
        let row = self.def_row(d);
        let op = row.op;
        let (mut literals, mut known) = ([Val::NONE; 3], 0);
        while known < arity(op)
            && let Some(it) = self.literal(takes(op)[known], parts.get(1 + known))
        {
            literals[known] = it;
            known += 1;
        }
        if known == arity(op) {
            return done(self.answer(op, d, &literals));
        }
        let lv = Lenv::of(parts.get(0));
        let Some(body) = self.enter_body(row, lv.held()) else {
            return done(self.make(
                Kind::Rigid,
                Tag::Ne,
                d.0,
                call.flags() & (SYM | META),
                parts.iter(),
            ));
        };
        self.beta(
            Env { top: self.sp, lv },
            body,
            Args::Values(parts.from(1)),
            mode,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::globals::Globals;
    use crate::machine::Memory;

    /// SplitMix64.
    fn next(seed: &mut u64) -> u64 {
        *seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (*seed ^ (*seed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// Of up to 40 limbs: noise, limbs of all ones or none, a power of two and its neighbors, a small number.
    fn number(seed: &mut u64) -> BigUint {
        let (shape, most) = (next(seed) % 6, [3, 18, 41][next(seed) as usize % 3]);
        let limbs = next(seed) % most;
        let mut of = |limb: &dyn Fn(u64) -> u64| {
            (0..limbs).fold(BigUint::ZERO, |n, _| (n << 64) + limb(next(seed)))
        };
        let n = match shape {
            0 | 1 => of(&|noise| noise),
            2 => of(&|noise| [0, u64::MAX, 1, 1 << 63][noise as usize % 4]),
            3 => return BigUint::from(next(seed) % 200),
            _ => (BigUint::from(1u8) << (next(seed) % (64 * limbs + 1))) + next(seed) % 3 - 1u8,
        };
        n >> (next(seed) % 2 * (next(seed) % 64))
    }

    #[test]
    fn the_limbs_agree_with_the_library() {
        let (g, memory) = (Globals::new(1 << 20), Memory::new(0).expect("room"));
        let (mut m, mut seed) = (Machine::new(&g, &memory), 1);
        for pair in 0..50_000 {
            if pair % 1000 == 0 {
                m.begin(u64::MAX, u64::MAX, 0);
            }
            let (a, b) = (number(&mut seed), number(&mut seed));
            let (x, y, zero) = (m.of_wide(&a), m.of_wide(&b), BigUint::ZERO);
            assert_eq!(m.order(x, y), a.cmp(&b), "{a} {b}");
            for above in [&a + 1u8, &a + 2u8, (&a + 1u8) << 64, b.clone()] {
                let wide = m.of_wide(&above);
                let one_more = wide.tag() == Tag::Lit && m.is_one_more(wide, x);
                assert_eq!(one_more, wide.tag() == Tag::Lit && above == &a + 1u8, "{a}");
            }
            let [from, many] = [0; 2].map(|_| (next(&mut seed) % 2700) >> (next(&mut seed) % 6));
            let right = m.of_wide(&((&a >> from) % (BigUint::from(1u8) << many)));
            let limbs = m.limbs(x);
            let answer = m.bits_from(limbs, from, many);
            assert!(m.same_literal(answer, right), "{a} {from} {many}");
            let by = u32::try_from(&b).ok().filter(|&k| k < 200);
            let all = [
                (ADD, Some(&a + &b)),
                (MUL, Some(&a * &b)),
                (SUB, Some(if a > b { &a - &b } else { zero.clone() })),
                (DIV, Some(if b > zero { &a / &b } else { zero.clone() })),
                (MOD, Some(if b > zero { &a % &b } else { a.clone() })),
                (MIN, Some((&a).min(&b).clone())),
                (MAX, Some((&a).max(&b).clone())),
                (AND, Some(&a & &b)),
                (OR, Some(&a | &b)),
                (XOR, Some(&a ^ &b)),
                (LOG2, Some(a.bits().saturating_sub(1).into())),
                (SHL, by.map(|k| &a << k)),
                (
                    SHR,
                    Some(u32::try_from(&b).map_or(zero.clone(), |k| &a >> k)),
                ),
                (POW, by.filter(|_| a.bits() < 130).map(|k| a.pow(k))),
            ];
            for (op, right) in all {
                let Some(right) = right else { continue };
                let y = if op == LOG2 { Val::nat(0) } else { y };
                let (answer, right) = (m.arithmetic(op, x, y), m.of_wide(&right));
                assert!(m.same_literal(answer, right), "{op} {a} {b}");
            }
        }
    }
}
