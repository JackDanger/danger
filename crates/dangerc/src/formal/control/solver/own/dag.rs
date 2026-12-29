//! The terms of a question, each made once, and simplified as it is made.

use std::collections::hash_map::Entry;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher};

/// Mixes the few small numbers of a key. Nothing here comes from someone who would seek collisions.
#[derive(Default)]
pub struct Mix(u64);

impl Hasher for Mix {
    fn finish(&self) -> u64 {
        self.0 ^ (self.0 >> 29)
    }
    fn write(&mut self, bytes: &[u8]) {
        for chunk in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..chunk.len()].copy_from_slice(chunk);
            self.write_u64(u64::from_le_bytes(word));
        }
    }
    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0.rotate_left(23) ^ n).wrapping_mul(0x9E37_79B9_7F4A_7C15);
    }
    fn write_u32(&mut self, n: u32) {
        self.write_u64(n.into());
    }
    fn write_u8(&mut self, n: u8) {
        self.write_u64(n.into());
    }
    fn write_usize(&mut self, n: usize) {
        self.write_u64(n as u64);
    }
    fn write_u128(&mut self, n: u128) {
        self.write_u64(n as u64);
        self.write_u64((n >> 64) as u64);
    }
}

pub type Map<K, V> = HashMap<K, V, BuildHasherDefault<Mix>>;

/// A term, by its place among all.
pub type N = u32;
pub const TRUE: N = 0;
pub const FALSE: N = 1;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub enum Op {
    /// `num` is its value.
    Const,
    /// `num` tells it from others.
    Var,
    /// What the unknown array `num` has at an index.
    Read,
    Not,
    And,
    Eq,
    Less,
    Ite,
    Add,
    Neg,
    Mul,
    Div,
    Rem,
    Flip,
    Both,
    Xor,
    Shl,
    Lshr,
    Ashr,
    /// Zeros before its argument.
    Widen,
    /// The bits from `num` on.
    Extract,
    Concat,
}

/// The arguments of a term. Almost all have at most three.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum Args {
    Few(u8, [N; 3]),
    Many(Box<[N]>),
}

impl Args {
    pub fn of(all: &[N]) -> Args {
        let mut few = [0; 3];
        if all.len() > few.len() {
            return Args::Many(all.into());
        }
        few[..all.len()].copy_from_slice(all);
        Args::Few(all.len() as u8, few)
    }
}

impl std::ops::Deref for Args {
    type Target = [N];
    fn deref(&self) -> &[N] {
        match self {
            Args::Few(n, all) => &all[..usize::from(*n)],
            Args::Many(all) => all,
        }
    }
}

#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub struct Node {
    pub op: Op,
    /// How many bits it has, and 0 for a truth value.
    pub width: u32,
    pub num: u128,
    pub args: Args,
}

/// Terms and how often each counts, and a number.
struct Sum {
    width: u32,
    terms: Vec<(N, u128)>,
    num: u128,
}

impl Sum {
    fn more(&mut self, other: Sum, times: u128) {
        other.terms.into_iter().for_each(|(n, count)| self.term(n, count.wrapping_mul(times)));
        self.num = self.num.wrapping_add(other.num.wrapping_mul(times)) & mask(self.width);
    }

    fn term(&mut self, n: N, count: u128) {
        let at = self.terms.iter().position(|t| t.0 == n).unwrap_or(self.terms.len());
        let before = self.terms.get(at).map_or(0, |t| t.1);
        let now = before.wrapping_add(count) & mask(self.width);
        if at < self.terms.len() {
            self.terms.swap_remove(at);
        }
        self.terms.extend((now != 0).then_some((n, now)));
    }

    /// Adds one part of a sum.
    fn count(&mut self, dag: &Dag, part: N) {
        let node = dag.at(part);
        let (some, sign) = if node.op == Op::Neg { (node.args[0], u128::MAX) } else { (part, 1) };
        let node = dag.at(some);
        match (node.op, node.args.first().and_then(|a| dag.num(*a))) {
            (Op::Const, _) => self.num = self.num.wrapping_add(node.num.wrapping_mul(sign)) & mask(self.width),
            (Op::Mul, Some(count)) => self.term(node.args[1], count.wrapping_mul(sign)),
            _ => self.term(some, sign),
        }
    }
}

/// What gives 1 times `odd`, modulo every power of two.
fn inverse(odd: u128) -> u128 {
    // Each round doubles how many of the low bits are right, from three.
    (0..6).fold(odd, |x, _| x.wrapping_mul(2u128.wrapping_sub(odd.wrapping_mul(x))))
}

pub struct Dag {
    nodes: Vec<Node>,
    known: Map<Node, N>,
}

fn mask(width: u32) -> u128 {
    if width >= 128 { u128::MAX } else { (1 << width) - 1 }
}

impl Dag {
    pub fn new() -> Self {
        let mut dag = Dag { nodes: Vec::new(), known: Map::default() };
        dag.make(Op::Const, 0, 1, &[]);
        dag.make(Op::Const, 0, 0, &[]);
        dag
    }

    fn make(&mut self, op: Op, width: u32, num: u128, args: &[N]) -> N {
        let node = Node { op, width, num, args: Args::of(args) };
        match self.known.entry(node) {
            Entry::Occupied(known) => *known.get(),
            Entry::Vacant(free) => {
                let n = self.nodes.len() as N;
                self.nodes.push(free.key().clone());
                *free.insert(n)
            }
        }
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Forgets every term but the first `len`.
    pub fn cut(&mut self, len: usize) {
        for node in self.nodes.drain(len..) {
            self.known.remove(&node);
        }
    }

    pub fn at(&self, n: N) -> &Node {
        &self.nodes[n as usize]
    }

    /// `all` and what is below them but for what is `done`, each after its arguments. A question can be
    /// deeper than the stack of a thread.
    pub fn below(&self, all: &[N], done: impl Fn(N) -> bool) -> Vec<N> {
        self.needed(all, done, |n| self.at(n).args.clone())
    }

    /// The same where a term needs only what `parts` gives.
    pub fn needed(&self, all: &[N], done: impl Fn(N) -> bool, parts: impl Fn(N) -> Args) -> Vec<N> {
        let mut out: Vec<N> = Vec::new();
        let mut seen: Map<N, ()> = Map::default();
        let mut open = all.to_vec();
        while let Some(n) = open.pop() {
            if !done(n) && seen.insert(n, ()).is_none() {
                out.push(n);
                open.extend_from_slice(&parts(n));
            }
        }
        // A term is made after its arguments.
        out.sort_unstable();
        out
    }

    pub fn width(&self, n: N) -> u32 {
        self.at(n).width
    }

    pub fn num(&self, n: N) -> Option<u128> {
        let node = self.at(n);
        (node.op == Op::Const).then_some(node.num)
    }

    fn truth(holds: bool) -> N {
        if holds { TRUE } else { FALSE }
    }

    pub fn word(&mut self, width: u32, num: u128) -> N {
        self.make(Op::Const, width, num & mask(width), &[])
    }

    pub fn var(&mut self, width: u32, id: u128) -> N {
        self.make(Op::Var, width, id, &[])
    }

    pub fn not(&mut self, a: N) -> N {
        match self.at(a).op {
            Op::Const => a ^ 1,
            Op::Not => self.at(a).args[0],
            _ => self.make(Op::Not, 0, 0, &[a]),
        }
    }

    pub fn and(&mut self, all: &[N]) -> N {
        let mut out: Vec<N> = Vec::with_capacity(all.len());
        for &a in all {
            match self.at(a).op {
                Op::And => out.extend_from_slice(&self.at(a).args),
                _ => out.push(a),
            }
        }
        out.retain(|a| *a != TRUE);
        out.sort_unstable();
        out.dedup();
        if out.iter().any(|a| *a == FALSE || (self.at(*a).op == Op::Not && out.binary_search(&self.at(*a).args[0]).is_ok())) {
            return FALSE;
        }
        match out[..] {
            [] => TRUE,
            [a] => a,
            _ => self.make(Op::And, 0, 0, &out),
        }
    }

    pub fn or(&mut self, all: &[N]) -> N {
        let none: Vec<N> = all.iter().map(|a| self.not(*a)).collect();
        let none = self.and(&none);
        self.not(none)
    }

    pub fn eq(&mut self, a: N, b: N) -> N {
        let (a, b) = (a.min(b), a.max(b));
        if a == b {
            return TRUE;
        }
        if self.width(a) == 0 {
            // The two truth values come before every other term.
            return match (a, b) {
                (TRUE, _) => b,
                (FALSE, _) => self.not(b),
                _ if self.not(a) == b => FALSE,
                _ => self.make(Op::Eq, 0, 0, &[a, b]),
            };
        }
        let counted = |n: N| self.at(n).args.first().is_some_and(|a| self.num(*a).is_some());
        let sum = |n: N| matches!(self.at(n).op, Op::Add | Op::Neg) || (self.at(n).op == Op::Mul && counted(n));
        if sum(a) || sum(b) {
            return self.balanced(a, b);
        }
        let (known, other) = if self.num(a).is_some() { (a, b) } else { (b, a) };
        if let Some(num) = self.num(known) {
            let Node { op, args, .. } = self.at(other).clone();
            match op {
                Op::Const => return FALSE,
                Op::Ite if self.num(args[1]).or(self.num(args[2])).is_some() => {
                    let (yes, no) = (self.eq(args[1], known), self.eq(args[2], known));
                    return self.ite(args[0], yes, no);
                }
                Op::Widen => {
                    let inner = self.width(args[0]);
                    if num > mask(inner) {
                        return FALSE;
                    }
                    let same = self.word(inner, num);
                    return self.eq(args[0], same);
                }
                _ => {}
            }
        }
        self.make(Op::Eq, 0, 0, &[a, b])
    }

    pub fn less(&mut self, a: N, b: N) -> N {
        let width = self.width(a);
        match (self.num(a), self.num(b)) {
            _ if a == b => FALSE,
            (Some(x), Some(y)) => Self::truth(x < y),
            (_, Some(0)) => FALSE,
            (Some(x), _) if x == mask(width) => FALSE,
            (_, Some(1)) => {
                let zero = self.word(width, 0);
                self.eq(a, zero)
            }
            (_, Some(y)) if y == mask(width) => {
                let last = self.eq(a, b);
                self.not(last)
            }
            (Some(x), _) => {
                let next = self.word(width, x + 1);
                let other = self.less(b, next);
                self.not(other)
            }
            _ => self.make(Op::Less, 0, 0, &[a, b]),
        }
    }

    pub fn ite(&mut self, c: N, a: N, b: N) -> N {
        if c == TRUE || a == b {
            return a;
        }
        if c == FALSE {
            return b;
        }
        if self.at(c).op == Op::Not {
            return self.ite(self.at(c).args[0], b, a);
        }
        let width = self.width(a);
        if width == 0 && (a < 2 || b < 2) {
            let not = self.not(c);
            return match (a, b) {
                (TRUE, _) => self.or(&[c, b]),
                (FALSE, _) => self.and(&[not, b]),
                (_, TRUE) => self.or(&[not, a]),
                _ => self.and(&[c, a]),
            };
        }
        self.make(Op::Ite, width, 0, &[c, a, b])
    }

    /// What `a` is a sum of: terms and how often each counts, and a number. Everything is modulo the
    /// size of the words.
    fn linear(&self, a: N) -> Sum {
        let node = self.at(a);
        let mut out = Sum { width: node.width, terms: Vec::new(), num: 0 };
        match node.op {
            Op::Add => node.args.iter().for_each(|part| out.count(self, *part)),
            _ => out.count(self, a),
        }
        out
    }

    /// The one term for a sum, in which each term stands once.
    fn summed(&mut self, Sum { width, mut terms, num }: Sum) -> N {
        terms.sort_unstable();
        let mut parts: Vec<N> = Vec::with_capacity(terms.len() + 1);
        for (n, count) in terms {
            let minus = count.wrapping_neg() & mask(width);
            let (count, negative) = if minus < count { (minus, true) } else { (count, false) };
            let some = if count == 1 {
                n
            } else {
                let count = self.word(width, count);
                self.make(Op::Mul, width, 0, &[count, n])
            };
            parts.push(if negative { self.make(Op::Neg, width, 0, &[some]) } else { some });
        }
        if num != 0 || parts.is_empty() {
            parts.push(self.word(width, num));
        }
        if parts.len() == 1 { parts[0] } else { self.make(Op::Add, width, 0, &parts) }
    }

    pub fn add(&mut self, all: &[N]) -> N {
        let mut out = Sum { width: self.width(all[0]), terms: Vec::new(), num: 0 };
        all.iter().for_each(|a| out.more(self.linear(*a), 1));
        self.summed(out)
    }

    pub fn neg(&mut self, a: N) -> N {
        self.times(a, u128::MAX)
    }

    pub fn times(&mut self, a: N, count: u128) -> N {
        let mut out = Sum { width: self.width(a), terms: Vec::new(), num: 0 };
        out.more(self.linear(a), count);
        self.summed(out)
    }

    fn difference(&self, a: N, b: N) -> Sum {
        let mut out = self.linear(a);
        out.more(self.linear(b), u128::MAX);
        out
    }

    /// Whether two words are the same, once what both count is gone.
    fn balanced(&mut self, a: N, b: N) -> N {
        let mut left = self.difference(a, b);
        let (width, half) = (left.width, mask(left.width) / 2);
        left.terms.sort_unstable();
        match left.terms[..] {
            [] => return Self::truth(left.num == 0),
            [(n, count)] if count & 1 == 1 => {
                let is = left.num.wrapping_neg().wrapping_mul(inverse(count));
                let is = self.word(width, is);
                return self.eq(n, is);
            }
            _ => {}
        }
        if left.num & 1 == 1 && left.terms.iter().all(|t| t.1 & 1 == 0) {
            return FALSE;
        }
        // The same question from either end is one term.
        if left.terms[0].1 > half {
            let other = std::mem::replace(&mut left, Sum { width, terms: Vec::new(), num: 0 });
            left.more(other, u128::MAX);
        }
        let mut right = Sum { width, terms: Vec::new(), num: 0 };
        for (n, count) in std::mem::take(&mut left.terms) {
            if count > half { right.terms.push((n, count.wrapping_neg() & mask(width))) } else { left.terms.push((n, count)) }
        }
        if left.num > half || right.terms.is_empty() {
            right.num = std::mem::take(&mut left.num).wrapping_neg() & mask(width);
        }
        let (a, b) = (self.summed(left), self.summed(right));
        self.make(Op::Eq, 0, 0, &[a.min(b), a.max(b)])
    }

    /// The unknowns that an equation of words gives, each in terms of the others.
    pub fn solved(&mut self, a: N, b: N) -> Vec<(N, N)> {
        let all = self.difference(a, b);
        let single = |count: u128| count == 1 || count == mask(all.width);
        let vars: Vec<(N, u128)> = all.terms.iter().copied().filter(|(n, count)| self.at(*n).op == Op::Var && single(*count)).collect();
        let mut out = Vec::new();
        for (var, count) in vars {
            let mut rest = Sum { width: all.width, terms: Vec::new(), num: 0 };
            rest.more(Sum { width: all.width, terms: all.terms.iter().copied().filter(|t| t.0 != var).collect(), num: all.num }, count.wrapping_neg());
            out.push((var, self.summed(rest)));
        }
        out
    }

    /// `a` with its sign turned over. Signed words are in the order in which these are unsigned.
    pub fn raised(&mut self, a: N) -> N {
        let width = self.width(a);
        let half = self.word(width, 1 << (width - 1));
        self.add(&[a, half])
    }

    /// A term of any other operator.
    pub fn other(&mut self, op: Op, width: u32, num: u128, args: &[N]) -> N {
        let known: Option<Vec<u128>> = args.iter().map(|a| self.num(*a)).collect();
        if let Some(known) = known.filter(|_| op != Op::Read) {
            let value = self.value(op, width, num, &known, args);
            return self.word(width, value);
        }
        let known = |k: usize| args.get(k).and_then(|a| self.num(*a));
        match op {
            Op::Extract | Op::Widen if self.width(args[0]) == width => args[0],
            Op::Mul if known(0).or(known(1)).is_some() => {
                let (count, of) = if known(0).is_some() { (known(0), args[1]) } else { (known(1), args[0]) };
                self.times(of, count.unwrap_or(0))
            }
            Op::Both if known(0) == Some(0) || known(1) == Some(0) => self.word(width, 0),
            Op::Mul | Op::Both => {
                let same = (op == Op::Both).then_some(mask(width));
                match (same.is_some() && known(0) == same, same.is_some() && known(1) == same) {
                    (true, _) => args[1],
                    (_, true) => args[0],
                    _ => self.make(op, width, num, &[args[0].min(args[1]), args[0].max(args[1])]),
                }
            }
            Op::Div if known(1) == Some(0) => self.word(width, u128::MAX),
            Op::Div if known(1) == Some(1) => args[0],
            Op::Div if known(1).is_some_and(u128::is_power_of_two) => {
                let shift = self.word(width, u128::from(known(1).unwrap().trailing_zeros()));
                self.other(Op::Lshr, width, 0, &[args[0], shift])
            }
            Op::Rem if known(1) == Some(0) => args[0],
            Op::Rem if known(1) == Some(1) => self.word(width, 0),
            Op::Rem if known(1).is_some_and(u128::is_power_of_two) => {
                let low = self.word(width, known(1).unwrap() - 1);
                self.other(Op::Both, width, 0, &[args[0], low])
            }
            Op::Shl | Op::Lshr | Op::Ashr if known(1) == Some(0) => args[0],
            Op::Shl | Op::Lshr | Op::Ashr if known(0) == Some(0) => self.word(width, 0),
            Op::Shl | Op::Lshr if known(1).is_some_and(|s| s >= u128::from(width)) => self.word(width, 0),
            Op::Ashr if known(0) == Some(mask(width)) => args[0],
            _ => self.make(op, width, num, args),
        }
    }

    /// The term of the operator of `n` over other arguments.
    pub fn over(&mut self, n: N, args: &[N]) -> N {
        let Node { op, width, num, .. } = *self.at(n);
        match op {
            Op::Const | Op::Var => n,
            Op::Not => self.not(args[0]),
            Op::And => self.and(args),
            Op::Eq => self.eq(args[0], args[1]),
            Op::Less => self.less(args[0], args[1]),
            Op::Ite => self.ite(args[0], args[1], args[2]),
            Op::Add => self.add(args),
            Op::Neg => self.neg(args[0]),
            _ => self.other(op, width, num, args),
        }
    }

    /// What an operator gives for the values of `args`, as SMT-LIB defines it.
    pub fn value(&self, op: Op, width: u32, num: u128, values: &[u128], args: &[N]) -> u128 {
        let v = |k: usize| values[k];
        let out = match op {
            Op::Const | Op::Var | Op::Read => num,
            Op::Not => return 1 - v(0),
            Op::And => return u128::from(values.iter().all(|v| *v == 1)),
            Op::Eq => return u128::from(v(0) == v(1)),
            Op::Less => return u128::from(v(0) < v(1)),
            Op::Ite => return if v(0) == 1 { v(1) } else { v(2) },
            Op::Add => values.iter().fold(0, |sum: u128, v| sum.wrapping_add(*v)),
            Op::Neg => v(0).wrapping_neg(),
            Op::Mul => v(0).wrapping_mul(v(1)),
            Op::Div => v(0).checked_div(v(1)).unwrap_or(u128::MAX),
            Op::Rem => v(0).checked_rem(v(1)).unwrap_or(v(0)),
            Op::Flip => !v(0),
            Op::Both => v(0) & v(1),
            Op::Xor => v(0) ^ v(1),
            Op::Shl => {
                let shift = v(1);
                if shift >= u128::from(width) { 0 } else { v(0).wrapping_shl(shift as u32) }
            }
            Op::Lshr => {
                let shift = v(1);
                if shift >= u128::from(width) { 0 } else { v(0) >> (shift as u32) }
            }
            Op::Ashr => {
                let shift = v(1);
                let sign = (v(0) >> (width - 1)) & 1;
                if shift >= u128::from(width) {
                    if sign == 1 { u128::MAX } else { 0 }
                } else if sign == 1 {
                    (v(0) >> (shift as u32)) | u128::MAX.checked_shl(width - shift as u32).unwrap_or(0)
                } else {
                    v(0) >> (shift as u32)
                }
            }
            Op::Widen => v(0),
            Op::Extract => v(0) >> num,
            Op::Concat => (v(0) << self.width(args[1])) | v(1),
        };
        out & mask(width)
    }
}
