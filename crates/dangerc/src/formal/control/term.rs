//! Hash-consed quantifier-free bit-vector and array terms with constant folding.

use std::borrow::Cow;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;
use std::hash::{Hash, Hasher as _};
use std::sync::Arc;

use shared::{Long, Table};

pub mod prints;
mod shared;

pub type T = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Scalar {
    Bool,
    Bv(u32),
    Int,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    Scalar(Scalar),
    /// Indexed by 64-bit words, as `usize` is.
    Array(Scalar),
    /// Indexed by a tuple of words. The solver never sees one: each [`Terms::get`] of an unknown
    /// map becomes a constant, equal to every other one at an equal key.
    Map(Scalar),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Node {
    Bool(bool),
    Bv(u32, u64),
    Int(i128),
    Var(String),
    App(String, Vec<T>),
    Constant(T),
    Lambda(T, T),
}

/// An operator on words, for simulation, which looks at nothing else in most terms.
#[derive(Clone, Copy)]
enum Plain {
    Word(u64),
    /// Where its arguments are in [`Terms::parts`], and how many.
    And(u32, u32),
    Or(u32, u32),
    Not(T),
    Ite(T, T, T),
    Eq(T, T),
    Less(T, T),
    AtMost(T, T),
    /// Of two words of so many bits.
    SignedLess(T, T, u8),
    SignedAtMost(T, T, u8),
    Add(T, T, u8),
    /// The low bits of a word, or all of them and zeros: so many are left.
    Low(T, u8),
    /// A word of so many bits, whose sign fills so many.
    Signed(T, u8, u8),
    /// Anything else, which [`Terms::value`] looks up.
    Other,
}

#[derive(Clone, Default)]
pub struct Terms {
    nodes: Long<(Node, Sort)>,
    /// How to find the word that each node stands for.
    plain: Long<Plain>,
    /// The arguments of every `and` and `or`.
    parts: Long<T>,
    /// The last term with each hash, and for each term the one before it with the same hash.
    known: Table<u64, T, Numbered>,
    earlier: Long<Option<T>>,
    names: Vec<(T, String)>,
    /// Whether scripts have [`SHORT`] words in place of long ones. No proof may come of those.
    pub short: bool,
    /// The values read from each unknown map.
    reads: Map<Vec<T>>,
    found: Table<(T, Vec<T>), T, Numbered>,
    /// What each array reads at each index, as [`Terms::select`] expanded it.
    picked: Table<(T, T), T, Numbered>,
}

/// The most array terms that one [`Terms::select`] walks through to expand a read. Past it the read
/// stays an SMT `select`, which is never wrong, only harder for the solver.
const PICKING: usize = 1 << 16;

/// How many terms take longer to free than a thread to start.
const MANY: usize = 1 << 12;

pub const BOOL: Sort = Sort::Scalar(Scalar::Bool);
pub const INT: Sort = Sort::Scalar(Scalar::Int);

fn mask(width: u32) -> u64 {
    if width >= 64 { u64::MAX } else { (1 << width) - 1 }
}

pub fn signed(width: u32, value: u64) -> i64 {
    let shift = 64 - width;
    ((value << shift) as i64) >> shift
}

/// The width of long words in a script that only guides a search.
pub const SHORT: u32 = 8;

fn shorter(width: u32) -> u32 {
    if width > 16 { SHORT } else { width }
}

/// The short word that plays the part of a long one: its low bits, but the bounds stay bounds.
fn shortened(width: u32, value: u64) -> u64 {
    let half = 1 << (SHORT - 1);
    match shorter(width) {
        w if w == width => value,
        _ if value == 1 << (width - 1) => half,
        _ if value == (1 << (width - 1)) - 1 => half - 1,
        _ => value & mask(SHORT),
    }
}

impl Terms {
    fn sort_text(&self, sort: Sort) -> Cow<'static, str> {
        let width = |w: u32| if self.short { shorter(w) } else { w };
        let scalar = |s: Scalar| match s {
            Scalar::Bool => Cow::Borrowed("Bool"),
            Scalar::Int => Cow::Borrowed("Int"),
            Scalar::Bv(64) if !self.short => Cow::Borrowed("(_ BitVec 64)"),
            Scalar::Bv(w) => Cow::Owned(format!("(_ BitVec {})", width(w))),
        };
        match sort {
            Sort::Scalar(s) => scalar(s),
            Sort::Array(s) => Cow::Owned(format!("(Array (_ BitVec {}) {})", width(64), scalar(s))),
            Sort::Map(_) => unreachable!("a map in a script"),
        }
    }

    /// An operation as a script writes it. None for a resize that changes nothing there.
    fn op_text<'o>(&self, op: &'o str, args: &[T], sort: Sort) -> Option<Cow<'o, str>> {
        let (true, Sort::Scalar(Scalar::Bv(to)), true) = (self.short, sort, op.starts_with("(_ ")) else { return Some(Cow::Borrowed(op)) };
        let (from, to) = (shorter(self.width(args[0])), shorter(to));
        match from.cmp(&to) {
            std::cmp::Ordering::Equal => None,
            std::cmp::Ordering::Greater => Some(Cow::Owned(format!("(_ extract {} 0)", to - 1))),
            std::cmp::Ordering::Less if op.starts_with("(_ sign") => Some(Cow::Owned(format!("(_ sign_extend {})", to - from))),
            std::cmp::Ordering::Less => Some(Cow::Owned(format!("(_ zero_extend {})", to - from))),
        }
    }

    /// The word of `width` bits that a script's value stands for.
    pub fn lengthened(&self, width: u32, is_signed: bool, value: u64) -> u64 {
        if self.short && is_signed && shorter(width) < width { signed(SHORT, value) as u64 & mask(width) } else { value }
    }

    /// The term that is `node`, which is not an operation.
    fn add(&mut self, node: Node, sort: Sort) -> T {
        let mut hash = ByNumber::default();
        (&node, sort).hash(&mut hash);
        let hash = hash.finish();
        self.known_as(hash, |n, s| *s == sort && *n == node).unwrap_or_else(|| self.push(node, sort, hash))
    }

    /// The term that applies `op` to `args`. Most exist already, so it builds nothing to look.
    fn app(&mut self, op: &str, args: &[T], sort: Sort) -> T {
        let mut hash = ByNumber::default();
        (op, args, sort).hash(&mut hash);
        let hash = hash.finish();
        let same = |n: &Node, s: &Sort| *s == sort && matches!(n, Node::App(o, a) if o == op && a == args);
        self.known_as(hash, same).unwrap_or_else(|| self.push(Node::App(op.to_owned(), args.to_vec()), sort, hash))
    }

    fn known_as(&self, hash: u64, same: impl Fn(&Node, &Sort) -> bool) -> Option<T> {
        let mut at = self.known.get(&hash).copied();
        while let Some(t) = at {
            let (node, sort) = &self.nodes[t as usize];
            if same(node, sort) {
                return at;
            }
            at = self.earlier[t as usize];
        }
        None
    }

    fn push(&mut self, node: Node, sort: Sort, hash: u64) -> T {
        let t = self.nodes.len() as T;
        let plain = self.plainly(&node, sort);
        self.plain.push(plain);
        self.nodes.push((node, sort));
        self.earlier.push(self.known.get(&hash).copied());
        self.known.insert(hash, t);
        t
    }

    fn plainly(&mut self, node: &Node, sort: Sort) -> Plain {
        let word = |t: T| matches!(self.sort(t), Sort::Scalar(Scalar::Bool | Scalar::Bv(_)));
        match node {
            Node::Bool(b) => Plain::Word(u64::from(*b)),
            Node::Bv(_, v) => Plain::Word(*v),
            Node::App(op, args) => match (op.as_str(), &args[..]) {
                ("and" | "or", _) => {
                    let (from, many) = (self.parts.len() as u32, args.len() as u32);
                    self.parts.extend(args);
                    if op == "and" { Plain::And(from, many) } else { Plain::Or(from, many) }
                }
                ("not", [a]) => Plain::Not(*a),
                ("ite", [c, a, b]) if matches!(sort, Sort::Scalar(Scalar::Bool | Scalar::Bv(_))) => Plain::Ite(*c, *a, *b),
                ("=", [a, b]) if word(*a) && word(*b) => Plain::Eq(*a, *b),
                ("bvult", [a, b]) => Plain::Less(*a, *b),
                ("bvule", [a, b]) => Plain::AtMost(*a, *b),
                (op, [a, rest @ ..]) => match (op, rest, self.sort(*a), sort) {
                    ("bvslt", [b], Sort::Scalar(Scalar::Bv(w)), _) => Plain::SignedLess(*a, *b, w as u8),
                    ("bvsle", [b], Sort::Scalar(Scalar::Bv(w)), _) => Plain::SignedAtMost(*a, *b, w as u8),
                    ("bvadd", [b], _, Sort::Scalar(Scalar::Bv(out))) => Plain::Add(*a, *b, out as u8),
                    (_, [], Sort::Scalar(Scalar::Bv(w)), Sort::Scalar(Scalar::Bv(out))) if op.starts_with("(_ sign_extend") => {
                        Plain::Signed(*a, w as u8, out as u8)
                    }
                    (_, [], Sort::Scalar(_), Sort::Scalar(Scalar::Bv(out)))
                        if op.starts_with("(_ zero_extend") || (op.starts_with("(_ extract") && op.ends_with(" 0)")) =>
                    {
                        Plain::Low(*a, out as u8)
                    }
                    _ => Plain::Other,
                },
                _ => Plain::Other,
            },
            _ => Plain::Other,
        }
    }

    pub fn sort(&self, t: T) -> Sort {
        self.nodes[t as usize].1
    }

    pub fn width(&self, t: T) -> u32 {
        match self.sort(t) {
            Sort::Scalar(Scalar::Bv(w)) => w,
            other => unreachable!("not a bit-vector term: {other:?}"),
        }
    }

    /// A fresh unconstrained constant, shown as `name` in a counterexample.
    pub fn fresh(&mut self, name: &str, sort: Sort) -> T {
        let t = self.add(Node::Var(format!("v{}", self.nodes.len())), sort);
        self.names.push((t, name.to_owned()));
        t
    }

    /// A variable by its name, which the reader calls the same term at every derivation of it. A
    /// lambda binds one, and the arrays that the sources of a slice read through say where an
    /// element is with it.
    pub fn bound(&mut self, name: &str, sort: Sort) -> T {
        self.add(Node::Var(name.to_owned()), sort)
    }

    pub fn name_of(&self, t: T) -> Option<&str> {
        self.names.binary_search_by_key(&t, |(n, _)| *n).ok().map(|k| self.names[k].1.as_str())
    }

    /// Whether `t` is a constant whose value the script does not fix.
    pub fn is_constant(&self, t: T) -> bool {
        matches!(self.nodes[t as usize].0, Node::Var(_))
    }

    pub fn bool(&mut self, b: bool) -> T {
        self.add(Node::Bool(b), BOOL)
    }

    pub fn bv(&mut self, width: u32, value: u64) -> T {
        self.add(Node::Bv(width, value & mask(width)), Sort::Scalar(Scalar::Bv(width)))
    }

    pub fn int(&mut self, value: i128) -> T {
        self.add(Node::Int(value), INT)
    }

    pub fn is_int(&self, t: T) -> bool {
        self.sort(t) == INT
    }

    pub fn as_int(&self, t: T) -> Option<i128> {
        match self.nodes[t as usize].0 {
            Node::Int(v) => Some(v),
            _ => None,
        }
    }

    pub fn bv_to_int(&mut self, t: T, signed_bv: bool) -> T {
        if self.is_int(t) {
            return t;
        }
        let w = self.width(t);
        if let Some(v) = self.as_bv(t) {
            let n = if signed_bv { i128::from(signed(w, v)) } else { i128::from(v) };
            return self.int(n);
        }
        let u = self.app("bv2int", &[t], INT);
        if !signed_bv {
            return u;
        }
        let zero = self.bv(w, 0);
        let neg = self.cmp("bvslt", t, zero);
        let modulus = self.int(1i128 << w);
        let adjusted = self.int_bin("-", u, modulus);
        self.ite(neg, adjusted, u)
    }

    pub fn int_neg(&mut self, a: T) -> T {
        if let Some(v) = self.as_int(a) {
            if let Some(n) = v.checked_neg() {
                return self.int(n);
            }
        }
        self.app("-", &[a], INT)
    }

    pub fn int_bin(&mut self, op: &str, a: T, b: T) -> T {
        if let (Some(x), Some(y)) = (self.as_int(a), self.as_int(b)) {
            let folded = match op {
                "+" => x.checked_add(y),
                "-" => x.checked_sub(y),
                "*" => x.checked_mul(y),
                "div" if y != 0 => {
                    let q = x.checked_div(y);
                    let r = x.checked_rem(y);
                    match (q, r) {
                        (Some(q), Some(r)) if r < 0 => {
                            if y > 0 { q.checked_sub(1) } else { q.checked_add(1) }
                        }
                        (Some(q), Some(_)) => Some(q),
                        _ => None,
                    }
                }
                "mod" if y != 0 => x.checked_rem(y).map(|r| if r < 0 { r + y.abs() } else { r }),
                _ => None,
            };
            if let Some(v) = folded {
                return self.int(v);
            }
        }
        match (op, self.as_int(a), self.as_int(b)) {
            ("+", Some(0), _) => return b,
            ("+", _, Some(0)) | ("-", _, Some(0)) => return a,
            ("-", Some(0), _) => return self.int_neg(b),
            ("*", Some(0), _) | ("*", _, Some(0)) => return self.int(0),
            ("*", Some(1), _) => return b,
            ("*", _, Some(1)) => return a,
            _ => {}
        }
        self.app(op, &[a, b], INT)
    }

    pub fn int_cmp(&mut self, op: &str, a: T, b: T) -> T {
        if let (Some(x), Some(y)) = (self.as_int(a), self.as_int(b)) {
            let res = match op {
                "<" => x < y,
                "<=" => x <= y,
                ">" => x > y,
                ">=" => x >= y,
                "=" => x == y,
                _ => unreachable!("bad int cmp {op}"),
            };
            return self.bool(res);
        }
        if a == b {
            return self.bool(matches!(op, "<=" | ">=" | "="));
        }
        self.app(op, &[a, b], BOOL)
    }

    pub fn as_bool(&self, t: T) -> Option<bool> {
        match self.nodes[t as usize].0 {
            Node::Bool(b) => Some(b),
            _ => None,
        }
    }

    pub fn as_bv(&self, t: T) -> Option<u64> {
        match self.nodes[t as usize].0 {
            Node::Bv(_, v) => Some(v),
            _ => None,
        }
    }

    /// What `facts`, all of which hold, say of `cond`: a fact or a part of one that is `cond` or its
    /// negation, or that keeps the word `cond` compares with a number inside an interval of numbers
    /// that decides it, such as `x == 3` or `x >= 16` for `x == 5`. A fact that no part of an `or`
    /// holds says that of each part. Nothing is built, so a caller may ask at every branch.
    pub fn decided_by(&self, facts: &[T], cond: T) -> Option<bool> {
        if facts.is_empty() {
            return None;
        }
        let (negated, plain) = match &self.nodes[cond as usize].0 {
            Node::App(op, args) if op == "not" => (true, args[0]),
            _ => (false, cond),
        };
        // The word that `plain` compares with a number, and the values of it where `plain` holds.
        let wanted = self.interval(plain, false);
        let look = |no: bool, inner: T| -> Option<bool> {
            if inner == plain {
                return Some(no == negated);
            }
            let ((word, lo, hi), (other, from, to)) = (wanted?, self.interval(inner, no)?);
            if word != other {
                return None;
            }
            if lo <= from && to <= hi {
                Some(!negated)
            } else if to < lo || hi < from {
                Some(negated)
            } else {
                None
            }
        };
        let fact_says = |fact: T| -> Option<bool> {
            match &self.nodes[fact as usize].0 {
                Node::App(op, args) if op == "not" => {
                    if let Node::App(or, parts) = &self.nodes[args[0] as usize].0 {
                        if or == "or" {
                            return parts.iter().take(64).find_map(|&p| look(true, p)).or_else(|| look(true, args[0]));
                        }
                    }
                    look(true, args[0])
                }
                _ => look(false, fact),
            }
        };
        for &fact in facts.iter().rev().take(64) {
            let said = match &self.nodes[fact as usize].0 {
                Node::App(op, args) if op == "and" => args.iter().take(64).find_map(|&a| fact_says(a)),
                _ => fact_says(fact),
            };
            if said.is_some() {
                return said;
            }
        }
        None
    }

    /// Where `t`, or its negation where `no`, compares a word with a number: the word, and the least
    /// and the greatest value of it where that holds. Unsigned comparisons and equality only.
    fn interval(&self, t: T, no: bool) -> Option<(T, u64, u64)> {
        let Node::App(op, args) = &self.nodes[t as usize].0 else { return None };
        let [a, b] = args[..] else { return None };
        if !self.is_word(a) {
            return None;
        }
        let max = mask(self.width(a));
        match (op.as_str(), self.as_bv(a), self.as_bv(b)) {
            ("=", None, Some(k)) | ("=", Some(k), None) if !no => Some((if self.as_bv(a).is_none() { a } else { b }, k, k)),
            // x < c, x <= c, or their negations x >= c, x > c.
            ("bvult", None, Some(c)) => if no { Some((a, c, max)) } else { Some((a, 0, c.checked_sub(1)?)) },
            ("bvule", None, Some(c)) => if no { (c < max).then(|| (a, c + 1, max)) } else { Some((a, 0, c)) },
            // c < x, c <= x, or their negations x <= c, x < c.
            ("bvult", Some(c), None) => if no { Some((b, 0, c)) } else { (c < max).then(|| (b, c + 1, max)) },
            ("bvule", Some(c), None) => if no { Some((b, 0, c.checked_sub(1)?)) } else { Some((b, c, max)) },
            _ => None,
        }
    }

    pub fn not(&mut self, a: T) -> T {
        if let Some(b) = self.as_bool(a) {
            return self.bool(!b);
        }
        if let Node::App(op, args) = &self.nodes[a as usize].0 {
            if op == "not" {
                return args[0];
            }
        }
        self.app("not", &[a], BOOL)
    }

    fn junction(&mut self, op: &str, unit: bool, parts: &[T]) -> T {
        let mut flat: Vec<T> = Vec::new();
        for &p in parts {
            let inner = match &self.nodes[p as usize].0 {
                Node::App(o, args) if o == op => &args[..],
                _ => std::slice::from_ref(&p),
            };
            for &q in inner {
                match self.as_bool(q) {
                    Some(b) if b == unit => {}
                    Some(_) => return self.bool(!unit),
                    None => flat.push(q),
                }
            }
        }
        flat.sort_unstable();
        flat.dedup();
        for &q in &flat {
            let opposite = self.not(q);
            if flat.binary_search(&opposite).is_ok() {
                return self.bool(!unit);
            }
        }
        match flat.len() {
            0 => self.bool(unit),
            1 => flat[0],
            _ => self.app(op, &flat, BOOL),
        }
    }

    pub fn and(&mut self, parts: &[T]) -> T {
        self.junction("and", true, parts)
    }

    pub fn or(&mut self, parts: &[T]) -> T {
        self.junction("or", false, parts)
    }

    pub fn implies(&mut self, a: T, b: T) -> T {
        let na = self.not(a);
        self.or(&[na, b])
    }

    pub fn ite(&mut self, c: T, a: T, b: T) -> T {
        if a == b {
            return a;
        }
        if let Some(c) = self.as_bool(c) {
            return if c { a } else { b };
        }
        if self.sort(a) == BOOL {
            let (then, otherwise) = (self.implies(c, a), self.or(&[c, b]));
            return self.and(&[then, otherwise]);
        }
        let sort = self.sort(a);
        assert_eq!(sort, self.sort(b), "both arms of a merge have one sort");
        self.app("ite", &[c, a, b], sort)
    }

    pub fn eq(&mut self, a: T, b: T) -> T {
        if a == b {
            return self.bool(true);
        }
        if let (Some(x), Some(y)) = (self.as_bv(a), self.as_bv(b)) {
            return self.bool(x == y);
        }
        if self.sort(a) == BOOL {
            if let Some(x) = self.as_bool(a) {
                return if x { b } else { self.not(b) };
            }
            if let Some(y) = self.as_bool(b) {
                return if y { a } else { self.not(a) };
            }
        }
        let (a, b) = (a.min(b), a.max(b));
        self.app("=", &[a, b], BOOL)
    }

    /// A same-width bit-vector operation by its SMT-LIB name.
    pub fn bin(&mut self, op: &str, a: T, b: T) -> T {
        let w = self.width(a);
        if let (Some(x), Some(y)) = (self.as_bv(a), self.as_bv(b)) {
            if let Some(v) = fold(op, w, x, y) {
                return self.bv(w, v);
            }
        }
        let zero = |s: &Self, t: T| s.as_bv(t) == Some(0);
        match op {
            "bvadd" | "bvor" | "bvxor" if zero(self, a) => return b,
            "bvadd" | "bvor" | "bvxor" | "bvsub" | "bvshl" | "bvlshr" | "bvashr" if zero(self, b) => return a,
            "bvand" | "bvmul" if zero(self, a) || zero(self, b) => return self.bv(w, 0),
            "bvmul" if self.as_bv(a) == Some(1) => return b,
            "bvmul" | "bvudiv" if self.as_bv(b) == Some(1) => return a,
            _ => {}
        }
        self.app(op, &[a, b], Sort::Scalar(Scalar::Bv(w)))
    }

    /// A comparison by its SMT-LIB name. A strict or loose comparison the other way around stands
    /// on its own, so the fold below needs only the four that grow the reading up.
    pub fn cmp(&mut self, op: &str, a: T, b: T) -> T {
        let (op, a, b) = match op {
            "bvugt" => ("bvult", b, a),
            "bvuge" => ("bvule", b, a),
            "bvsgt" => ("bvslt", b, a),
            "bvsge" => ("bvsle", b, a),
            other => (other, a, b),
        };
        let w = self.width(a);
        if a == b {
            return self.bool(op.ends_with('e'));
        }
        if let (Some(x), Some(y)) = (self.as_bv(a), self.as_bv(b)) {
            let (p, q) = (signed(w, x), signed(w, y));
            return self.bool(match op {
                "bvult" => x < y,
                "bvule" => x <= y,
                "bvslt" => p < q,
                "bvsle" => p <= q,
                _ => unreachable!("comparison {op}"),
            });
        }
        self.app(op, &[a, b], BOOL)
    }

    pub fn resize(&mut self, a: T, width: u32, from_signed: bool) -> T {
        let w = self.width(a);
        if w == width {
            return a;
        }
        if let Some(v) = self.as_bv(a) {
            let v = if from_signed { signed(w, v) as u64 } else { v };
            return self.bv(width, v);
        }
        let op = if width < w {
            format!("(_ extract {} 0)", width - 1)
        } else if from_signed {
            format!("(_ sign_extend {})", width - w)
        } else {
            format!("(_ zero_extend {})", width - w)
        };
        self.app(&op, &[a], Sort::Scalar(Scalar::Bv(width)))
    }

    pub fn constant_array(&mut self, value: T) -> T {
        let Sort::Scalar(elem) = self.sort(value) else { unreachable!("nested array") };
        self.add(Node::Constant(value), Sort::Array(elem))
    }

    pub fn lambda(&mut self, bound: T, body: T) -> T {
        let Sort::Scalar(elem) = self.sort(body) else { unreachable!("nested array") };
        self.add(Node::Lambda(bound, body), Sort::Array(elem))
    }

    /// The element of `array` at `index`. A read through stores and `ite`s of arrays becomes an
    /// `ite` of the values stored, down to the array that they start from, so that the solver sees no
    /// array where the program builds one from a constant: z3 gives up on a read at a symbolic place
    /// of a long array that a step function builds, where the same read as words is easy. A store at
    /// another literal place than a literal `index` is passed over.
    pub fn select(&mut self, array: T, index: T) -> T {
        if let Some(&t) = self.picked.get(&(array, index)) {
            return t;
        }
        // At a literal place, the stores at other literal places are passed over without a trace:
        // a step function that writes a long array word by word reads each word through all of
        // them, and remembering every array on the way costs more than walking it again.
        let mut at = array;
        if self.as_bv(index).is_some() {
            while let Node::App(op, args) = &self.nodes[at as usize].0 {
                if op != "store" {
                    break;
                }
                if args[1] == index {
                    let value = args[2];
                    self.picked.insert((array, index), value);
                    return value;
                }
                if self.as_bv(args[1]).is_none() {
                    break;
                }
                at = args[0];
            }
        }
        let t = match self.picked.get(&(at, index)) {
            Some(&t) => t,
            None => self.pick(at, index).unwrap_or_else(|| self.read(at, index)),
        };
        self.picked.insert((array, index), t);
        t
    }

    /// A read that is not expanded, but passes over the stores at other literal places.
    fn read(&mut self, array: T, index: T) -> T {
        let mut at = array;
        loop {
            match self.nodes[at as usize].0.clone() {
                Node::Constant(value) => return value,
                Node::App(op, args) if op == "store" => {
                    if args[1] == index {
                        return args[2];
                    }
                    if self.as_bv(args[1]).is_some() && self.as_bv(index).is_some() {
                        at = args[0];
                        continue;
                    }
                    break;
                }
                _ => break,
            }
        }
        let Sort::Array(elem) = self.sort(at) else { unreachable!("select from a scalar") };
        self.app("select", &[at, index], Sort::Scalar(elem))
    }

    /// The expanded read of `array` at `index`, or None if it walks through more than [`PICKING`]
    /// arrays. It walks without recursion, since a step function nests thousands of stores.
    fn pick(&mut self, array: T, index: T) -> Option<T> {
        let literal = self.as_bv(index).is_some();
        // An array is on the stack twice: first to push what it reads from, then to read it.
        let mut stack = vec![(array, false)];
        let mut walked = 0;
        while let Some((at, ready)) = stack.pop() {
            if self.picked.get(&(at, index)).is_some() {
                continue;
            }
            let node = self.nodes[at as usize].0.clone();
            let below: Vec<T> = match &node {
                Node::App(op, args) if op == "store" => {
                    if args[1] == index {
                        Vec::new()
                    } else {
                        vec![args[0]]
                    }
                }
                Node::App(op, args) if op == "ite" => vec![args[1], args[2]],
                _ => Vec::new(),
            };
            if !ready {
                walked += 1;
                if walked > PICKING {
                    return None;
                }
                stack.push((at, true));
                stack.extend(below.into_iter().filter(|b| self.picked.get(&(*b, index)).is_none()).map(|b| (b, false)));
                continue;
            }
            let t = match node {
                Node::Constant(value) => value,
                Node::App(op, args) if op == "store" => {
                    if args[1] == index {
                        args[2]
                    } else {
                        let rest = self.expanded(args[0], index);
                        if literal && self.as_bv(args[1]).is_some() {
                            rest
                        } else {
                            let here = self.eq(index, args[1]);
                            self.ite(here, args[2], rest)
                        }
                    }
                }
                Node::App(op, args) if op == "ite" => {
                    let (yes, no) = (self.expanded(args[1], index), self.expanded(args[2], index));
                    self.ite(args[0], yes, no)
                }
                Node::Lambda(bound, body) if !self.would_capture(body, bound, index) => self.specialize(body, bound, index),
                _ => {
                    let Sort::Array(elem) = self.sort(at) else { unreachable!("select from a scalar") };
                    self.app("select", &[at, index], Sort::Scalar(elem))
                }
            };
            self.picked.insert((at, index), t);
        }
        Some(self.expanded(array, index))
    }

    /// Whether a `lambda` inside `body` binds a name of `index`, which would mean something else there
    /// once it stands in place of `bound`.
    fn would_capture(&self, body: T, bound: T, index: T) -> bool {
        let named = self.free(index);
        if named.is_empty() {
            return false;
        }
        let (mut seen, mut stack) = (Set::default(), vec![body]);
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            match &self.nodes[t as usize].0 {
                Node::Lambda(own, _) if *own != bound && named.contains(own) => return true,
                Node::Lambda(_, body) | Node::Constant(body) => stack.push(*body),
                Node::App(_, args) => stack.extend(args),
                _ => {}
            }
        }
        false
    }

    pub fn store(&mut self, array: T, index: T, value: T) -> T {
        let mut base = array;
        while let Node::App(op, args) = &self.nodes[base as usize].0 {
            if op == "store" && args.len() == 3 && args[1] == index {
                base = args[0];
            } else {
                break;
            }
        }
        if let Node::App(op, args) = &self.nodes[value as usize].0 {
            if op == "select" && args.len() == 2 && args[0] == base && args[1] == index {
                return base;
            }
        }
        let sort = self.sort(base);
        self.app("store", &[base, index, value], sort)
    }

    /// The operation at `t` and what it applies to.
    pub fn applied(&self, t: T) -> Option<(&str, &[T])> {
        if let Node::App(op, args) = &self.nodes[t as usize].0 { Some((op, args)) } else { None }
    }

    pub fn is_word(&self, t: T) -> bool {
        matches!(self.sort(t), Sort::Scalar(Scalar::Bv(_)))
    }

    pub fn is_array(&self, t: T) -> bool {
        matches!(self.sort(t), Sort::Array(_))
    }

    /// A map that holds `value` at every key.
    pub fn constant_map(&mut self, value: T) -> T {
        let Sort::Scalar(elem) = self.sort(value) else { unreachable!("nested map") };
        self.add(Node::Constant(value), Sort::Map(elem))
    }

    pub fn put(&mut self, map: T, key: &[T], value: T) -> T {
        let sort = self.sort(map);
        let args: Vec<T> = [map].iter().chain(key).copied().chain([value]).collect();
        self.app("put", &args, sort)
    }

    /// Whether two keys are the same.
    pub fn same(&mut self, a: &[T], b: &[T]) -> T {
        let parts: Vec<T> = a.iter().zip(b).map(|(a, b)| self.eq(*a, *b)).collect();
        self.and(&parts)
    }

    /// Equality of selected positions in `a` and `b` without allocating intermediate key slices.
    pub fn same_at(&mut self, a: &[T], b: &[T], at: &[usize]) -> T {
        let parts: Vec<T> = at.iter().map(|&p| self.eq(a[p], b[p])).collect();
        self.and(&parts)
    }

    pub fn get(&mut self, map: T, key: &[T]) -> T {
        if let Some(&t) = self.found.get(&(map, key.to_vec())) {
            return t;
        }
        let Sort::Map(elem) = self.sort(map) else { unreachable!("a read of something that is not a map") };
        let t = match self.nodes[map as usize].0.clone() {
            Node::Constant(value) => value,
            Node::App(op, args) if op == "put" => {
                let here = self.same(&args[1..args.len() - 1], key);
                let before = self.get(args[0], key);
                self.ite(here, args[args.len() - 1], before)
            }
            Node::App(_, args) => {
                let (yes, no) = (self.get(args[1], key), self.get(args[2], key));
                self.ite(args[0], yes, no)
            }
            _ => {
                let args: Vec<T> = [map].iter().chain(key).copied().collect();
                let t = self.app("get", &args, Sort::Scalar(elem));
                let reads = self.reads.entry(map).or_default();
                if !reads.contains(&t) {
                    reads.push(t);
                }
                t
            }
        };
        self.found.insert((map, key.to_vec()), t);
        t
    }

    /// The unknown maps that some term below `roots` reads, each with the key it reads.
    pub fn keys(&self, roots: &[T]) -> Vec<(T, Vec<T>)> {
        let mut seen = Vec::new();
        let mut found = Vec::new();
        self.keys_into(roots, &mut seen, &mut found);
        found.into_iter().map(|(_, map, key)| (map, key)).collect()
    }

    /// Incremental version of [`Self::keys`]: skips any term already marked in `seen` and keeps
    /// `found` sorted by term ID so repeated calls over growing `roots` walk each node once.
    pub(super) fn keys_into(&self, roots: &[T], seen: &mut Vec<u64>, found: &mut Vec<(T, T, Vec<T>)>) {
        if roots.is_empty() {
            return;
        }
        let max = roots.iter().copied().max().unwrap() as usize;
        let words = (max >> 6) + 1;
        if seen.len() < words {
            seen.resize(words, 0);
        }
        let before = found.len();
        let mut stack = roots.to_vec();
        while let Some(t) = stack.pop() {
            let idx = t as usize;
            let bit = 1u64 << (idx & 63);
            if seen[idx >> 6] & bit != 0 {
                continue;
            }
            seen[idx >> 6] |= bit;
            if let Node::App(op, args) = &self.nodes[idx].0 {
                if op == "get" {
                    found.push((t, args[0], args[1..].to_vec()));
                }
                stack.extend(args);
            }
        }
        if found.len() != before {
            found.sort_unstable();
        }
    }

    /// The constants that `t` depends on, and what a `lambda` in it binds.
    pub fn free(&self, t: T) -> Vec<T> {
        match &self.nodes[t as usize].0 {
            Node::Var(_) => return vec![t],
            Node::Bool(_) | Node::Bv(..) | Node::Int(_) => return Vec::new(),
            _ => {}
        }
        let (mut seen, mut out, mut stack) = (Set::default(), Vec::new(), vec![t]);
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            match &self.nodes[t as usize].0 {
                Node::Var(_) => out.push(t),
                Node::App(_, args) => stack.extend(args),
                Node::Constant(v) => stack.push(*v),
                Node::Lambda(_, body) => stack.push(*body),
                _ => {}
            }
        }
        out.sort_unstable();
        out
    }

    /// Union of [`Self::free`] across `roots` in a single DAG walk.
    pub fn free_all(&self, roots: &[T]) -> Set {
        let mut seen = Set::default();
        let mut out = Set::default();
        let mut stack = roots.to_vec();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            match &self.nodes[t as usize].0 {
                Node::Var(_) => {
                    out.insert(t);
                }
                Node::App(_, args) => stack.extend(args),
                Node::Constant(v) => stack.push(*v),
                Node::Lambda(_, body) => stack.push(*body),
                _ => {}
            }
        }
        out
    }

    /// The small numbers that the program adds to its words.
    pub fn added(&self) -> BTreeSet<u64> {
        let mut out = BTreeSet::new();
        for (node, _) in self.nodes.iter() {
            if let Node::App(op, args) = node {
                if op == "bvadd" {
                    out.extend(args.iter().filter_map(|a| self.as_bv(*a)).filter(|n| (1..256).contains(n)));
                }
            }
        }
        out
    }

    /// Whether the program takes one word of 64 bits from another.
    pub fn subtracts(&self) -> bool {
        let open = |t: &T| self.width(*t) == 64 && self.as_bv(*t).is_none();
        self.nodes.iter().any(|(node, _)| matches!(node, Node::App(op, args) if op == "bvsub" && args.iter().all(open)))
    }

    /// What the program takes remainders by.
    pub fn divisors(&self) -> Vec<T> {
        let mut out: Vec<T> = Vec::new();
        for (node, _) in self.nodes.iter() {
            if let Node::App(op, args) = node {
                if op == "bvurem" && !out.contains(&args[1]) {
                    out.push(args[1]);
                }
            }
        }
        out
    }

    /// Every index that some `select` below `roots` reads.
    pub fn indexes(&self, roots: &[T]) -> Vec<T> {
        if roots.is_empty()
            || (roots.len() == 1
                && matches!(
                    self.nodes[roots[0] as usize].0,
                    Node::Bool(_) | Node::Bv(..) | Node::Int(_) | Node::Var(_)
                ))
        {
            return Vec::new();
        }
        let mut seen = Set::default();
        let mut out = Vec::new();
        let mut stack = roots.to_vec();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            if let Node::App(op, args) = &self.nodes[t as usize].0 {
                if matches!(op.as_str(), "select" | "store") {
                    out.push(args[1]);
                }
                stack.extend(args);
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// What `t` has to be for some comparison below `root` to hold, and the numbers beside that.
    pub fn solutions(&mut self, root: T, t: T) -> Vec<T> {
        let mut sides = Vec::new();
        let (below, _) = self.below(&[root]);
        for at in below {
            if let Node::App(op, args) = &self.nodes[at as usize].0 {
                if let ("=" | "bvult" | "bvule" | "bvslt" | "bvsle", [a, b]) = (op.as_str(), args.as_slice()) {
                    sides.extend([(*a, *b, op == "="), (*b, *a, op == "=")]);
                }
            }
        }
        sides.sort_unstable();
        let mut out = Vec::new();
        for (mut side, mut other, equal) in sides {
            if self.sort(side) != self.sort(t) || !self.reads(side, t) || self.reads(other, t) {
                continue;
            }
            while side != t {
                let Node::App(op, args) = self.nodes[side as usize].0.clone() else { break };
                let [a, b] = args[..] else { break };
                (side, other) = match (op.as_str(), self.reads(a, t), self.reads(b, t)) {
                    ("bvadd", true, false) => (a, self.bin("bvsub", other, b)),
                    ("bvadd", false, true) => (b, self.bin("bvsub", other, a)),
                    ("bvsub", true, false) => (a, self.bin("bvadd", other, b)),
                    ("bvsub", false, true) => (b, self.bin("bvsub", a, other)),
                    _ => break,
                };
            }
            if side == t {
                let one = self.bv(self.width(t), 1);
                out.push(other);
                if !equal {
                    out.extend([self.bin("bvsub", other, one), self.bin("bvadd", other, one)]);
                }
            }
        }
        out.sort_unstable();
        out.dedup();
        out
    }

    /// `t` with each term that `into` lists in place of the one it is listed for.
    pub fn moved(&mut self, t: T, into: &mut HashMap<T, T>) -> T {
        if let Some(&known) = into.get(&t) {
            return known;
        }
        // The parts of a term are older than it is.
        let mut all: Vec<T> = self.below(&[t]).0.into_iter().filter(|t| !into.contains_key(t)).collect();
        all.sort_unstable();
        for t in all {
            let out = match self.nodes[t as usize].0.clone() {
                Node::Bool(_) | Node::Bv(..) | Node::Int(_) | Node::Var(_) => t,
                Node::Constant(v) if self.is_array(t) => self.constant_array(into[&v]),
                Node::Constant(v) => self.constant_map(into[&v]),
                Node::Lambda(bound, body) => self.lambda(bound, into[&body]),
                Node::App(op, args) => {
                    let args: Vec<T> = args.iter().map(|a| into[a]).collect();
                    self.again(t, &op, &args)
                }
            };
            into.insert(t, out);
        }
        into[&t]
    }

    /// Top-down substitution `var -> val` with short-circuiting on `ite`, `and`, `or`, and literal `select(store(..))`.
    pub fn specialize(&mut self, root: T, var: T, val: T) -> T {
        let mut memo = HashMap::new();
        memo.insert(var, val);
        self.specialize_in(root, var, &mut memo)
    }

    fn specialize_in(&mut self, t: T, var: T, memo: &mut HashMap<T, T>) -> T {
        if let Some(&known) = memo.get(&t) {
            return known;
        }
        let node = self.nodes[t as usize].0.clone();
        let out = match node {
            Node::Bool(_) | Node::Bv(..) | Node::Int(_) | Node::Var(_) => t,
            Node::Constant(v) => {
                let v2 = self.specialize_in(v, var, memo);
                if self.is_array(t) { self.constant_array(v2) } else { self.constant_map(v2) }
            }
            Node::Lambda(bound, body) => {
                if bound == var {
                    t
                } else {
                    let body2 = self.specialize_in(body, var, memo);
                    self.lambda(bound, body2)
                }
            }
            Node::App(op, args) => match (op.as_str(), args.as_slice()) {
                ("ite", [c, a, b]) => {
                    let c2 = self.specialize_in(*c, var, memo);
                    match self.as_bool(c2) {
                        Some(true) => self.specialize_in(*a, var, memo),
                        Some(false) => self.specialize_in(*b, var, memo),
                        None => {
                            let a2 = self.specialize_in(*a, var, memo);
                            let b2 = self.specialize_in(*b, var, memo);
                            self.ite(c2, a2, b2)
                        }
                    }
                }
                ("and", parts) => {
                    let mut out = Vec::with_capacity(parts.len());
                    for &p in parts {
                        let p2 = self.specialize_in(p, var, memo);
                        if self.as_bool(p2) == Some(false) {
                            memo.insert(t, p2);
                            return p2;
                        }
                        if self.as_bool(p2) != Some(true) {
                            out.push(p2);
                        }
                    }
                    self.and(&out)
                }
                ("or", parts) => {
                    let mut out = Vec::with_capacity(parts.len());
                    for &p in parts {
                        let p2 = self.specialize_in(p, var, memo);
                        if self.as_bool(p2) == Some(true) {
                            memo.insert(t, p2);
                            return p2;
                        }
                        if self.as_bool(p2) != Some(false) {
                            out.push(p2);
                        }
                    }
                    self.or(&out)
                }
                ("select", [arr, idx]) => {
                    let idx2 = self.specialize_in(*idx, var, memo);
                    if self.as_bv(idx2).is_some() {
                        let mut cur = *arr;
                        loop {
                            let cur_node = self.nodes[cur as usize].0.clone();
                            match cur_node {
                                Node::Constant(v) => {
                                    let v2 = self.specialize_in(v, var, memo);
                                    memo.insert(t, v2);
                                    return v2;
                                }
                                Node::App(sop, sargs) if sop == "store" && sargs.len() == 3 => {
                                    let k2 = self.specialize_in(sargs[1], var, memo);
                                    if k2 == idx2 {
                                        let v2 = self.specialize_in(sargs[2], var, memo);
                                        memo.insert(t, v2);
                                        return v2;
                                    }
                                    if self.as_bv(k2).is_some() {
                                        cur = sargs[0];
                                        continue;
                                    }
                                    break;
                                }
                                _ => break,
                            }
                        }
                        let arr2 = self.specialize_in(cur, var, memo);
                        self.select(arr2, idx2)
                    } else {
                        let arr2 = self.specialize_in(*arr, var, memo);
                        self.select(arr2, idx2)
                    }
                }
                _ => {
                    let new_args: Vec<T> = args.iter().map(|&a| self.specialize_in(a, var, memo)).collect();
                    self.again(t, &op, &new_args)
                }
            },
        };
        memo.insert(t, out);
        out
    }

    /// The operation of `t` on other arguments.
    fn again(&mut self, t: T, op: &str, args: &[T]) -> T {
        match (op, args) {
            ("not", [a]) => self.not(*a),
            ("and", _) => self.and(args),
            ("or", _) => self.or(args),
            ("ite", [c, a, b]) => self.ite(*c, *a, *b),
            ("=", [a, b]) => self.eq(*a, *b),
            ("bvult" | "bvule" | "bvslt" | "bvsle", [a, b]) => self.cmp(op, *a, *b),
            ("select", [a, k]) => self.select(*a, *k),
            ("store", [a, k, v]) => self.store(*a, *k, *v),
            ("get", [map, key @ ..]) => self.get(*map, key),
            ("put", [map, key @ .., v]) => self.put(*map, key, *v),
            (name, [a, b]) if name.starts_with("bv") => self.bin(op, *a, *b),
            _ => {
                let sort = self.sort(t);
                self.app(op, args, sort)
            }
        }
    }

    /// Whether `t` is `of` or below it.
    pub fn reads(&self, of: T, target: T) -> bool {
        if of == target {
            return true;
        }
        if of < target {
            return false;
        }
        let mut seen = Set::default();
        let mut stack = vec![of];
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            match &self.nodes[t as usize].0 {
                Node::App(_, args) => {
                    for &a in args {
                        if a == target {
                            return true;
                        }
                        if a > target {
                            stack.push(a);
                        }
                    }
                }
                Node::Constant(v) | Node::Lambda(_, v) => {
                    if *v == target {
                        return true;
                    }
                    if *v > target {
                        stack.push(*v);
                    }
                }
                _ => {}
            }
        }
        false
    }

    /// Every term below `roots`, and those that a lambda binds.
    fn below(&self, roots: &[T]) -> (Set, Set) {
        let (mut seen, mut bound) = (Set::default(), HashSet::default());
        let mut stack = roots.to_vec();
        while let Some(t) = stack.pop() {
            if !seen.insert(t) {
                continue;
            }
            match &self.nodes[t as usize].0 {
                Node::App(_, args) => stack.extend(args),
                Node::Constant(v) => stack.push(*v),
                Node::Lambda(b, body) => {
                    bound.insert(*b);
                    stack.push(*body);
                }
                _ => {}
            }
        }
        (seen, bound)
    }

    /// Non-constant Boolean `ite` guards reachable from `roots` without lambda-bound variables,
    /// ordered by total branch term size descending.
    pub fn ite_guards(&self, roots: &[T]) -> Vec<(T, usize)> {
        let (seen, bound) = self.below(roots);
        let mut scores: HashMap<T, usize> = HashMap::new();
        for t in seen {
            if let Node::App(op, args) = &self.nodes[t as usize].0 {
                if op == "ite" && args.len() == 3 {
                    let [c, a, b] = [args[0], args[1], args[2]];
                    if self.as_bool(c).is_none() && !self.below(&[c]).0.iter().any(|x| bound.contains(x)) {
                        *scores.entry(c).or_default() += self.size(a) + self.size(b);
                    }
                }
            }
        }
        let mut out: Vec<(T, usize)> = scores.into_iter().collect();
        out.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        out
    }

    /// For each of `words`, the literals that some term below `roots` says it equals, the numbers on
    /// either side of each bound that one compares it with, and how many such terms there are: what
    /// decides the branches that a step takes on it.
    pub fn compared(&self, roots: &[T], words: &[T]) -> Vec<(BTreeSet<u64>, BTreeSet<u64>, usize)> {
        let at: HashMap<T, usize> = words.iter().enumerate().map(|(k, w)| (*w, k)).collect();
        let mut out = vec![(BTreeSet::new(), BTreeSet::new(), 0); words.len()];
        let (seen, _) = self.below(roots);
        for t in seen {
            let Node::App(op, args) = &self.nodes[t as usize].0 else { continue };
            let [a, b] = args[..] else { continue };
            let order = matches!(op.as_str(), "bvult" | "bvule");
            if op != "=" && !order {
                continue;
            }
            for (word, other) in [(a, b), (b, a)] {
                let (Some(k), Some(v)) = (at.get(&word), self.as_bv(other)) else { continue };
                if order {
                    // x < v and v <= x part at v; x <= v and v < x at v + 1.
                    let cut = if (op == "bvult") == (word == a) { Some(v) } else { v.checked_add(1).filter(|c| *c <= mask(self.width(word))) };
                    if let Some(cut) = cut {
                        out[*k].1.extend(cut.checked_sub(1).into_iter().chain([cut]));
                    }
                } else {
                    out[*k].0.insert(v);
                }
                out[*k].2 += 1;
            }
        }
        out
    }

    /// What some term below `roots` compares with a value of its own, and that is made of `fixed` alone.
    pub fn limits(&self, roots: &[T], fixed: &[T]) -> Vec<T> {
        let (seen, _) = self.below(roots);
        let mut out = BTreeSet::new();
        for t in seen {
            let Node::App(op, args) = &self.nodes[t as usize].0 else { continue };
            if matches!(op.as_str(), "bvult" | "bvule" | "=") {
                let made = |t: &&T| matches!(self.nodes[**t as usize].0, Node::App(..)) && self.is_word(**t) && self.constants(&[**t]).iter().all(|c| fixed.contains(c));
                out.extend(args.iter().filter(made));
            }
        }
        out.into_iter().filter(|t| self.as_bv(*t).is_none()).collect()
    }

    /// The unconstrained constants below `roots`.
    pub fn constants(&self, roots: &[T]) -> Vec<T> {
        let (seen, bound) = self.below(roots);
        let mut out: Vec<T> = seen.into_iter().filter(|t| matches!(self.nodes[*t as usize].0, Node::Var(_)) && !bound.contains(t)).collect();
        out.sort_unstable();
        out
    }

    pub fn map_key_sorts(&self, roots: &[T], target: T) -> Option<Vec<Scalar>> {
        let refers_to = |m: T| -> bool {
            let mut stack = vec![m];
            let mut seen = Set::default();
            while let Some(cur) = stack.pop() {
                if cur == target {
                    return true;
                }
                if !seen.insert(cur) {
                    continue;
                }
                if let Node::App(op, args) = &self.nodes[cur as usize].0 {
                    if op == "put" && !args.is_empty() {
                        stack.push(args[0]);
                    } else if op == "ite" && args.len() == 3 {
                        stack.push(args[1]);
                        stack.push(args[2]);
                    }
                }
            }
            false
        };
        let (seen, _) = self.below(roots);
        for t in seen {
            if let Node::App(op, args) = &self.nodes[t as usize].0 {
                let key_slice = if op == "get" && args.len() >= 2 {
                    &args[1..]
                } else if op == "put" && args.len() >= 3 {
                    &args[1..args.len() - 1]
                } else {
                    continue;
                };
                if refers_to(args[0]) {
                    let sorts: Option<Vec<Scalar>> = key_slice
                        .iter()
                        .map(|&a| match self.sort(a) {
                            Sort::Scalar(s) => Some(s),
                            _ => None,
                        })
                        .collect();
                    if sorts.is_some() {
                        return sorts;
                    }
                }
            }
        }
        None
    }

    /// The keys at which some map below `roots` is written.
    pub fn written(&self, roots: &[T]) -> Vec<&[T]> {
        let (seen, _) = self.below(roots);
        let mut at: Vec<T> = seen.into_iter().collect();
        at.sort_unstable();
        let key = |t: T| if let Node::App(op, args) = &self.nodes[t as usize].0 { (op == "put").then(|| &args[1..args.len() - 1]) } else { None };
        at.into_iter().filter_map(key).collect()
    }

    /// The numbers below `roots`, each with its width.
    pub fn numbers(&self, roots: &[T]) -> BTreeSet<(u32, u64)> {
        let (seen, _) = self.below(roots);
        let number = |t: T| if let Node::Bv(w, v) = self.nodes[t as usize].0 { Some((w, v)) } else { None };
        seen.into_iter().filter_map(number).collect()
    }

    pub fn inline(&self, t: T) -> String {
        match &self.nodes[t as usize].0 {
            Node::App(op, raw) => {
                let args: Vec<String> = raw.iter().map(|&a| self.inline(a)).collect();
                self.op_text(op, raw, self.sort(t)).map_or_else(|| args[0].clone(), |op| format!("({op} {})", args.join(" ")))
            }
            Node::Constant(v) => format!("((as const {}) {})", self.sort_text(self.sort(t)), self.inline(*v)),
            Node::Lambda(bound, body) => {
                format!("(lambda (({} {})) {})", self.inline(*bound), self.sort_text(self.sort(*bound)), self.inline(*body))
            }
            _ => self.text(t),
        }
    }

    /// How a script refers to `t` once `declare` has introduced it.
    pub fn text(&self, t: T) -> String {
        let mut out = String::new();
        self.write(t, &mut out);
        out
    }

    /// Adds [`Terms::text`] to `out`.
    fn write(&self, t: T, out: &mut String) {
        match &self.nodes[t as usize].0 {
            Node::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Node::Bv(w, v) if self.short => write!(out, "(_ bv{} {})", shortened(*w, *v), shorter(*w)).unwrap(),
            Node::Bv(w, v) => write!(out, "(_ bv{v} {w})").unwrap(),
            Node::Int(v) if *v < 0 => write!(out, "(- {})", v.unsigned_abs()).unwrap(),
            Node::Int(v) => write!(out, "{v}").unwrap(),
            Node::Var(name) => out.push_str(name),
            _ => write!(out, "t{t}").unwrap(),
        }
    }

    /// Declarations for `t` and everything below it that `declared` lacks.
    pub fn declare(&self, t: T, declared: &mut Set, out: &mut String) {
        let mut stack = vec![(t, false)];
        while let Some((t, ready)) = stack.pop() {
            if !ready && declared.contains(&t) {
                continue;
            }
            let (node, sort) = &self.nodes[t as usize];
            let free: Vec<T>;
            let below: &[T] = match node {
                Node::App(op, args) if op == "get" => &args[1..],
                Node::App(_, args) => args,
                Node::Constant(v) => std::slice::from_ref(v),
                Node::Lambda(bound, body) => {
                    let mut all = Set::default();
                    self.variables(*body, &mut all);
                    all.remove(bound);
                    let mut sorted: Vec<T> = all.into_iter().collect();
                    sorted.sort_unstable();
                    free = sorted;
                    &free
                }
                _ => &[],
            };
            if !ready && !below.is_empty() {
                stack.push((t, true));
                stack.extend(below.iter().filter(|b| !declared.contains(b)).map(|b| (*b, false)));
                continue;
            }
            if !declared.insert(t) {
                continue;
            }
            match node {
                Node::App(op, args) if op == "get" => {
                    writeln!(out, "(declare-const t{t} {})", self.sort_text(*sort)).unwrap();
                    for other in self.reads[&args[0]].iter().filter(|o| **o != t && declared.contains(o)) {
                        self.congruent(t, *other, out);
                    }
                }
                Node::Var(name) => writeln!(out, "(declare-const {name} {})", self.sort_text(*sort)).unwrap(),
                Node::App(op, args) => {
                    write!(out, "(define-fun t{t} () {} ", self.sort_text(*sort)).unwrap();
                    if let Some(op) = self.op_text(op, args, *sort) {
                        out.push('(');
                        out.push_str(&op);
                        for a in args {
                            out.push(' ');
                            self.write(*a, out);
                        }
                        out.push(')');
                    } else {
                        self.write(args[0], out);
                    }
                    out.push_str(")\n");
                }
                Node::Constant(_) | Node::Lambda(..) => {
                    writeln!(out, "(define-fun t{t} () {} {})", self.sort_text(*sort), self.inline(t)).unwrap();
                }
                Node::Bool(_) | Node::Bv(..) | Node::Int(_) => {}
            }
        }
    }

    /// Two reads of one map agree wherever their keys do.
    fn congruent(&self, a: T, b: T, out: &mut String) {
        let (Node::App(_, x), Node::App(_, y)) = (&self.nodes[a as usize].0, &self.nodes[b as usize].0) else { return };
        let mut apart = Vec::new();
        for (x, y) in x[1..].iter().zip(&y[1..]).filter(|(x, y)| x != y) {
            if self.as_bv(*x).is_some() && self.as_bv(*y).is_some() || self.as_bool(*x).is_some() && self.as_bool(*y).is_some() {
                return;
            }
            apart.push(format!("(not (= {} {}))", self.text(*x), self.text(*y)));
        }
        writeln!(out, "(assert (or false {} (= {} {})))", apart.join(" "), self.text(a), self.text(b)).unwrap();
    }

    pub(super) fn variables(&self, t: T, out: &mut Set) {
        match &self.nodes[t as usize].0 {
            Node::Var(_) => {
                out.insert(t);
            }
            Node::App(_, args) => args.iter().for_each(|&a| self.variables(a, out)),
            Node::Constant(v) => self.variables(*v, out),
            Node::Lambda(bound, body) => {
                let mut inner = Set::default();
                self.variables(*body, &mut inner);
                inner.remove(bound);
                out.extend(inner);
            }
            _ => {}
        }
    }
}

fn fold(op: &str, w: u32, x: u64, y: u64) -> Option<u64> {
    let (p, q) = (signed(w, x), signed(w, y));
    Some(match op {
        "bvadd" => x.wrapping_add(y),
        "bvsub" => x.wrapping_sub(y),
        "bvmul" => x.wrapping_mul(y),
        "bvand" => x & y,
        "bvor" => x | y,
        "bvxor" => x ^ y,
        "bvudiv" if y != 0 => x / y,
        "bvurem" if y != 0 => x % y,
        "bvsdiv" if q != 0 => p.wrapping_div(q) as u64,
        "bvsrem" if q != 0 => p.wrapping_rem(q) as u64,
        "bvshl" => if y >= u64::from(w) { 0 } else { x << y },
        "bvlshr" => if y >= u64::from(w) { 0 } else { x >> y },
        "bvashr" => (p >> y.min(63)) as u64,
        _ => return None,
    })
}

/// A concrete value, for simulation.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Value {
    Word(u64),
    Int(i128),
    Words(Arc<BTreeMap<u64, u64>>, u64),
    Table(Arc<BTreeMap<Vec<u64>, u64>>, u64),
}

impl Value {
    /// A constant of `sort` that is zero throughout.
    pub fn zero(sort: Sort) -> Self {
        match sort {
            Sort::Scalar(Scalar::Int) => Self::Int(0),
            Sort::Scalar(_) => Self::Word(0),
            Sort::Array(_) => Self::Words(Arc::default(), 0),
            Sort::Map(_) => Self::Table(Arc::default(), 0),
        }
    }

    pub fn word(&self) -> u64 {
        match self {
            Value::Word(w) => *w,
            Value::Int(v) => *v as u64,
            Value::Words(..) | Value::Table(..) => 0,
        }
    }

    pub fn int(&self) -> i128 {
        match self {
            Value::Int(v) => *v,
            Value::Word(w) => i128::from(*w),
            Value::Words(..) | Value::Table(..) => 0,
        }
    }
}

/// Hashes a term by its number: simulation looks terms up more than it does anything else.
#[derive(Clone, Default)]
pub struct ByNumber(u64);

impl std::hash::Hasher for ByNumber {
    fn finish(&self) -> u64 {
        self.0
    }

    fn write(&mut self, bytes: &[u8]) {
        for eight in bytes.chunks(8) {
            let mut word = [0; 8];
            word[..eight.len()].copy_from_slice(eight);
            self.write_u64(u64::from_le_bytes(word));
        }
    }

    fn write_u32(&mut self, n: u32) {
        self.write_u64(u64::from(n));
    }

    fn write_u64(&mut self, n: u64) {
        self.0 = (self.0 ^ n).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(23);
    }
}

/// Hashes what the prover makes itself, which nobody chooses in order to collide.
pub type Numbered = std::hash::BuildHasherDefault<ByNumber>;
/// Terms, in no order.
pub type Set = HashSet<T, Numbered>;
/// Something for each of some terms.
pub type Map<V> = HashMap<T, V, Numbered>;
pub type Env = Map<Value>;

/// What an evaluation knows of each term.
pub trait Known {
    fn get(&self, t: T) -> Option<Value>;
    fn word(&self, t: T) -> Option<u64>;
    fn put(&mut self, t: T, v: Value);
    fn put_word(&mut self, t: T, word: u64) {
        self.put(t, Value::Word(word));
    }
}

impl Known for Env {
    fn get(&self, t: T) -> Option<Value> {
        HashMap::get(self, &t).cloned()
    }

    fn word(&self, t: T) -> Option<u64> {
        HashMap::get(self, &t).map(Value::word)
    }

    fn put(&mut self, t: T, v: Value) {
        self.insert(t, v);
    }
}

/// Values by term number, for many evaluations in a row.
pub struct Memo {
    /// A word, or where in `large` the value is. Each stands only if its stamp is of this round.
    values: Vec<(u64, u32)>,
    large: Vec<Value>,
    /// Even: the stamp of a word. That of a large value is one more.
    round: u32,
    set: Vec<T>,
    done: u64,
}

impl Memo {
    pub fn new(terms: usize) -> Self {
        Memo { values: vec![(0, 0); terms], large: Vec::new(), round: 2, set: Vec::new(), done: 0 }
    }

    pub fn clear(&mut self) {
        self.set.clear();
        self.large.clear();
        self.round = self.round.checked_add(2).unwrap_or_else(|| {
            self.values.fill((0, 0));
            2
        });
    }

    pub fn mark(&self) -> usize {
        self.set.len()
    }

    /// Forgets what came after `mark`.
    pub fn back(&mut self, mark: usize) {
        for t in self.set.drain(mark..) {
            self.values[t as usize].1 = 0;
        }
    }

    /// The values found since the last call.
    pub fn work(&mut self) -> u64 {
        std::mem::take(&mut self.done)
    }
}

impl Known for Memo {
    fn get(&self, t: T) -> Option<Value> {
        let (word, stamp) = self.values[t as usize];
        if stamp == self.round {
            Some(Value::Word(word))
        } else {
            (stamp == self.round + 1).then(|| self.large[word as usize].clone())
        }
    }

    fn word(&self, t: T) -> Option<u64> {
        let (word, stamp) = self.values[t as usize];
        if stamp == self.round { Some(word) } else { (stamp == self.round + 1).then_some(0) }
    }

    fn put(&mut self, t: T, v: Value) {
        if let Value::Word(word) = v {
            return self.put_word(t, word);
        }
        self.done += 1;
        self.large.push(v);
        self.values[t as usize] = (self.large.len() as u64 - 1, self.round + 1);
        self.set.push(t);
    }

    fn put_word(&mut self, t: T, word: u64) {
        self.done += 1;
        self.values[t as usize] = (word, self.round);
        self.set.push(t);
    }
}

const SAMPLED_INDEXES: u64 = 64;

/// What the terms of a copy are called where [`Terms::absorb`] put them.
pub struct Renamed {
    /// Those before this one have the same name in both.
    from: usize,
    to: Vec<T>,
}

impl Renamed {
    pub fn of(&self, t: T) -> T {
        (t as usize).checked_sub(self.from).map_or(t, |at| self.to[at])
    }
}

impl Terms {
    /// Lets the copies made from now on share all terms that there are.
    pub fn settle(&mut self) {
        let Self { nodes, plain, parts, known, earlier, found, picked, names: _, short: _, reads: _ } = self;
        nodes.settle();
        plain.settle();
        parts.settle();
        known.settle();
        earlier.settle();
        found.settle();
        picked.settle();
    }

    /// Frees terms that nobody needs any more, without waiting for it where there are many. The terms that they were
    /// copied from can [`Self::settle`] at once.
    pub fn discard(mut done: Vec<Terms>) {
        for terms in &mut done {
            let Self { nodes, plain, parts, known, earlier, found, picked, names: _, short: _, reads: _ } = terms;
            nodes.part();
            plain.part();
            parts.part();
            known.part();
            earlier.part();
            found.part();
            picked.part();
        }
        if done.iter().map(Terms::len).sum::<usize>() > MANY {
            // Where no thread can be had, they are freed here.
            drop(std::thread::Builder::new().spawn(move || drop(done)));
        }
    }

    /// Adds the terms that `copy` made since it was made of these, when there were `from` of them, in the order in
    /// which it made them. A constant that it made up becomes another one here.
    pub fn absorb(&mut self, copy: &Terms, from: usize) -> Renamed {
        let first_name = copy.names.partition_point(|(t, _)| (*t as usize) < from);
        let mut names = copy.names[first_name..].iter();
        let mut now = Renamed { from, to: Vec::with_capacity(copy.len() - from) };
        let mut args_buf = Vec::new();
        for t in from..copy.len() {
            let (node, sort) = &copy.nodes[t];
            let here = match node {
                Node::Var(_) => {
                    let (_, name) = names.next().expect("each constant has a name");
                    self.fresh(name, *sort)
                }
                Node::Bool(_) | Node::Bv(..) | Node::Int(_) => self.add(node.clone(), *sort),
                Node::Constant(value) => self.add(Node::Constant(now.of(*value)), *sort),
                Node::Lambda(bound, body) => self.add(Node::Lambda(now.of(*bound), now.of(*body)), *sort),
                Node::App(op, args) => {
                    args_buf.clear();
                    args_buf.extend(args.iter().map(|a| now.of(*a)));
                    if matches!(op.as_str(), "and" | "or" | "=") {
                        args_buf.sort_unstable();
                    }
                    let before_app = self.nodes.len();
                    let here = self.app(op, &args_buf, *sort);
                    if op == "get" {
                        let reads = self.reads.entry(args_buf[0]).or_default();
                        if (here as usize) >= before_app || !reads.contains(&here) {
                            reads.push(here);
                        }
                    }
                    here
                }
            };
            now.to.push(here);
        }
        for ((array, index), value) in copy.picked.news() {
            self.picked.insert((now.of(*array), now.of(*index)), now.of(*value));
        }
        for ((map, key), value) in copy.found.news() {
            self.found.insert((now.of(*map), key.iter().map(|t| now.of(*t)).collect()), now.of(*value));
        }
        now
    }

    /// What [`Self::select`] found that `array` reads at `index`.
    fn expanded(&self, array: T, index: T) -> T {
        *self.picked.get(&(array, index)).expect("a read that was expanded")
    }

    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// Those of `declared` that a model gives one word each.
    pub fn leaves(&self, declared: &Set) -> Vec<T> {
        let free = |t: &T| match &self.nodes[*t as usize].0 {
            Node::Var(_) => matches!(self.sort(*t), Sort::Scalar(Scalar::Bool | Scalar::Bv(_))),
            Node::App(op, _) => op == "get",
            _ => false,
        };
        let mut out: Vec<T> = declared.iter().copied().filter(free).collect();
        out.sort_unstable();
        out
    }

    /// A state in which the [`Self::leaves`] have these values, and each map holds what was read of it.
    pub fn environment(&self, leaves: &[(T, u64)]) -> Env {
        let mut env: Env = leaves.iter().map(|(t, v)| (*t, Value::Word(*v))).collect();
        let mut scratch = env.clone();
        let mut tables: BTreeMap<T, BTreeMap<Vec<u64>, u64>> = BTreeMap::new();
        for (t, v) in leaves {
            if let Node::App(op, args) = &self.nodes[*t as usize].0 {
                if op == "get" {
                    let key = args[1..].iter().map(|a| self.value(*a, &mut scratch, &mut |_| Value::Word(0)).word()).collect();
                    tables.entry(args[0]).or_default().insert(key, *v);
                }
            }
        }
        env.extend(tables.into_iter().map(|(map, rows)| (map, Value::Table(Arc::new(rows), 0))));
        env
    }

    /// How many terms `t` is made of.
    pub fn size(&self, t: T) -> usize {
        self.below(&[t]).0.len()
    }

    /// The value of `t` where `known` gives each constant. `pick` chooses a constant it lacks.
    pub fn value<K: Known>(&self, t: T, known: &mut K, pick: &mut dyn FnMut(Sort) -> Value) -> Value {
        if let Some(v) = known.get(t) {
            return v;
        }
        if !matches!(self.plain[t as usize], Plain::Other) {
            return Value::Word(self.word(t, known, pick));
        }
        let (node, sort) = &self.nodes[t as usize];
        let v = match node {
            Node::Bool(_) | Node::Bv(..) => unreachable!("a plain word"),
            Node::Int(n) => Value::Int(*n),
            Node::Var(_) => pick(*sort),
            Node::Constant(v) => {
                let v = self.value(*v, known, pick).word();
                if matches!(sort, Sort::Map(_)) { Value::Table(Arc::default(), v) } else { Value::Words(Arc::default(), v) }
            }
            Node::Lambda(bound, body) => {
                let mut free = Set::default();
                self.variables(*body, &mut free);
                let base: Env =
                    free.iter().filter_map(|v| known.get(*v).map(|value| (*v, value))).collect();
                let words = (0..SAMPLED_INDEXES).map(|k| {
                    let mut here = base.clone();
                    here.insert(*bound, Value::Word(k));
                    (k, self.value(*body, &mut here, pick).word())
                });
                Value::Words(Arc::new(words.collect()), 0)
            }
            Node::App(op, args) => self.apply(op, args, *sort, known, pick),
        };
        known.put(t, v.clone());
        v
    }

    /// [`Terms::value`] of a term that is a word or a truth value.
    pub fn word<K: Known>(&self, t: T, known: &mut K, pick: &mut dyn FnMut(Sort) -> Value) -> u64 {
        if let Some(v) = known.word(t) {
            return v;
        }
        let v = match self.plain[t as usize] {
            Plain::Other => return self.value(t, known, pick).word(),
            Plain::Word(v) => v,
            Plain::And(from, many) => u64::from(!self.any(from, many, 0, known, pick)),
            Plain::Or(from, many) => u64::from(self.any(from, many, 1, known, pick)),
            Plain::Not(a) => 1 - self.word(a, known, pick),
            Plain::Ite(c, a, b) => {
                let taken = if self.word(c, known, pick) == 1 { a } else { b };
                self.word(taken, known, pick)
            }
            Plain::Eq(a, b) => u64::from(self.word(a, known, pick) == self.word(b, known, pick)),
            Plain::Less(a, b) => u64::from(self.word(a, known, pick) < self.word(b, known, pick)),
            Plain::AtMost(a, b) => u64::from(self.word(a, known, pick) <= self.word(b, known, pick)),
            Plain::SignedLess(a, b, w) => {
                let (a, b) = (self.word(a, known, pick), self.word(b, known, pick));
                u64::from(signed(w.into(), a) < signed(w.into(), b))
            }
            Plain::SignedAtMost(a, b, w) => {
                let (a, b) = (self.word(a, known, pick), self.word(b, known, pick));
                u64::from(signed(w.into(), a) <= signed(w.into(), b))
            }
            Plain::Add(a, b, out) => self.word(a, known, pick).wrapping_add(self.word(b, known, pick)) & mask(out.into()),
            Plain::Low(a, out) => self.word(a, known, pick) & mask(out.into()),
            Plain::Signed(a, w, out) => signed(w.into(), self.word(a, known, pick)) as u64 & mask(out.into()),
        };
        known.put_word(t, v);
        v
    }

    /// Whether one of these arguments is `stop`. Those after it are not looked at.
    fn any<K: Known>(&self, from: u32, many: u32, stop: u64, known: &mut K, pick: &mut dyn FnMut(Sort) -> Value) -> bool {
        self.parts.slice(from as usize, many as usize).iter().any(|&a| self.word(a, known, pick) == stop)
    }

    fn apply<K: Known>(
        &self,
        op: &str,
        args: &[T],
        sort: Sort,
        known: &mut K,
        pick: &mut dyn FnMut(Sort) -> Value,
    ) -> Value {
        if op == "ite" {
            let taken = if self.word(args[0], known, pick) == 1 { args[1] } else { args[2] };
            return self.value(taken, known, pick);
        }
        // Nearly every operator has few arguments, and this runs millions of times.
        let mut few = [Value::Word(0), Value::Word(0), Value::Word(0)];
        let many: Vec<Value>;
        let vals: &[Value] = if let Some(few) = few.get_mut(..args.len()) {
            few.iter_mut().zip(args).for_each(|(v, &a)| *v = self.value(a, known, pick));
            few
        } else {
            many = args.iter().map(|&a| self.value(a, known, pick)).collect();
            &many
        };
        if op == "=" {
            return Value::Word(u64::from(vals[0] == vals[1]));
        }
        match (op, vals) {
            ("bv2int", [a]) => return Value::Int(i128::from(a.word())),
            ("-", [a]) if sort == INT => return Value::Int(a.int().wrapping_neg()),
            ("+", [a, b]) if sort == INT => return Value::Int(a.int().wrapping_add(b.int())),
            ("-", [a, b]) if sort == INT => return Value::Int(a.int().wrapping_sub(b.int())),
            ("*", [a, b]) if sort == INT => return Value::Int(a.int().wrapping_mul(b.int())),
            ("div", [a, b]) if sort == INT => {
                let (x, y) = (a.int(), b.int());
                return Value::Int(if y == 0 { 0 } else { x.div_euclid(y) });
            }
            ("mod", [a, b]) if sort == INT => {
                let (x, y) = (a.int(), b.int());
                return Value::Int(if y == 0 { 0 } else { x.rem_euclid(y) });
            }
            ("<", [a, b]) if matches!(self.sort(args[0]), Sort::Scalar(Scalar::Int)) => return Value::Word(u64::from(a.int() < b.int())),
            ("<=", [a, b]) if matches!(self.sort(args[0]), Sort::Scalar(Scalar::Int)) => return Value::Word(u64::from(a.int() <= b.int())),
            (">", [a, b]) if matches!(self.sort(args[0]), Sort::Scalar(Scalar::Int)) => return Value::Word(u64::from(a.int() > b.int())),
            (">=", [a, b]) if matches!(self.sort(args[0]), Sort::Scalar(Scalar::Int)) => return Value::Word(u64::from(a.int() >= b.int())),
            ("get", [Value::Table(rows, rest), key @ ..]) => {
                let key: Vec<u64> = key.iter().map(Value::word).collect();
                return Value::Word(rows.get(&key).copied().unwrap_or(*rest));
            }
            ("put", [Value::Table(rows, rest), key @ .., v]) => {
                let mut rows = rows.clone();
                let all = Arc::make_mut(&mut rows);
                let key = key.iter().map(Value::word).collect();
                if v.word() == *rest {
                    all.remove(&key);
                } else {
                    all.insert(key, v.word());
                }
                return Value::Table(rows, *rest);
            }
            ("select", [Value::Words(words, rest), at]) => {
                return Value::Word(words.get(&at.word()).copied().unwrap_or(*rest));
            }
            ("store", [Value::Words(words, rest), at, v]) => {
                let mut words = words.clone();
                Arc::make_mut(&mut words).insert(at.word(), v.word());
                return Value::Words(words, *rest);
            }
            _ => {}
        }
        let x = vals[0].word();
        let w = match self.sort(args[0]) {
            Sort::Scalar(Scalar::Bv(w)) => w,
            _ => 1,
        };
        let out = match sort {
            Sort::Scalar(Scalar::Bv(out)) => mask(out),
            _ => 1,
        };
        let v = fold(op, w, x, vals[1].word()).unwrap_or(if op == "bvudiv" { u64::MAX } else { x });
        Value::Word(v & out)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Dice(u64);

    impl Dice {
        fn roll(&mut self, sides: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % sides
        }
    }

    /// Builds a term over `leaves`, and draws the same numbers whatever they are.
    fn build(terms: &mut Terms, leaves: &[T], dice: &mut Dice, depth: u32) -> T {
        if depth == 0 {
            return leaves[dice.roll(leaves.len() as u64) as usize];
        }
        let a = build(terms, leaves, dice, depth - 1);
        let b = build(terms, leaves, dice, depth - 1);
        let what = dice.roll(8);
        let op = ["bvadd", "bvsub", "bvmul", "bvand", "bvor", "bvxor", "bvshl", "bvlshr"][dice.roll(8) as usize];
        let by = ["bvult", "bvule", "bvslt", "bvsle"][dice.roll(4) as usize];
        if what < 4 {
            return terms.bin(op, a, b);
        }
        let (less, same) = (terms.cmp(by, a, b), terms.eq(a, b));
        let holds = match what {
            4 => less,
            5 => terms.and(&[less, same]),
            6 => terms.or(&[less, same]),
            _ => terms.not(same),
        };
        terms.ite(holds, a, b)
    }

    /// What [`Terms::decided_by`] says of a comparison of a word with a number is what every value
    /// of the word where the facts hold says of it: each comparison and its negation, of a 4-bit
    /// word, as a fact and as the condition decided, and a fact that the word is none of two values.
    #[test]
    fn a_decided_branch_is_decided_for_every_value_where_the_facts_hold() {
        let mut terms = Terms::default();
        let x = terms.fresh("x", Sort::Scalar(Scalar::Bv(4)));
        let y = terms.fresh("y", Sort::Scalar(Scalar::Bv(4)));
        let mut all: Vec<(T, u64, u8, bool)> = Vec::new();
        for c in 0..16u64 {
            let k = terms.bv(4, c);
            let made = [terms.cmp("bvult", x, k), terms.cmp("bvule", x, k), terms.cmp("bvult", k, x), terms.cmp("bvule", k, x), terms.eq(x, k)];
            for (kind, t) in made.into_iter().enumerate() {
                all.push((t, c, kind as u8, false));
                let no = terms.not(t);
                all.push((no, c, kind as u8, true));
            }
        }
        let holds = |v: u64, c: u64, kind: u8, no: bool| {
            let plain = match kind {
                0 => v < c,
                1 => v <= c,
                2 => c < v,
                3 => c <= v,
                _ => v == c,
            };
            plain != no
        };
        let mut decided = 0;
        type Says = Box<dyn Fn(u64) -> bool>;
        let mut facts: Vec<(T, Says)> = all.iter().map(|&(t, c, kind, no)| (t, Box::new(move |v| holds(v, c, kind, no)) as Says)).collect();
        for (a, b) in [(2u64, 9u64), (0, 15), (5, 6)] {
            let (ka, kb) = (terms.bv(4, a), terms.bv(4, b));
            let parts = [terms.eq(x, ka), terms.eq(x, kb)];
            let either = terms.or(&parts);
            facts.push((terms.not(either), Box::new(move |v| v != a && v != b)));
        }
        // A fact of another word decides nothing of this one.
        let other = terms.bv(4, 3);
        let elsewhere = terms.cmp("bvult", y, other);
        assert_eq!(terms.decided_by(&[elsewhere], all[0].0), None);
        for (fact, says) in &facts {
            for &(cond, c, kind, no) in &all {
                let Some(answer) = terms.decided_by(&[*fact], cond) else { continue };
                decided += 1;
                for v in (0..16).filter(|v| says(*v)) {
                    assert_eq!(holds(v, c, kind, no), answer, "x = {v}: fact {} decides {} as {answer}", terms.text(*fact), terms.text(cond));
                }
            }
        }
        // It decides much: every fact decides some conditions beyond itself.
        assert!(decided > 2 * facts.len(), "{decided}");
    }

    /// The operators that have a form of their own in [`Plain`] mean what Rust's do.
    #[test]
    fn plain_operators_have_the_values_of_rust() {
        let mut terms = Terms::default();
        let mut dice = Dice(0x9e37_79b9_7f4a_7c15);
        let sort = |w| Sort::Scalar(Scalar::Bv(w));
        let (x, y) = (terms.fresh("x", sort(8)), terms.fresh("y", sort(8)));
        let (long, wide) = (terms.fresh("long", sort(64)), terms.fresh("wide", sort(64)));
        let app = |terms: &mut Terms, op: &str, args: &[T], sort| terms.add(Node::App(op.into(), args.into()), sort);
        let truth = Sort::Scalar(Scalar::Bool);
        let all = [
            app(&mut terms, "bvadd", &[x, y], sort(8)),
            app(&mut terms, "bvslt", &[x, y], truth),
            app(&mut terms, "bvsle", &[x, y], truth),
            app(&mut terms, "(_ sign_extend 8)", &[x], sort(16)),
            app(&mut terms, "(_ sign_extend 56)", &[x], sort(64)),
            app(&mut terms, "(_ zero_extend 56)", &[x], sort(64)),
            app(&mut terms, "(_ extract 7 0)", &[long], sort(8)),
            app(&mut terms, "bvadd", &[long, wide], sort(64)),
            app(&mut terms, "bvslt", &[long, wide], truth),
            app(&mut terms, "bvsle", &[long, wide], truth),
        ];
        assert!(all.iter().all(|t| !matches!(terms.plain[*t as usize], Plain::Other)));
        for round in 0..2000 {
            let (a, c) = (dice.roll(256) as u8, dice.roll(u64::MAX));
            let (b, d) = if round % 4 == 0 { (a, c) } else { (dice.roll(256) as u8, dice.roll(u64::MAX)) };
            let mut memo = Memo::new(terms.len());
            [(x, u64::from(a)), (y, u64::from(b)), (long, c), (wide, d)].iter().for_each(|(t, v)| memo.put_word(*t, *v));
            let found = all.map(|t| terms.word(t, &mut memo, &mut |_| unreachable!("every constant is given")));
            let right = [
                u64::from(a.wrapping_add(b)),
                u64::from((a as i8) < b as i8),
                u64::from(a as i8 <= b as i8),
                u64::from(i16::from(a as i8) as u16),
                i64::from(a as i8) as u64,
                u64::from(a),
                u64::from(c as u8),
                c.wrapping_add(d),
                u64::from((c as i64) < d as i64),
                u64::from(c as i64 <= d as i64),
            ];
            assert_eq!(found, right);
        }
    }

    /// A read at a symbolic place of an array that stores and `ite`s build from a constant is an
    /// `ite` of words, with no array left for the solver, and has the value of the read it expands.
    #[test]
    fn a_read_through_stores_and_ites_is_the_word_stored() {
        for seed in 1..300u64 {
            let mut terms = Terms::default();
            let mut dice = Dice(seed * 0x9e37_79b9);
            let word = Sort::Scalar(Scalar::Bv(64));
            let (j, c, x) = (terms.fresh("J", word), terms.fresh("c", word), terms.fresh("x", word));
            let zero = terms.bv(64, 0);
            let mut array = terms.constant_array(zero);
            for _ in 0..40 {
                let before = array;
                for _ in 0..1 + dice.roll(3) {
                    let at = match dice.roll(4) {
                        0 => j,
                        _ => terms.bv(64, dice.roll(8)),
                    };
                    let value = if dice.roll(2) == 0 { x } else { terms.bv(64, dice.roll(5)) };
                    array = terms.store(array, at, value);
                }
                if dice.roll(2) == 0 {
                    let limit = terms.bv(64, dice.roll(8));
                    let taken = terms.cmp("bvult", c, limit);
                    array = terms.ite(taken, array, before);
                }
            }
            let index = if dice.roll(3) == 0 { terms.bv(64, dice.roll(8)) } else { terms.bin("bvadd", j, c) };
            let Sort::Array(elem) = terms.sort(array) else { unreachable!() };
            let plain = terms.app("select", &[array, index], Sort::Scalar(elem));
            let read = terms.select(array, index);
            assert!(terms.indexes(&[read]).is_empty(), "seed {seed}: {}", terms.inline(read));
            let mut memo = Memo::new(terms.len());
            let mut pick = |_| panic!("every constant is given");
            for (a, b, v) in [(0, 0, 9), (3, 2, 7), (7, 0, 1), (2, 5, 4), (9, 9, 3)] {
                memo.clear();
                [(j, a), (c, b), (x, v)].iter().for_each(|(t, v)| memo.put(*t, Value::Word(*v)));
                assert_eq!(terms.word(read, &mut memo, &mut pick), terms.word(plain, &mut memo, &mut pick), "seed {seed} at J={a} c={b}");
            }
        }
    }

    /// A slice of a slice, or a `Vec` that was extended, is a `lambda` over another.
    #[test]
    fn a_read_of_a_lambda_is_its_body_there() {
        for seed in 1..300u64 {
            let mut terms = Terms::default();
            let mut dice = Dice(seed * 0x9e37_79b9);
            let word = Sort::Scalar(Scalar::Bv(64));
            let (j, c) = (terms.fresh("J", word), terms.fresh("c", word));
            let (zero, one) = (terms.bv(64, 0), terms.bv(64, 1));
            let mut arrays: Vec<T> = vec![terms.constant_array(zero), terms.constant_array(one)];
            for _ in 0..8 {
                let (one, two) = (arrays[dice.roll(arrays.len() as u64) as usize], arrays[dice.roll(arrays.len() as u64) as usize]);
                let n = if dice.roll(3) == 0 { c } else { terms.bv(64, dice.roll(6)) };
                let next = match dice.roll(4) {
                    0 => terms.store(one, n, j),
                    1 => {
                        let less = terms.cmp("bvult", j, c);
                        terms.ite(less, one, two)
                    }
                    shape => {
                        let at = terms.bound(if dice.roll(2) == 0 { "at" } else { "k" }, word);
                        let on = terms.bin("bvadd", at, n);
                        let back = terms.bin("bvsub", at, n);
                        let body = if shape == 2 {
                            terms.select(one, on)
                        } else {
                            let (kept, added) = (terms.select(one, at), terms.select(two, back));
                            let keeps = terms.cmp("bvult", at, n);
                            terms.ite(keeps, kept, added)
                        };
                        terms.lambda(at, body)
                    }
                };
                arrays.push(next);
            }
            for array in arrays {
                let index = if dice.roll(2) == 0 { terms.bv(64, dice.roll(8)) } else { terms.bin("bvadd", j, c) };
                let plain = terms.app("select", &[array, index], word);
                let read = terms.select(array, index);
                let mut memo = Memo::new(terms.len());
                let mut pick = |_| panic!("every constant is given");
                for (a, b) in [(0, 0), (3, 2), (7, 0), (2, 5), (9, 9)] {
                    memo.clear();
                    [(j, a), (c, b)].iter().for_each(|(t, v)| memo.put(*t, Value::Word(*v)));
                    assert_eq!(terms.word(read, &mut memo, &mut pick), terms.word(plain, &mut memo, &mut pick), "seed {seed} at J={a} c={b}");
                }
            }
        }
        // What a `lambda` inside binds is not taken for the index of the same name.
        let mut terms = Terms::default();
        let word = Sort::Scalar(Scalar::Bv(64));
        let (i, k) = (terms.bound("i", word), terms.bound("k", word));
        let sum = terms.bin("bvadd", i, k);
        let inner = terms.lambda(k, sum);
        assert!(terms.would_capture(inner, i, k) && !terms.would_capture(inner, k, k));
    }

    /// A script declares no such constant, so Z3 refuses a whole question that asks for its value.
    #[test]
    fn what_a_lambda_binds_is_no_constant() {
        let mut terms = Terms::default();
        let word = Sort::Scalar(Scalar::Bv(64));
        let (k, n, at) = (terms.fresh("k", word), terms.fresh("n", word), terms.fresh("at", word));
        let body = terms.bin("bvadd", k, n);
        let array = terms.lambda(k, body);
        let same = terms.eq(array, array);
        let read = terms.select(array, at);
        assert_eq!(terms.constants(&[same, read]), [n, at]);
    }

    #[test]
    fn a_word_in_a_run_is_what_the_term_folds_to() {
        for seed in 1..2000 {
            let mut terms = Terms::default();
            let mut dice = Dice(seed * 0x9e37_79b9);
            let given: Vec<u64> = (0..3).map(|_| [0, 1, 2, 127, 128, 255][dice.roll(6) as usize]).collect();
            let start = dice.0;
            let vars: Vec<T> = (0..3).map(|_| terms.fresh("v", Sort::Scalar(Scalar::Bv(8)))).collect();
            let open = build(&mut terms, &vars, &mut Dice(start), 4);
            let numbers: Vec<T> = given.iter().map(|v| terms.bv(8, *v)).collect();
            let folded = build(&mut terms, &numbers, &mut Dice(start), 4);
            let mut memo = Memo::new(terms.len());
            vars.iter().zip(&given).for_each(|(t, v)| memo.put(*t, Value::Word(*v)));
            let mut pick = |_| panic!("every constant is given");
            assert_eq!(Some(terms.word(open, &mut memo, &mut pick)), terms.as_bv(folded), "seed {seed}: {}", terms.inline(open));
            memo.clear();
            vars.iter().zip(&given).for_each(|(t, v)| memo.put(*t, Value::Word(*v)));
            assert_eq!(terms.value(open, &mut memo, &mut pick), Value::Word(terms.as_bv(folded).unwrap()));
        }
    }

    /// Two copies each make up a constant and build a term with it. Where the terms are put back together, both terms
    /// have the value that they had in their copy, and the constants are two.
    #[test]
    fn a_term_of_a_copy_means_the_same_where_it_is_put_back() {
        for seed in 1..1000 {
            let mut terms = Terms::default();
            let mut dice = Dice(seed * 0x9e37_79b9);
            let word = Sort::Scalar(Scalar::Bv(8));
            let shared: Vec<T> = (0..2).map(|_| terms.fresh("v", word)).collect();
            build(&mut terms, &shared, &mut dice, 3);
            terms.settle();
            let from = terms.len();
            let made: Vec<(Terms, T, T)> = (0..2)
                .map(|_| {
                    let mut copy = terms.clone();
                    let own = copy.fresh("own", word);
                    let built = build(&mut copy, &[shared[0], shared[1], own], &mut dice, 4);
                    (copy, own, built)
                })
                .collect();
            let mut constants = Set::default();
            for (copy, own, built) in &made {
                let now = terms.absorb(copy, from);
                assert!(constants.insert(now.of(*own)), "seed {seed}: one constant for two");
                assert!(shared.iter().all(|t| now.of(*t) == *t));
                for _ in 0..8 {
                    let values: Vec<u64> = (0..3).map(|_| dice.roll(256)).collect();
                    let value = |terms: &Terms, own: T, built: T| {
                        let mut memo = Memo::new(terms.len());
                        [shared[0], shared[1], own].iter().zip(&values).for_each(|(t, v)| memo.put(*t, Value::Word(*v)));
                        terms.word(built, &mut memo, &mut |_| panic!("every constant is given"))
                    };
                    assert_eq!(value(&terms, now.of(*own), now.of(*built)), value(copy, *own, *built), "seed {seed}: {}", copy.inline(*built));
                }
            }
        }
    }
}
