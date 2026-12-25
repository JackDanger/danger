//! Hash-consed quantifier-free bit-vector and array terms with constant folding.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fmt::Write as _;

pub type T = u32;

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Scalar {
    Bool,
    Bv(u32),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Sort {
    Scalar(Scalar),
    /// Indexed by 64-bit words, as `usize` is.
    Array(Scalar),
}

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
enum Node {
    Bool(bool),
    Bv(u32, u64),
    Var(String),
    App(String, Vec<T>),
    Constant(T),
    Lambda(T, T),
}

#[derive(Default)]
pub struct Terms {
    nodes: Vec<(Node, Sort)>,
    known: HashMap<(Node, Sort), T>,
    names: Vec<(T, String)>,
}

pub const BOOL: Sort = Sort::Scalar(Scalar::Bool);

fn mask(width: u32) -> u64 {
    if width >= 64 { u64::MAX } else { (1 << width) - 1 }
}

pub fn signed(width: u32, value: u64) -> i64 {
    let shift = 64 - width;
    ((value << shift) as i64) >> shift
}

fn scalar_text(sort: Scalar) -> String {
    match sort {
        Scalar::Bool => "Bool".into(),
        Scalar::Bv(w) => format!("(_ BitVec {w})"),
    }
}

fn sort_text(sort: Sort) -> String {
    match sort {
        Sort::Scalar(s) => scalar_text(s),
        Sort::Array(s) => format!("(Array (_ BitVec 64) {})", scalar_text(s)),
    }
}

impl Terms {
    fn add(&mut self, node: Node, sort: Sort) -> T {
        let key = (node, sort);
        if let Some(&t) = self.known.get(&key) {
            return t;
        }
        let t = self.nodes.len() as T;
        self.nodes.push(key.clone());
        self.known.insert(key, t);
        t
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

    pub fn name_of(&self, t: T) -> Option<&str> {
        self.names.iter().find(|(n, _)| *n == t).map(|(_, name)| name.as_str())
    }

    pub fn bool(&mut self, b: bool) -> T {
        self.add(Node::Bool(b), BOOL)
    }

    pub fn bv(&mut self, width: u32, value: u64) -> T {
        self.add(Node::Bv(width, value & mask(width)), Sort::Scalar(Scalar::Bv(width)))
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

    pub fn not(&mut self, a: T) -> T {
        if let Some(b) = self.as_bool(a) {
            return self.bool(!b);
        }
        if let Node::App(op, args) = &self.nodes[a as usize].0 {
            if op == "not" {
                return args[0];
            }
        }
        self.add(Node::App("not".into(), vec![a]), BOOL)
    }

    fn junction(&mut self, op: &str, unit: bool, parts: &[T]) -> T {
        let mut flat: Vec<T> = Vec::new();
        for &p in parts {
            let inner = match &self.nodes[p as usize].0 {
                Node::App(o, args) if o == op => args.clone(),
                _ => vec![p],
            };
            for q in inner {
                match self.as_bool(q) {
                    Some(b) if b == unit => {}
                    Some(_) => return self.bool(!unit),
                    None => flat.push(q),
                }
            }
        }
        flat.sort_unstable();
        flat.dedup();
        let present: HashSet<T> = flat.iter().copied().collect();
        for &q in &flat {
            let opposite = self.not(q);
            if present.contains(&opposite) {
                return self.bool(!unit);
            }
        }
        match flat.len() {
            0 => self.bool(unit),
            1 => flat[0],
            _ => self.add(Node::App(op.into(), flat), BOOL),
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
        self.add(Node::App("ite".into(), vec![c, a, b]), sort)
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
        self.add(Node::App("=".into(), vec![a, b]), BOOL)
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
        self.add(Node::App(op.into(), vec![a, b]), Sort::Scalar(Scalar::Bv(w)))
    }

    /// A comparison by its SMT-LIB name.
    pub fn cmp(&mut self, op: &str, a: T, b: T) -> T {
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
        self.add(Node::App(op.into(), vec![a, b]), BOOL)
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
        self.add(Node::App(op, vec![a]), Sort::Scalar(Scalar::Bv(width)))
    }

    pub fn constant_array(&mut self, value: T) -> T {
        let Sort::Scalar(elem) = self.sort(value) else { unreachable!("nested array") };
        self.add(Node::Constant(value), Sort::Array(elem))
    }

    pub fn lambda(&mut self, bound: T, body: T) -> T {
        let Sort::Scalar(elem) = self.sort(body) else { unreachable!("nested array") };
        self.add(Node::Lambda(bound, body), Sort::Array(elem))
    }

    pub fn select(&mut self, array: T, index: T) -> T {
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
        self.add(Node::App("select".into(), vec![at, index]), Sort::Scalar(elem))
    }

    pub fn store(&mut self, array: T, index: T, value: T) -> T {
        let sort = self.sort(array);
        self.add(Node::App("store".into(), vec![array, index, value]), sort)
    }

    /// Every index that some `select` below `roots` reads.
    pub fn indexes(&self, roots: &[T]) -> Vec<T> {
        let mut seen = HashSet::new();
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

    /// Every term below `roots`, and those that a lambda binds.
    fn below(&self, roots: &[T]) -> (HashSet<T>, HashSet<T>) {
        let (mut seen, mut bound) = (HashSet::new(), HashSet::new());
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

    /// The unconstrained constants below `roots`.
    pub fn constants(&self, roots: &[T]) -> Vec<T> {
        let (seen, bound) = self.below(roots);
        let mut out: Vec<T> = seen.into_iter().filter(|t| matches!(self.nodes[*t as usize].0, Node::Var(_)) && !bound.contains(t)).collect();
        out.sort_unstable();
        out
    }

    /// The numbers below `roots`, each with its width.
    pub fn numbers(&self, roots: &[T]) -> BTreeSet<(u32, u64)> {
        let (seen, _) = self.below(roots);
        let number = |t: T| if let Node::Bv(w, v) = self.nodes[t as usize].0 { Some((w, v)) } else { None };
        seen.into_iter().filter_map(number).collect()
    }

    pub fn inline(&self, t: T) -> String {
        match &self.nodes[t as usize].0 {
            Node::App(op, args) => {
                let args: Vec<String> = args.iter().map(|&a| self.inline(a)).collect();
                format!("({op} {})", args.join(" "))
            }
            Node::Constant(v) => format!("((as const {}) {})", sort_text(self.sort(t)), self.inline(*v)),
            Node::Lambda(bound, body) => {
                format!("(lambda (({} {})) {})", self.inline(*bound), sort_text(self.sort(*bound)), self.inline(*body))
            }
            _ => self.text(t),
        }
    }

    /// How a script refers to `t` once `declare` has introduced it.
    pub fn text(&self, t: T) -> String {
        match &self.nodes[t as usize].0 {
            Node::Bool(b) => b.to_string(),
            Node::Bv(w, v) => format!("(_ bv{v} {w})"),
            Node::Var(name) => name.clone(),
            _ => format!("t{t}"),
        }
    }

    /// Declarations for `t` and everything below it that `declared` lacks.
    pub fn declare(&self, t: T, declared: &mut HashSet<T>, out: &mut String) {
        let mut stack = vec![(t, false)];
        while let Some((t, ready)) = stack.pop() {
            if !ready && declared.contains(&t) {
                continue;
            }
            let (node, sort) = &self.nodes[t as usize];
            let below: Vec<T> = match node {
                Node::App(_, args) => args.clone(),
                Node::Constant(v) => vec![*v],
                Node::Lambda(bound, body) => {
                    let mut free = HashSet::new();
                    self.variables(*body, &mut free);
                    free.remove(bound);
                    let mut free: Vec<T> = free.into_iter().collect();
                    free.sort_unstable();
                    free
                }
                _ => Vec::new(),
            };
            if !ready && !below.is_empty() {
                stack.push((t, true));
                stack.extend(below.into_iter().map(|b| (b, false)));
                continue;
            }
            if !declared.insert(t) {
                continue;
            }
            match node {
                Node::Var(name) => writeln!(out, "(declare-const {name} {})", sort_text(*sort)).unwrap(),
                Node::App(op, args) => {
                    let args: Vec<String> = args.iter().map(|&a| self.text(a)).collect();
                    writeln!(out, "(define-fun t{t} () {} ({op} {}))", sort_text(*sort), args.join(" ")).unwrap();
                }
                Node::Constant(_) | Node::Lambda(..) => {
                    writeln!(out, "(define-fun t{t} () {} {})", sort_text(*sort), self.inline(t)).unwrap();
                }
                Node::Bool(_) | Node::Bv(..) => {}
            }
        }
    }

    fn variables(&self, t: T, out: &mut HashSet<T>) {
        match &self.nodes[t as usize].0 {
            Node::Var(_) => {
                out.insert(t);
            }
            Node::App(_, args) => args.iter().for_each(|&a| self.variables(a, out)),
            Node::Constant(v) => self.variables(*v, out),
            Node::Lambda(bound, body) => {
                let mut inner = HashSet::new();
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
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    Word(u64),
    Words(BTreeMap<u64, u64>, u64),
}

impl Value {
    pub fn word(&self) -> u64 {
        match self {
            Value::Word(w) => *w,
            Value::Words(..) => 0,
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
        for b in bytes {
            self.write_u32(u32::from(*b));
        }
    }

    fn write_u32(&mut self, n: u32) {
        self.0 = (self.0 ^ u64::from(n)).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_left(23);
    }
}

pub type Env = HashMap<T, Value, std::hash::BuildHasherDefault<ByNumber>>;

const SAMPLED_INDEXES: u64 = 64;

impl Terms {
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// The value of `t` where `known` gives each constant. `pick` chooses a constant it lacks.
    pub fn value(&self, t: T, known: &mut Env, pick: &mut dyn FnMut(Sort) -> Value) -> Value {
        if let Some(v) = known.get(&t) {
            return v.clone();
        }
        let (node, sort) = &self.nodes[t as usize];
        let v = match node {
            Node::Bool(b) => Value::Word(u64::from(*b)),
            Node::Bv(_, v) => Value::Word(*v),
            Node::Var(_) => pick(*sort),
            Node::Constant(v) => Value::Words(BTreeMap::new(), self.value(*v, known, pick).word()),
            Node::Lambda(bound, body) => {
                let mut free = HashSet::new();
                self.variables(*body, &mut free);
                let base: Env =
                    free.iter().filter_map(|v| known.get(v).map(|value| (*v, value.clone()))).collect();
                let words = (0..SAMPLED_INDEXES).map(|k| {
                    let mut here = base.clone();
                    here.insert(*bound, Value::Word(k));
                    (k, self.value(*body, &mut here, pick).word())
                });
                Value::Words(words.collect(), 0)
            }
            Node::App(op, args) => self.apply(op, args, *sort, known, pick),
        };
        known.insert(t, v.clone());
        v
    }

    fn apply(
        &self,
        op: &str,
        args: &[T],
        sort: Sort,
        known: &mut Env,
        pick: &mut dyn FnMut(Sort) -> Value,
    ) -> Value {
        match op {
            "and" | "or" => {
                let stop = u64::from(op == "or");
                let hit = args.iter().any(|&a| self.value(a, known, pick).word() == stop);
                return Value::Word(if hit { stop } else { 1 - stop });
            }
            "ite" => {
                let taken = if self.value(args[0], known, pick).word() == 1 { args[1] } else { args[2] };
                return self.value(taken, known, pick);
            }
            _ => {}
        }
        let vals: Vec<Value> = args.iter().map(|&a| self.value(a, known, pick)).collect();
        if op == "=" {
            return Value::Word(u64::from(vals[0] == vals[1]));
        }
        match (op, vals.as_slice()) {
            ("select", [Value::Words(words, rest), at]) => {
                return Value::Word(words.get(&at.word()).copied().unwrap_or(*rest));
            }
            ("store", [Value::Words(words, rest), at, v]) => {
                let mut words = words.clone();
                words.insert(at.word(), v.word());
                return Value::Words(words, *rest);
            }
            _ => {}
        }
        let x = vals[0].word();
        if op == "not" {
            return Value::Word(1 - x);
        }
        let w = match self.sort(args[0]) {
            Sort::Scalar(Scalar::Bv(w)) => w,
            _ => 1,
        };
        let out = match sort {
            Sort::Scalar(Scalar::Bv(out)) => mask(out),
            _ => 1,
        };
        if op.starts_with("(_ sign_extend") {
            return Value::Word(signed(w, x) as u64 & out);
        }
        if op.starts_with("(_") {
            return Value::Word(x & out);
        }
        let y = vals[1].word();
        let (p, q) = (signed(w, x), signed(w, y));
        let v = match op {
            "bvult" => u64::from(x < y),
            "bvule" => u64::from(x <= y),
            "bvslt" => u64::from(p < q),
            "bvsle" => u64::from(p <= q),
            _ => fold(op, w, x, y).unwrap_or(if op == "bvudiv" { u64::MAX } else { x }),
        };
        Value::Word(v & out)
    }
}
