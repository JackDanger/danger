//! Reads a query over words as one over integers, where order and sums need no bits.
//!
//! A word becomes an integer below its modulus, and each sum is brought back below it. Whatever
//! has no such reading becomes a fresh value that is only known to be in range. So the integers
//! allow every model of the words and perhaps more: if they allow none, neither do the words, and
//! what they do allow is tried on the words before anything believes it.

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;

/// Parts of the script, which holds the text.
enum Node<'s> {
    Atom(&'s str),
    List(Vec<Node<'s>>),
}

impl<'s> Node<'s> {
    fn atom(&self) -> &'s str {
        if let Node::Atom(a) = self { a } else { "" }
    }

    fn list(&self) -> &[Node<'s>] {
        if let Node::List(l) = self { l } else { &[] }
    }

    fn write(&self, out: &mut String) {
        match self {
            Node::Atom(a) => out.push_str(a),
            Node::List(l) => write_list(l, out),
        }
    }
}

fn write_list(all: &[Node<'_>], out: &mut String) {
    out.push('(');
    for (k, n) in all.iter().enumerate() {
        if k > 0 {
            out.push(' ');
        }
        n.write(out);
    }
    out.push(')');
}

/// The commands of a script, unread, each with its first word. None if a bracket has no other.
fn commands(script: &str) -> Option<Vec<(&str, &str)>> {
    let bytes = script.as_bytes();
    let (mut all, mut depth, mut from, mut k) = (Vec::new(), 0usize, 0, 0);
    while k < bytes.len() {
        match bytes[k] {
            b'(' => {
                if depth == 0 {
                    from = k;
                }
                depth += 1;
            }
            b')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    let inside = script[from + 1..k].trim_ascii_start();
                    let end = inside.bytes().position(|b| b.is_ascii_whitespace() || matches!(b, b'(' | b')')).unwrap_or(inside.len());
                    all.push((&inside[..end], &script[from..=k]));
                }
            }
            quote @ (b'|' | b'"') => k += 1 + bytes[k + 1..].iter().position(|b| *b == quote)?,
            // A word outside every command is none of ours.
            c if depth == 0 && !c.is_ascii_whitespace() => return None,
            _ => {}
        }
        k += 1;
    }
    (depth == 0).then_some(all)
}

fn parse(text: &str) -> Option<Vec<Node<'_>>> {
    let bytes = text.as_bytes();
    let mut open: Vec<Vec<Node<'_>>> = vec![Vec::new()];
    let mut k = 0;
    while k < bytes.len() {
        match bytes[k] {
            b'(' => open.push(Vec::new()),
            b')' => {
                let done = open.pop()?;
                open.last_mut()?.push(Node::List(done));
            }
            c if c.is_ascii_whitespace() => {}
            quote @ (b'|' | b'"') => {
                let end = k + 1 + bytes[k + 1..].iter().position(|b| *b == quote)?;
                open.last_mut()?.push(Node::Atom(&text[k..=end]));
                k = end;
            }
            _ => {
                let end = k + bytes[k..].iter().position(|b| b.is_ascii_whitespace() || matches!(b, b'(' | b')')).unwrap_or(bytes.len() - k);
                open.last_mut()?.push(Node::Atom(&text[k..end]));
                k = end - 1;
            }
        }
        k += 1;
    }
    let all = open.pop()?;
    open.is_empty().then_some(all)
}

#[derive(Debug, Clone, Copy, PartialEq)]
enum Sort {
    Bool,
    Word(u32),
    Int,
    /// The widths of the index and of the element, which is a truth value if it has none.
    Array(u32, Option<u32>),
}

fn sort(n: &Node<'_>) -> Option<Sort> {
    if n.atom() == "Bool" {
        return Some(Sort::Bool);
    }
    if n.atom() == "Int" {
        return Some(Sort::Int);
    }
    match n.list() {
        [_, name, w] if name.atom() == "BitVec" => w.atom().parse().ok().filter(|w| (1..=64).contains(w)).map(Sort::Word),
        [name, index, elem] if name.atom() == "Array" => match (sort(index)?, sort(elem)?) {
            (Sort::Word(i), Sort::Word(e)) => Some(Sort::Array(i, Some(e))),
            (Sort::Word(i), Sort::Bool) => Some(Sort::Array(i, None)),
            _ => None,
        },
        _ => None,
    }
}

fn written(s: Sort) -> &'static str {
    match s {
        Sort::Bool => "Bool",
        Sort::Word(_) | Sort::Int => "Int",
        Sort::Array(_, Some(_)) => "(Array Int Int)",
        Sort::Array(_, None) => "(Array Int Bool)",
    }
}

fn range(w: u32) -> u128 {
    1 << w
}

fn value(n: &Node<'_>) -> Option<(u128, u32)> {
    match n {
        Node::Atom(a) => {
            let (digits, base, bits) = a.strip_prefix("#x").map(|d| (d, 16, 4)).or_else(|| a.strip_prefix("#b").map(|d| (d, 2, 1)))?;
            Some((u128::from_str_radix(digits, base).ok()?, digits.len() as u32 * bits))
        }
        Node::List(l) => match &l[..] {
            [under, v, w] if under.atom() == "_" => Some((v.atom().strip_prefix("bv")?.parse().ok()?, w.atom().parse().ok()?)),
            _ => None,
        },
    }
}

type Read = (String, Sort);

/// A constant of the query, or a read of an array, by its text over words and over integers.
pub struct Word {
    pub given: String,
    pub whole: String,
    width: Option<u32>,
}

impl Word {
    /// That it is `value`, as the solver of the integers writes one, over words.
    pub fn is(&self, value: &str) -> Option<String> {
        match self.width {
            None => matches!(value, "true" | "false").then(|| format!("(= {} {value})", self.given)),
            Some(w) => {
                let n: u128 = value.parse().ok().filter(|n| *n < range(w))?;
                Some(format!("(= {} (_ bv{n} {w}))", self.given))
            }
        }
    }
}

/// `'c` is how long the commands live, and `'s` the script that they are parts of.
#[derive(Default)]
struct Reader<'c, 's> {
    sorts: HashMap<&'s str, Sort>,
    out: String,
    fresh: usize,
    words: Vec<Word>,
    /// Two arrays are compared, or one is the same everywhere. Integers outside the range of an
    /// index would tell apart what words do not, so a query may not do both.
    compared: bool,
    even: bool,
    /// For each divisor that is not a number, the multiples of it that a remainder leaves out.
    multiples: HashMap<String, Vec<String>>,
    /// Arrays given by what each index holds: its name and that, which a read of one looks up.
    given: HashMap<&'s str, (&'s str, &'c Node<'s>)>,
    /// The one name that stands for an index while what it holds is read.
    bound: Option<(&'s str, Read)>,
    divides: bool,
    divisors: BTreeSet<(String, u32)>,
    /// Names given to a sum or a choice, and those that only rename.
    parts: HashMap<String, Parts>,
    renamed: HashMap<String, String>,
    products: Vec<Product>,
    /// The numbers that each word is compared with.
    beside: HashMap<String, BTreeSet<u128>>,
    /// For the text of a word that is a product: its factors, and what they come to over integers.
    exact: HashMap<String, [String; 3]>,
    /// Pairs `(a, b)` proved not to underflow (`b <= a`) or overflow (`a + b < 2^w`) by unnamed top-level assertions.
    no_underflow: BTreeSet<(String, String)>,
    no_overflow: BTreeSet<(String, String)>,
    in_named: bool,
}

/// Each multiple of one divisor is compared with every other, so there is a limit to them.
const MULTIPLES: usize = 16;
/// The same for products of two words that are not numbers.
const PRODUCTS: usize = 16;
/// The most numbers that each factor of a product is measured by.
const MEASURES: usize = 6;
/// The most sums and choices inside a factor that a product is spread over.
const SPREAD: usize = 6;

/// `one + other` or `one - other` brought back below `all`, or `one` if `when` holds and `other` if not.
#[derive(Clone)]
struct Parts {
    of: Of,
    one: String,
    other: String,
}

#[derive(Clone)]
enum Of {
    Sum { less: bool, all: u128 },
    Choice { when: String },
}

/// The exact product of two words, neither of them a number.
struct Product {
    factors: [String; 2],
    name: String,
    /// It is given by the products of the parts of a factor.
    spread: bool,
    /// Two factors below this have a product below the modulus.
    half: u128,
}

pub struct Whole {
    pub script: String,
    pub words: Vec<Word>,
    /// It divides long words by one that is not a number, which takes far too many bits to try.
    pub divides: bool,
    /// Those that have a name in the script, with the width of each.
    pub divisors: BTreeSet<(String, u32)>,
    /// What is still in force of the script, in one scope.
    pub flat: String,
}

/// `script`, which holds every command since the last reset, over integers. None if it uses a
/// command with no such reading.
pub fn read(script: &str) -> Option<Whole> {
    // What a scope that is over held is never read, and that is most of a long session.
    let mut live: Vec<(&str, &str)> = Vec::new();
    let mut scopes = Vec::new();
    for (name, command) in commands(script)? {
        match name {
            "push" => scopes.push(live.len()),
            "pop" => {
                if live.drain(scopes.pop()?..).any(|(name, _)| name != "assert") {
                    return None;
                }
            }
            "declare-const" | "define-fun" | "assert" => live.push((name, command)),
            "set-option" if command.split_ascii_whitespace().nth(1) != Some(":rlimit") => live.push((name, command)),
            "set-option" | "check-sat" | "check-sat-using" | "get-info" | "get-value" | "get-unsat-core" | "echo" => {}
            _ => return None,
        }
    }
    let read: Vec<Node<'_>> = live.iter().map(|(_, command)| parse(command)?.pop()).collect::<Option<_>>()?;
    let mut r = Reader::default();
    r.scan_bounds(&read);
    for command in &read {
        r.command(command.list())?;
    }
    r.measure();
    let mut flat = String::new();
    if r.divides {
        for command in &read {
            command.write(&mut flat);
            flat.push('\n');
        }
    }
    (!(r.compared && r.even)).then_some(Whole { script: r.out, words: r.words, divides: r.divides, divisors: r.divisors, flat })
}

impl<'c, 's> Reader<'c, 's> {
    fn key(n: &Node<'_>) -> Option<String> {
        if let Some((v, w)) = value(n) {
            return ((1..=64).contains(&w) && v < range(w)).then(|| v.to_string());
        }
        match n {
            Node::Atom(a) if !matches!(*a, "true" | "false") => Some((*a).to_owned()),
            _ => None,
        }
    }

    fn scan_bounds(&mut self, read: &[Node<'_>]) {
        let mut add_defs: HashMap<&str, (String, String)> = HashMap::new();
        for command in read {
            let c = command.list();
            if let [head, name, _, _, body] = c {
                if head.atom() == "define-fun" {
                    if let [op, a, b] = body.list() {
                        if op.atom() == "bvadd" {
                            if let Some(pair) = Self::summed(a, b) {
                                add_defs.insert(name.atom(), pair);
                            }
                        }
                    }
                }
            } else if let [head, what] = c {
                if head.atom() == "assert" {
                    if matches!(what.list(), [bang, _, key, _] if bang.atom() == "!" && key.atom() == ":named") {
                        continue;
                    }
                    self.scan_expr(what, &add_defs);
                }
            }
        }
    }

    fn scan_expr(&mut self, e: &Node<'_>, add_defs: &HashMap<&str, (String, String)>) {
        let l = e.list();
        if let [op, rest @ ..] = l {
            match (op.atom(), rest) {
                ("and", parts) => {
                    for p in parts {
                        self.scan_expr(p, add_defs);
                    }
                }
                ("bvule", [b, a]) => {
                    if let (Some(ka), Some(kb)) = (Self::key(a), Self::key(b)) {
                        self.no_underflow.insert((ka, kb));
                    }
                    if let (Some(pair), Some(kx)) = (Self::add_pair(a, add_defs), Self::key(b)) {
                        if pair.0 == kx || pair.1 == kx {
                            self.no_overflow.insert(pair);
                        }
                    }
                }
                ("not", [inner]) => match inner.list() {
                    [cmp, a, b] if cmp.atom() == "bvult" => {
                        if let (Some(ka), Some(kb)) = (Self::key(a), Self::key(b)) {
                            self.no_underflow.insert((ka, kb));
                        }
                        if let (Some(pair), Some(kx)) = (Self::add_pair(a, add_defs), Self::key(b)) {
                            if pair.0 == kx || pair.1 == kx {
                                self.no_overflow.insert(pair);
                            }
                        }
                    }
                    _ => {}
                },
                _ => {}
            }
        }
    }

    /// The two that a sum adds. Two numbers fit words of one width and perhaps not those of another, and a pair does not
    /// say which it is about.
    fn summed(a: &Node<'_>, b: &Node<'_>) -> Option<(String, String)> {
        if value(a).is_some() && value(b).is_some() { None } else { Some((Self::key(a)?, Self::key(b)?)) }
    }

    fn add_pair(n: &Node<'_>, add_defs: &HashMap<&str, (String, String)>) -> Option<(String, String)> {
        if let [op, a, b] = n.list() {
            if op.atom() == "bvadd" {
                return Self::summed(a, b);
            }
        }
        if let Node::Atom(name) = n {
            return add_defs.get(name).cloned();
        }
        None
    }

    fn known_pair(&self, set: &BTreeSet<(String, String)>, a: &str, b: &str) -> bool {
        let ca = self.renamed.get(a).map_or(a, String::as_str);
        let cb = self.renamed.get(b).map_or(b, String::as_str);
        set.contains(&(a.to_owned(), b.to_owned()))
            || set.contains(&(ca.to_owned(), cb.to_owned()))
            || set.contains(&(a.to_owned(), cb.to_owned()))
            || set.contains(&(ca.to_owned(), b.to_owned()))
    }

    fn command(&mut self, c: &'c [Node<'s>]) -> Option<()> {
        match (c[0].atom(), c) {
            ("set-option", _) => {
                write_list(c, &mut self.out);
                self.out.push('\n');
                Some(())
            }
            ("declare-const", [_, name, s]) => {
                let (name, s) = (name.atom(), sort(s)?);
                self.declare(name, s);
                if let Sort::Bool | Sort::Word(_) = s {
                    let width = if let Sort::Word(w) = s { Some(w) } else { None };
                    self.words.push(Word { given: name.to_owned(), whole: name.to_owned(), width });
                }
                self.sorts.insert(name, s);
                Some(())
            }
            ("define-fun", [_, name, _, s, body]) => {
                let (name, s) = (name.atom(), sort(s)?);
                if let [lambda, over, holds] = body.list() {
                    if let ("lambda", [over]) = (lambda.atom(), over.list()) {
                        self.given.insert(name, (over.list().first()?.atom(), holds));
                    }
                }
                let parts = self.parts(body);
                match self.expr(body) {
                    Some((text, is)) if is == s => {
                        if matches!(s, Sort::Bool | Sort::Word(_)) && (text.contains("(ite ") || text.contains("(let ")) {
                            writeln!(self.out, "(declare-const {name} {})", written(s)).ok()?;
                            self.bounded(name, s);
                            writeln!(self.out, "(assert (= {name} {text}))").ok()?;
                        } else {
                            writeln!(self.out, "(define-fun {name} () {} {text})", written(s)).ok()?;
                        }
                        if let Some(product) = self.exact.get(&text).cloned() {
                            self.exact.insert(name.to_owned(), product);
                        }
                        if let Some(parts) = parts {
                            self.parts.insert(name.to_owned(), parts);
                        } else if matches!(s, Sort::Word(_)) && !text.starts_with('(') {
                            self.renamed.insert(name.to_owned(), text);
                        }
                    }
                    Some(_) => return None,
                    None => self.declare(name, s),
                }
                if body.list().first().is_some_and(|op| op.atom() == "select") {
                    let width = if let Sort::Word(w) = s { Some(w) } else { None };
                    self.words.push(Word { given: name.to_owned(), whole: name.to_owned(), width });
                }
                self.sorts.insert(name, s);
                Some(())
            }
            ("assert", [_, what]) => {
                let (what, named) = match what.list() {
                    [bang, what, key, name] if bang.atom() == "!" && key.atom() == ":named" => (what, Some(name.atom())),
                    _ => (what, None),
                };
                let prev_named = self.in_named;
                self.in_named = named.is_some();
                let text = match self.expr(what) {
                    Some((text, Sort::Bool)) => text,
                    Some(_) => {
                        self.in_named = prev_named;
                        return None;
                    }
                    None => self.unknown(Sort::Bool),
                };
                self.in_named = prev_named;
                match named {
                    Some(name) => writeln!(self.out, "(assert (! {text} :named {name}))").ok(),
                    None => writeln!(self.out, "(assert {text})").ok(),
                }
            }
            _ => None,
        }
    }

    fn declare(&mut self, name: &str, s: Sort) {
        writeln!(self.out, "(declare-const {name} {})", written(s)).unwrap();
        self.bounded(name, s);
    }

    fn bounded(&mut self, text: &str, s: Sort) {
        if let Sort::Word(w) = s {
            writeln!(self.out, "(assert (and (<= 0 {text}) (< {text} {})))", range(w)).unwrap();
        }
    }

    /// A value about which only its range is known.
    fn unknown(&mut self, s: Sort) -> String {
        let name = format!("unknown!{}", self.fresh);
        self.fresh += 1;
        self.declare(&name, s);
        name
    }

    fn expr(&mut self, e: &'c Node<'s>) -> Option<Read> {
        if let Some((n, w)) = value(e) {
            return ((1..=64).contains(&w) && n < range(w)).then(|| (n.to_string(), Sort::Word(w)));
        }
        let l = match e {
            Node::Atom(a) if matches!(*a, "true" | "false") => return Some(((*a).to_owned(), Sort::Bool)),
            Node::Atom(a) if !a.is_empty() && a.bytes().all(|b| b.is_ascii_digit()) => return Some(((*a).to_owned(), Sort::Int)),
            Node::Atom(a) => return self.bound.iter().find(|b| b.0 == *a).map(|b| b.1.clone()).or_else(|| self.sorts.get(a).map(|s| ((*a).to_owned(), *s))),
            Node::List(l) => l,
        };
        let (op, rest) = l.split_first()?;
        if op.atom() == "-" && rest.len() == 1 {
            if let Node::Atom(a) = &rest[0] {
                if !a.is_empty() && a.bytes().all(|b| b.is_ascii_digit()) {
                    return Some((format!("(- {a})"), Sort::Int));
                }
            }
        }
        if let [head, same, s] = op.list() {
            if (head.atom(), same.atom()) == ("as", "const") {
                let Sort::Array(i, elem) = sort(s)? else { return None };
                self.even = true;
                let of = self.expr(rest.first()?)?;
                let s = Sort::Array(i, elem);
                return Some((format!("((as const {}) {})", written(s), of.0), s));
            }
        }
        if op.atom() == "lambda" {
            return None;
        }
        if let ("select", [Node::Atom(array), index]) = (op.atom(), rest) {
            if let Some((name, holds)) = self.given.get(array).copied() {
                let index = self.expr(index)?;
                let outer = self.bound.replace((name, index));
                let read = self.expr(holds);
                self.bound = outer;
                return read;
            }
        }
        let args: Vec<Read> = rest.iter().map(|a| self.expr(a)).collect::<Option<_>>()?;
        self.apply(op, &args)
    }

    fn apply(&mut self, op: &Node<'s>, args: &[Read]) -> Option<Read> {
        let texts = || args.iter().map(|a| a.0.as_str()).collect::<Vec<_>>().join(" ");
        if let [_, name, by @ ..] = op.list() {
            let [(x, Sort::Word(w))] = args else { return None };
            let by: Vec<u32> = by.iter().map(|n| n.atom().parse().ok()).collect::<Option<_>>()?;
            return match (name.atom(), &by[..]) {
                ("zero_extend", [more]) if w + more <= 64 => Some((x.clone(), Sort::Word(w + more))),
                ("sign_extend", [more]) if w + more <= 64 => {
                    let gap = range(w + more) - range(*w);
                    Some((format!("(ite (< {x} {}) {x} (+ {x} {gap}))", range(w - 1)), Sort::Word(w + more)))
                }
                ("extract", [high, 0]) if high < w => Some((format!("(mod {x} {})", range(high + 1)), Sort::Word(high + 1))),
                _ => None,
            };
        }
        let op = op.atom();
        match (op, args) {
            ("and" | "or" | "not" | "=>", _) if args.iter().all(|a| a.1 == Sort::Bool) => Some((format!("({op} {})", texts()), Sort::Bool)),
            ("=", [a, b]) if a.1 == b.1 => {
                self.compared |= matches!(a.1, Sort::Array(..));
                Some((format!("(= {} {})", a.0, b.0), Sort::Bool))
            }
            ("ite", [c, a, b]) if c.1 == Sort::Bool && a.1 == b.1 => Some((format!("(ite {})", texts()), a.1)),
            ("select", [(a, Sort::Array(i, elem)), (k, Sort::Word(w))]) if i == w => {
                let text = format!("(select {a} {k})");
                let s = elem.map_or(Sort::Bool, Sort::Word);
                self.bounded(&text, s);
                Some((text, s))
            }
            ("store", [(_, Sort::Array(i, elem)), (_, Sort::Word(w)), (_, s)]) if i == w && *s == elem.map_or(Sort::Bool, Sort::Word) => {
                Some((format!("(store {})", texts()), Sort::Array(*i, *elem)))
            }
            ("bv2int", [(x, Sort::Word(_))]) => Some((x.clone(), Sort::Int)),
            ("-", [(a, Sort::Int)]) => Some((format!("(- {a})"), Sort::Int)),
            ("+" | "-" | "*" | "div" | "mod", [(a, Sort::Int), (b, Sort::Int)]) => Some((format!("({op} {a} {b})"), Sort::Int)),
            ("<" | "<=" | ">" | ">=", [(a, Sort::Int), (b, Sort::Int)]) => Some((format!("({op} {a} {b})"), Sort::Bool)),
            (_, [(a, Sort::Word(w)), (b, Sort::Word(v))]) if v == w => self.words(op, a, b, *w),
            _ => None,
        }
    }

    fn words(&mut self, op: &str, a: &str, b: &str, w: u32) -> Option<Read> {
        let (all, half) = (range(w), range(w - 1));
        let number = |t: &str| t.parse::<u128>().ok();
        if let ("bvult" | "bvule", (Some(n), None), of) | ("bvult" | "bvule", (None, Some(n)), of) = (op, (number(a), number(b)), if number(a).is_some() { b } else { a }) {
            let of = self.renamed.get(of).map_or(of, String::as_str).to_owned();
            self.beside.entry(of).or_default().insert(n);
        }
        let signed = |t: &str| format!("(ite (< {t} {half}) {t} (- {t} {all}))");
        let text = match (op, number(a), number(b)) {
            ("bvult", ..) => return Some((format!("(< {a} {b})"), Sort::Bool)),
            ("bvule", ..) => return Some((format!("(<= {a} {b})"), Sort::Bool)),
            ("bvslt", ..) => return Some((format!("(< {} {})", signed(a), signed(b)), Sort::Bool)),
            ("bvsle", ..) => return Some((format!("(<= {} {})", signed(a), signed(b)), Sort::Bool)),
            ("bvadd", Some(0), _) => return Some((b.to_owned(), Sort::Word(w))),
            ("bvadd", _, Some(0)) | ("bvsub", _, Some(0)) => return Some((a.to_owned(), Sort::Word(w))),
            ("bvadd", ..) if !self.in_named && (self.known_pair(&self.no_overflow, a, b) || self.known_pair(&self.no_overflow, b, a)) => {
                writeln!(self.out, "(assert (< (+ {a} {b}) {all}))").unwrap();
                format!("(+ {a} {b})")
            }
            ("bvsub", ..) if !self.in_named && self.known_pair(&self.no_underflow, a, b) => format!("(- {a} {b})"),
            ("bvadd", ..) => format!("(let ((sum (+ {a} {b}))) (ite (< sum {all}) sum (- sum {all})))"),
            ("bvsub", ..) if !a.starts_with('(') && !b.starts_with('(') => format!("(ite (<= {b} {a}) (- {a} {b}) (+ (- {a} {b}) {all}))"),
            ("bvsub", ..) => format!("(let ((rest (- {a} {b}))) (ite (< rest 0) (+ rest {all}) rest))"),
            ("bvmul", ..) => self.product(a, b, w),
            ("bvudiv", _, None) => self.quotient(a, b, w),
            ("bvudiv", _, Some(n)) if n > 0 => format!("(div {a} {n})"),
            ("bvurem", _, Some(n)) if n > 0 => format!("(mod {a} {n})"),
            ("bvand", _, Some(n)) if (n + 1).is_power_of_two() => format!("(mod {a} {})", n + 1),
            ("bvurem", ..) => self.remainder(a, b, w),
            _ => {
                let out = self.unknown(Sort::Word(w));
                let said = match op {
                    "bvand" => format!("(and (<= {out} {a}) (<= {out} {b}))"),
                    "bvor" => format!("(and (<= {a} {out}) (<= {b} {out}) (<= {out} (+ {a} {b})))"),
                    _ => "true".to_owned(),
                };
                writeln!(self.out, "(assert {said})").unwrap();
                out
            }
        };
        Some((text, Sort::Word(w)))
    }

    /// The sum or choice that `body` is, if its parts have names.
    fn parts(&mut self, body: &'c Node<'s>) -> Option<Parts> {
        let named = |n: &Node<'_>| matches!(n, Node::Atom(_)) || value(n).is_some();
        let (op, rest) = body.list().split_first()?;
        let (when, one, other) = match (op.atom(), rest) {
            ("bvadd" | "bvsub", [one, other]) => (None, one, other),
            ("ite", [when, one, other]) if named(when) => (Some(self.expr(when)?.0), one, other),
            _ => return None,
        };
        if !named(one) || !named(other) {
            return None;
        }
        let ((one, Sort::Word(w)), (other, _)) = (self.expr(one)?, self.expr(other)?) else { return None };
        let of = when.map_or(Of::Sum { less: op.atom() == "bvsub", all: range(w) }, |when| Of::Choice { when });
        Some(Parts { of, one, other })
    }

    /// A product brought back below its modulus: what is taken off is a multiple of that.
    fn product(&mut self, a: &str, b: &str, w: u32) -> String {
        let exact = self.exactly(a, b, range(w / 2), SPREAD);
        let out = self.unknown(Sort::Word(w));
        let over = self.count();
        writeln!(self.out, "(assert (= {exact} (+ {out} (* {} {over}))))", range(w)).unwrap();
        if let Some(k) = a.parse::<u128>().ok().or_else(|| b.parse::<u128>().ok()).filter(|&k| k > 0 && k < (1u128 << 32)) {
            writeln!(self.out, "(assert (< {over} {k}))").unwrap();
        }
        self.exact.insert(out.clone(), [a.to_owned(), b.to_owned(), exact]);
        out
    }

    /// A number that is not negative.
    fn count(&mut self) -> String {
        let name = format!("unknown!{}", self.fresh);
        self.fresh += 1;
        writeln!(self.out, "(declare-const {name} Int)\n(assert (<= 0 {name}))").unwrap();
        name
    }

    /// What `a * b` comes to over integers. It is one unknown to a linear solver, which learns that a
    /// product with a sum is the sum of the products, the same of a choice, and how products of larger factors compare.
    fn exactly(&mut self, a: &str, b: &str, half: u128, left: usize) -> String {
        let named = |t: &str| self.renamed.get(t).map_or(t, String::as_str).to_owned();
        let mut factors = [named(a), named(b)];
        factors.sort_unstable();
        let [a, b] = &factors;
        match (a.parse::<u128>(), b.parse::<u128>()) {
            (Ok(n), Ok(m)) => return (n * m).to_string(),
            (Ok(0), _) | (_, Ok(0)) => return "0".to_owned(),
            (Ok(_), _) | (_, Ok(_)) => return format!("(* {a} {b})"),
            _ => {}
        }
        if let Some(known) = self.products.iter().find(|p| p.factors == factors) {
            return known.name.clone();
        }
        let name = self.count();
        writeln!(self.out, "(assert (ite (or (= {a} 0) (= {b} 0)) (= {name} 0) (and (<= {a} {name}) (<= {b} {name}))))").unwrap();
        let parts = [(a, b), (b, a)].into_iter().find_map(|(whole, by)| Some((self.parts.get(whole)?.clone(), whole.clone(), by.clone())));
        let parts = parts.filter(|_| left > 0);
        self.compare(&factors, &name, parts.is_some());
        self.products.push(Product { factors: factors.clone(), name: name.clone(), spread: parts.is_some(), half });
        if let Some((Parts { of, one, other }, whole, by)) = parts {
            let (first, second) = (self.exactly(&one, &by, half, left - 1), self.exactly(&other, &by, half, left - 1));
            let is = match of {
                Of::Choice { when } => format!("(ite {when} {first} {second})"),
                Of::Sum { less, all } => {
                    let (op, back) = if less { ("-", "+") } else { ("+", "-") };
                    format!("(ite (= {whole} ({op} {one} {other})) ({op} {first} {second}) ({back} ({op} {first} {second}) (* {all} {by})))")
                }
            };
            writeln!(self.out, "(assert (= {name} {is}))").unwrap();
        }
        name
    }

    /// Bounds each product by what one factor would come to beside a number that the other is compared
    /// with. Half the bits of a word are always tried, since two such factors stay below its modulus.
    fn measure(&mut self) {
        for Product { factors: [a, b], name, half, .. } in &self.products {
            for (x, y) in [(a, b), (b, a)] {
                for n in self.beside.get(x).into_iter().flatten().copied().filter(|n| *n > 1).take(MEASURES).chain([*half]) {
                    writeln!(self.out, "(assert (ite (<= {x} {n}) (<= {name} (* {n} {y})) (<= (* {n} {y}) {name})))").unwrap();
                }
            }
        }
    }

    /// Orders a new product and the ones before it by their factors. Two that are spread are compared
    /// by their parts.
    fn compare(&mut self, [a, b]: &[String; 2], name: &str, spread: bool) {
        for other in self.products.iter().filter(|p| !(p.spread && spread)).take(PRODUCTS) {
            let [c, d] = &other.factors;
            let same = [(a, b, c, d), (a, b, d, c), (b, a, c, d), (b, a, d, c)].into_iter().find(|(x, _, y, _)| x == y);
            let text = match same {
                Some((by, x, _, y)) => format!("(ite (= {x} {y}) (= {name} {0}) (ite (< {x} {y}) (<= (+ {name} {by}) {0}) (<= (+ {0} {by}) {name})))", other.name),
                None => format!("(and (=> (and (<= {a} {c}) (<= {b} {d})) (<= {name} {0})) (=> (and (<= {c} {a}) (<= {d} {b})) (<= {0} {name})))", other.name),
            };
            writeln!(self.out, "(assert {text})").unwrap();
        }
    }

    /// The quotient by something that is not a number. A product divided by one of its factors tells
    /// whether it was brought back below the modulus.
    fn quotient(&mut self, a: &str, b: &str, w: u32) -> String {
        let out = self.unknown(Sort::Word(w));
        writeln!(self.out, "(assert (=> (< 0 {b}) (<= {out} {a})))").unwrap();
        if let Some([x, y, exact]) = self.exact.get(a) {
            if let Some(other) = if x == b { Some(y) } else { (y == b).then_some(x) } {
                writeln!(self.out, "(assert (=> (< 0 {b}) (ite (< {exact} {}) (= {out} {other}) (< {out} {other}))))", range(w)).unwrap();
            }
        }
        out
    }

    /// The remainder of a division by something that is not a number. What it takes from `a` is a
    /// multiple of `b`, and two of those are equal, or `b` apart, or at least twice that. This is
    /// linear, and enough for neighbours in a ring of any size.
    fn remainder(&mut self, a: &str, b: &str, w: u32) -> String {
        self.divides |= w > 16;
        // A divisor made longer goes by the name of the word, which has its own width.
        if let (true, Some(Sort::Word(w))) = (w > 16, self.sorts.get(b)) {
            self.divisors.insert((b.to_owned(), *w));
        }
        let out = self.unknown(Sort::Word(w));
        let rest = self.unknown(Sort::Word(w));
        writeln!(self.out, "(assert (and (= {a} (+ {rest} {out})) (=> (< 0 {b}) (< {out} {b})) (=> (= {b} 0) (= {out} {a}))))").unwrap();
        let known = self.multiples.entry(b.to_owned()).or_insert_with(|| vec!["0".to_owned()]);
        for other in known.iter() {
            let apart = |x: &str, y: &str| format!("(= {x} (+ {y} {b})) (<= (+ {y} {b} {b}) {x})");
            writeln!(self.out, "(assert (or (= {rest} {other}) {} {}))", apart(&rest, other), apart(other, &rest)).unwrap();
        }
        if known.len() < MULTIPLES {
            known.push(rest);
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_query_is_read_with_the_scopes_that_are_still_open() {
        let script = "(set-option :rlimit 5)\n(declare-const |a b| (_ BitVec 8))\n(push)\n(assert (= |a b| (_ bv1 8)))\n(check-sat)\n(pop)\n\
            (push)\n(assert (! (bvult (bvadd |a b| #x02) (_ bv2 8)) :named h0))\n(check-sat)\n";
        let whole = read(script).unwrap();
        assert!(!whole.script.contains("(= |a b| 1)") && whole.script.contains(":named h0"), "{}", whole.script);
        assert_eq!(whole.words.len(), 1);
        assert_eq!(whole.words[0].is("254").unwrap(), "(= |a b| (_ bv254 8))");
        assert_eq!(whole.words[0].is("256"), None);
    }

    #[test]
    fn what_has_no_integers_is_left_out() {
        assert!(read("(declare-fun f (Int) Int)").is_none());
        let arrays = "(declare-const m (Array (_ BitVec 8) (_ BitVec 8)))\n(assert (= m ((as const (Array (_ BitVec 8) (_ BitVec 8))) #x00)))\n";
        assert!(read(arrays).is_none());
        let xor = read("(declare-const a (_ BitVec 8))\n(assert (= (bvxor a a) #x01))\n").unwrap();
        assert!(xor.script.contains("unknown!0"), "{}", xor.script);
        let each = read("(define-fun m () (Array (_ BitVec 8) (_ BitVec 8)) (lambda ((k (_ BitVec 8))) (bvadd k #x01)))\n(declare-const a (_ BitVec 8))\n(assert (= (select m a) #x00))\n").unwrap();
        assert!(each.script.contains("(+ a 1)") && !each.script.contains("(select"), "{}", each.script);
        // `C * (n + 1)` is `C * n + C`, and the division tells that none of it was cut off.
        let words = "(declare-const c (_ BitVec 64))\n(declare-const n (_ BitVec 64))\n(define-fun p () (_ BitVec 64) (bvmul c n))\n\
            (define-fun m () (_ BitVec 64) (bvadd n (_ bv1 64)))\n(define-fun q () (_ BitVec 64) (bvmul c m))\n(assert (= c (bvudiv q m)))\n";
        let spread = read(words).unwrap();
        assert!(spread.script.contains("(ite (= m (+ n 1)) (+ ") && spread.script.contains("(= unknown!6 c) (< unknown!6 c)"), "{}", spread.script);
        let ring = read("(declare-const a (_ BitVec 8))\n(declare-const n (_ BitVec 8))\n(assert (= (bvurem a n) (bvurem (bvadd a #x01) n)))\n").unwrap();
        assert!(ring.script.contains("(<= (+ unknown!1 n n) unknown!3)"), "{}", ring.script);
    }

    #[test]
    fn guarded_sub_and_constant_mul_stay_linear_and_share_definitions() {
        let script = "(declare-const owe (_ BitVec 64))\n(declare-const pend (_ BitVec 64))\n(declare-const other (_ BitVec 64))\n\
            (define-fun next_owe () (_ BitVec 64) (bvsub owe (_ bv9 64)))\n\
            (define-fun raw_owe () (_ BitVec 64) (bvsub other (_ bv9 64)))\n\
            (define-fun nine_pend () (_ BitVec 64) (bvmul (_ bv9 64) pend))\n\
            (assert (bvule (_ bv9 64) owe))\n(assert (= next_owe nine_pend))\n(assert (= raw_owe nine_pend))\n";
        let whole = read(script).unwrap();
        assert!(whole.script.contains("(define-fun next_owe () Int (- owe 9))"), "{}", whole.script);
        assert!(whole.script.contains("(declare-const raw_owe Int)") && whole.script.contains("(assert (= raw_owe (ite"), "{}", whole.script);
        assert!(whole.script.contains("(< unknown!1 9)"), "{}", whole.script);
        let named = "(declare-const owe (_ BitVec 64))\n(assert (! (bvule (_ bv9 64) owe) :named h0))\n\
            (assert (! (= (bvsub owe (_ bv9 64)) (_ bv0 64)) :named h1))\n";
        let kept = read(named).unwrap();
        assert!(kept.script.contains("(ite (< rest 0)") || kept.script.contains("(ite (<= 9 owe)"), "{}", kept.script);
    }

    #[test]
    fn a_sum_of_numbers_that_fits_long_words_may_not_fit_short_ones() {
        let script = "(declare-const x (_ BitVec 8))\n(assert (bvule (_ bv200 64) (bvadd (_ bv200 64) (_ bv100 64))))\n\
            (assert (= x (bvadd (_ bv200 8) (_ bv100 8))))\n";
        let whole = read(script).unwrap();
        assert!(!whole.script.contains("(assert (< (+ 200 100) 256))"), "{}", whole.script);
    }

    #[test]
    fn a_scope_that_is_over_leaves_nothing_behind() {
        let head = "(set-option :rlimit 5)\n(declare-const x (_ BitVec 32))\n(declare-const |a (b| (_ BitVec 32))\n";
        let tail = "(assert (= (bvurem x |a (b|) x))\n(check-sat)\n";
        let plain = read(&format!("{head}{tail}")).unwrap();
        let after = read(&format!("{head}(push 1)\n(set-option :rlimit 7)\n(assert (= x x))\n(check-sat)\n(pop 1)\n{tail}")).unwrap();
        assert_eq!((&after.script, &after.flat), (&plain.script, &plain.flat));
        assert_eq!(plain.flat.lines().count(), 3, "{}", plain.flat);
        assert!(read(&format!("{head}(push 1)\n(declare-const y Bool)\n(pop 1)\n{tail}")).is_none(), "a name that is gone");
        assert!(read(&format!("{head}(pop 1)")).is_none() && read(&format!("{head}(assert true")).is_none() && read("true").is_none());
    }
}
