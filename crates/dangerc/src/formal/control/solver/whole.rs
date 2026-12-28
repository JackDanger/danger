//! Reads a query over words as one over integers, where order and sums need no bits.
//!
//! A word becomes an integer below its modulus, and each sum is brought back below it. Whatever
//! has no such reading becomes a fresh value that is only known to be in range. So the integers
//! allow every model of the words and perhaps more: if they allow none, neither do the words, and
//! what they do allow is tried on the words before anything believes it.

use std::collections::HashMap;
use std::fmt::Write as _;

#[derive(Debug, Clone, PartialEq)]
enum Node {
    Atom(String),
    List(Vec<Node>),
}

impl Node {
    fn atom(&self) -> &str {
        if let Node::Atom(a) = self {
            a
        } else {
            ""
        }
    }

    fn list(&self) -> &[Node] {
        if let Node::List(l) = self {
            l
        } else {
            &[]
        }
    }

    fn text(&self) -> String {
        match self {
            Node::Atom(a) => a.clone(),
            Node::List(l) => format!(
                "({})",
                l.iter().map(Node::text).collect::<Vec<_>>().join(" ")
            ),
        }
    }
}

fn parse(text: &str) -> Option<Vec<Node>> {
    let bytes = text.as_bytes();
    let mut open: Vec<Vec<Node>> = vec![Vec::new()];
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
                open.last_mut()?.push(Node::Atom(text[k..=end].to_owned()));
                k = end;
            }
            _ => {
                let end = k + bytes[k..]
                    .iter()
                    .position(|b| b.is_ascii_whitespace() || matches!(b, b'(' | b')'))
                    .unwrap_or(bytes.len() - k);
                open.last_mut()?.push(Node::Atom(text[k..end].to_owned()));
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
    /// The widths of the index and of the element, which is a truth value if it has none.
    Array(u32, Option<u32>),
}

fn sort(n: &Node) -> Option<Sort> {
    if n.atom() == "Bool" {
        return Some(Sort::Bool);
    }
    match n.list() {
        [_, name, w] if name.atom() == "BitVec" => w
            .atom()
            .parse()
            .ok()
            .filter(|w| (1..=64).contains(w))
            .map(Sort::Word),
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
        Sort::Word(_) => "Int",
        Sort::Array(_, Some(_)) => "(Array Int Int)",
        Sort::Array(_, None) => "(Array Int Bool)",
    }
}

fn range(w: u32) -> u128 {
    1 << w
}

fn value(n: &Node) -> Option<(u128, u32)> {
    match n {
        Node::Atom(a) => {
            let (digits, base, bits) = a
                .strip_prefix("#x")
                .map(|d| (d, 16, 4))
                .or_else(|| a.strip_prefix("#b").map(|d| (d, 2, 1)))?;
            Some((
                u128::from_str_radix(digits, base).ok()?,
                digits.len() as u32 * bits,
            ))
        }
        Node::List(l) => match &l[..] {
            [under, v, w] if under.atom() == "_" => Some((
                v.atom().strip_prefix("bv")?.parse().ok()?,
                w.atom().parse().ok()?,
            )),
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
            None => {
                matches!(value, "true" | "false").then(|| format!("(= {} {value})", self.given))
            }
            Some(w) => {
                let n: u128 = value.parse().ok().filter(|n| *n < range(w))?;
                Some(format!("(= {} (_ bv{n} {w}))", self.given))
            }
        }
    }
}

#[derive(Default)]
struct Reader {
    sorts: HashMap<String, Sort>,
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
    given: HashMap<String, (String, Node)>,
    /// The one name that stands for an index while what it holds is read.
    bound: Option<(String, Read)>,
    divides: bool,
}

/// Each multiple of one divisor is compared with every other, so there is a limit to them.
const MULTIPLES: usize = 16;

pub struct Whole {
    pub script: String,
    pub words: Vec<Word>,
    /// It divides long words by one that is not a number, which takes far too many bits to try.
    pub divides: bool,
}

/// `script`, which holds every command since the last reset, over integers. None if it uses a
/// command with no such reading.
pub fn read(script: &str) -> Option<Whole> {
    let mut scopes: Vec<Vec<Node>> = vec![Vec::new()];
    for command in parse(script)? {
        match command.list().first().map_or("", Node::atom) {
            "push" => scopes.push(Vec::new()),
            "pop" => {
                let done = scopes.pop()?;
                if done.iter().any(|c| c.list()[0].atom() != "assert") {
                    return None;
                }
            }
            "declare-const" | "define-fun" | "assert" => scopes.last_mut()?.push(command),
            "set-option" if command.list().get(1).is_some_and(|o| o.atom() != ":rlimit") => {
                scopes.last_mut()?.push(command)
            }
            "set-option" | "check-sat" | "check-sat-using" | "get-info" | "get-value"
            | "get-unsat-core" | "echo" => {}
            _ => return None,
        }
    }
    let mut r = Reader::default();
    for command in scopes.iter().flatten() {
        r.command(command.list())?;
    }
    (!(r.compared && r.even)).then_some(Whole {
        script: r.out,
        words: r.words,
        divides: r.divides,
    })
}

impl Reader {
    fn command(&mut self, c: &[Node]) -> Option<()> {
        match (c[0].atom(), c) {
            ("set-option", _) => writeln!(self.out, "{}", Node::List(c.to_vec()).text()).ok(),
            ("declare-const", [_, name, s]) => {
                let (name, s) = (name.atom().to_owned(), sort(s)?);
                self.declare(&name, s);
                if let Sort::Bool | Sort::Word(_) = s {
                    let width = if let Sort::Word(w) = s { Some(w) } else { None };
                    self.words.push(Word {
                        given: name.clone(),
                        whole: name.clone(),
                        width,
                    });
                }
                self.sorts.insert(name, s);
                Some(())
            }
            ("define-fun", [_, name, _, s, body]) => {
                let (name, s) = (name.atom().to_owned(), sort(s)?);
                if let [lambda, over, holds] = body.list() {
                    if let ("lambda", [over]) = (lambda.atom(), over.list()) {
                        self.given.insert(
                            name.clone(),
                            (over.list().first()?.atom().to_owned(), holds.clone()),
                        );
                    }
                }
                match self.expr(body) {
                    Some((text, is)) if is == s => {
                        writeln!(self.out, "(define-fun {name} () {} {text})", written(s)).ok()?
                    }
                    Some(_) => return None,
                    None => self.declare(&name, s),
                }
                if body.list().first().is_some_and(|op| op.atom() == "select") {
                    let width = if let Sort::Word(w) = s { Some(w) } else { None };
                    self.words.push(Word {
                        given: name.clone(),
                        whole: name.clone(),
                        width,
                    });
                }
                self.sorts.insert(name, s);
                Some(())
            }
            ("assert", [_, what]) => {
                let (what, named) = match what.list() {
                    [bang, what, key, name] if bang.atom() == "!" && key.atom() == ":named" => {
                        (what, Some(name.atom()))
                    }
                    _ => (what, None),
                };
                let text = match self.expr(what) {
                    Some((text, Sort::Bool)) => text,
                    Some(_) => return None,
                    None => self.unknown(Sort::Bool),
                };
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
            writeln!(
                self.out,
                "(assert (and (<= 0 {text}) (< {text} {})))",
                range(w)
            )
            .unwrap();
        }
    }

    /// A value about which only its range is known.
    fn unknown(&mut self, s: Sort) -> String {
        let name = format!("unknown!{}", self.fresh);
        self.fresh += 1;
        self.declare(&name, s);
        name
    }

    fn expr(&mut self, e: &Node) -> Option<Read> {
        if let Some((n, w)) = value(e) {
            return ((1..=64).contains(&w) && n < range(w)).then(|| (n.to_string(), Sort::Word(w)));
        }
        let l = match e {
            Node::Atom(a) if a == "true" || a == "false" => return Some((a.clone(), Sort::Bool)),
            Node::Atom(a) => {
                return self
                    .bound
                    .iter()
                    .find(|b| b.0 == *a)
                    .map(|b| b.1.clone())
                    .or_else(|| self.sorts.get(a).map(|s| (a.clone(), *s)))
            }
            Node::List(l) => l,
        };
        let (op, rest) = l.split_first()?;
        if let [head, same, s] = op.list() {
            if (head.atom(), same.atom()) == ("as", "const") {
                let Sort::Array(i, elem) = sort(s)? else {
                    return None;
                };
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
            if let Some((name, holds)) = self.given.get(array).cloned() {
                let index = self.expr(index)?;
                let outer = self.bound.replace((name, index));
                let read = self.expr(&holds);
                self.bound = outer;
                return read;
            }
        }
        let args: Vec<Read> = rest.iter().map(|a| self.expr(a)).collect::<Option<_>>()?;
        self.apply(op, &args)
    }

    fn apply(&mut self, op: &Node, args: &[Read]) -> Option<Read> {
        let texts = || {
            args.iter()
                .map(|a| a.0.as_str())
                .collect::<Vec<_>>()
                .join(" ")
        };
        if let [_, name, by @ ..] = op.list() {
            let [(x, Sort::Word(w))] = args else {
                return None;
            };
            let by: Vec<u32> = by
                .iter()
                .map(|n| n.atom().parse().ok())
                .collect::<Option<_>>()?;
            return match (name.atom(), &by[..]) {
                ("zero_extend", [more]) if w + more <= 64 => {
                    Some((x.clone(), Sort::Word(w + more)))
                }
                ("sign_extend", [more]) if w + more <= 64 => {
                    let gap = range(w + more) - range(*w);
                    Some((
                        format!("(ite (< {x} {}) {x} (+ {x} {gap}))", range(w - 1)),
                        Sort::Word(w + more),
                    ))
                }
                ("extract", [high, 0]) if high < w => Some((
                    format!("(mod {x} {})", range(high + 1)),
                    Sort::Word(high + 1),
                )),
                _ => None,
            };
        }
        let op = op.atom();
        match (op, args) {
            ("and" | "or" | "not" | "=>", _) if args.iter().all(|a| a.1 == Sort::Bool) => {
                Some((format!("({op} {})", texts()), Sort::Bool))
            }
            ("=", [a, b]) if a.1 == b.1 => {
                self.compared |= matches!(a.1, Sort::Array(..));
                Some((format!("(= {} {})", a.0, b.0), Sort::Bool))
            }
            ("ite", [c, a, b]) if c.1 == Sort::Bool && a.1 == b.1 => {
                Some((format!("(ite {})", texts()), a.1))
            }
            ("select", [(a, Sort::Array(i, elem)), (k, Sort::Word(w))]) if i == w => {
                let text = format!("(select {a} {k})");
                let s = elem.map_or(Sort::Bool, Sort::Word);
                self.bounded(&text, s);
                Some((text, s))
            }
            ("store", [(_, Sort::Array(i, elem)), (_, Sort::Word(w)), (_, s)])
                if i == w && *s == elem.map_or(Sort::Bool, Sort::Word) =>
            {
                Some((format!("(store {})", texts()), Sort::Array(*i, *elem)))
            }
            (_, [(a, Sort::Word(w)), (b, Sort::Word(v))]) if v == w => self.words(op, a, b, *w),
            _ => None,
        }
    }

    fn words(&mut self, op: &str, a: &str, b: &str, w: u32) -> Option<Read> {
        let (all, half) = (range(w), range(w - 1));
        let number = |t: &str| t.parse::<u128>().ok();
        let signed = |t: &str| format!("(ite (< {t} {half}) {t} (- {t} {all}))");
        let text = match (op, number(a), number(b)) {
            ("bvult", ..) => return Some((format!("(< {a} {b})"), Sort::Bool)),
            ("bvule", ..) => return Some((format!("(<= {a} {b})"), Sort::Bool)),
            ("bvslt", ..) => return Some((format!("(< {} {})", signed(a), signed(b)), Sort::Bool)),
            ("bvsle", ..) => {
                return Some((format!("(<= {} {})", signed(a), signed(b)), Sort::Bool))
            }
            ("bvadd", ..) => {
                format!("(let ((sum (+ {a} {b}))) (ite (< sum {all}) sum (- sum {all})))")
            }
            ("bvsub", ..) => {
                format!("(let ((rest (- {a} {b}))) (ite (< rest 0) (+ rest {all}) rest))")
            }
            ("bvmul", Some(_), _) | ("bvmul", _, Some(_)) => format!("(mod (* {a} {b}) {all})"),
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

    /// The remainder of a division by something that is not a number. What it takes from `a` is a
    /// multiple of `b`, and two of those are equal, or `b` apart, or at least twice that. This is
    /// linear, and enough for neighbours in a ring of any size.
    fn remainder(&mut self, a: &str, b: &str, w: u32) -> String {
        self.divides |= w > 16;
        let out = self.unknown(Sort::Word(w));
        let rest = self.unknown(Sort::Word(w));
        writeln!(self.out, "(assert (and (= {a} (+ {rest} {out})) (=> (< 0 {b}) (< {out} {b})) (=> (= {b} 0) (= {out} {a}))))").unwrap();
        let known = self
            .multiples
            .entry(b.to_owned())
            .or_insert_with(|| vec!["0".to_owned()]);
        for other in known.iter() {
            let apart = |x: &str, y: &str| format!("(= {x} (+ {y} {b})) (<= (+ {y} {b} {b}) {x})");
            writeln!(
                self.out,
                "(assert (or (= {rest} {other}) {} {}))",
                apart(&rest, other),
                apart(other, &rest)
            )
            .unwrap();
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
        assert!(
            !whole.script.contains("(= |a b| 1)") && whole.script.contains(":named h0"),
            "{}",
            whole.script
        );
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
        assert!(
            each.script.contains("(+ a 1)") && !each.script.contains("(select"),
            "{}",
            each.script
        );
        let ring = read("(declare-const a (_ BitVec 8))\n(declare-const n (_ BitVec 8))\n(assert (= (bvurem a n) (bvurem (bvadd a #x01) n)))\n").unwrap();
        assert!(
            ring.script.contains("(<= (+ unknown!1 n n) unknown!3)"),
            "{}",
            ring.script
        );
    }
}
