// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Core text, read as far as the tests need it, and sent through the door.

use antt_judge::Kernel;
use num_bigint::BigUint;
use std::collections::HashMap;

/// A node: its tag, what stands before the children, whether they are counted, and the children.
struct T(u8, Vec<Op>, bool, Vec<T>);

enum Op {
    Number(u64),
    Name(String),
    /// a number, over a parameter's place if there is one
    Level(u64, Option<u64>),
    Bytes(Vec<u8>),
}
use Op::*;

fn plain(tag: u8, kids: impl Into<Vec<T>>) -> T {
    T(tag, vec![], false, kids.into())
}

fn run(tag: u8, kids: Vec<T>) -> T {
    T(tag, vec![], true, kids)
}

fn named(tag: u8, name: &str, kids: impl Into<Vec<T>>) -> T {
    T(tag, vec![Name(name.into())], false, kids.into())
}

#[derive(Clone, Copy)]
enum Global {
    Def(u64),
    /// declaration and sort
    Data(u64, u64),
    /// declaration, place, fields, dimensions
    Con(u64, u64, usize, usize),
}

#[derive(Default)]
struct Reader<'a> {
    /// the next one last
    words: Vec<&'a str>,
    scope: Vec<&'a str>,
    levels: Vec<&'a str>,
    globals: HashMap<&'a str, Global>,
}

const ENDS: &[&str] = &[
    ")", "[", "]", "}", "⟩", "|", "↦", "=", "∧", "∨", "→", "×", "@", ";", "in", "where",
];

impl<'a> Reader<'a> {
    fn eat(&mut self, word: &str) -> bool {
        self.words.pop_if(|w| *w == word).is_some()
    }

    fn must(&mut self, word: &str) {
        assert!(self.eat(word), "{word} before {:?}", self.words.last());
    }

    fn next(&mut self) -> &'a str {
        self.words.pop().expect("a word")
    }

    fn under(&mut self, x: &'a str, read: impl FnOnce(&mut Self) -> T) -> T {
        self.scope.push(x);
        let t = read(self);
        self.scope.pop();
        t
    }

    /// x. t
    fn bound(&mut self, tag: u8, read: fn(&mut Self) -> T) -> T {
        let x = self.next();
        self.must(".");
        named(tag, x, [self.under(x, read)])
    }

    fn line(&mut self, read: fn(&mut Self) -> T) -> T {
        self.must("(");
        let t = self.bound(27, read);
        self.must(")");
        t
    }

    fn level(&mut self) -> Op {
        let bracket = self.eat("(");
        let l = self.next();
        let param = self.levels.iter().position(|x| *x == l).map(|p| p as u64);
        let n = if param.is_none() || self.eat("+") {
            let n = if param.is_some() { self.next() } else { l };
            n.parse().expect("a level")
        } else {
            0
        };
        assert!(!bracket || self.eat(")"));
        Level(n, param)
    }

    /// What names a constant, and its levels.
    fn constant(&mut self, tag: u8, ids: &[u64]) -> T {
        let mut levels = Vec::new();
        if self.words.iter().rev().nth(2) != Some(&":") && self.eat("{") {
            while !self.eat("}") {
                levels.push(self.level());
            }
        }
        let ids = ids.iter().copied().chain([levels.len() as u64]).map(Number);
        T(tag, ids.chain(levels).collect(), false, vec![])
    }

    fn cof(&mut self) -> T {
        let mut any = self.both();
        while self.eat("∨") {
            any = plain(22, [any, self.both()]);
        }
        any
    }

    fn both(&mut self) -> T {
        let one = |r: &mut Self| {
            if r.eat("(") {
                let c = r.cof();
                r.must(")");
                return c;
            }
            let a = r.atom();
            if r.eat("=") {
                plain(20, [a, r.atom()])
            } else {
                a
            }
        };
        let mut all = one(self);
        while self.eat("∧") {
            all = plain(21, [all, one(self)]);
        }
        all
    }

    /// [φ ↦ … | …], flat
    fn system(&mut self, parts: &[fn(&mut Self) -> T]) -> Vec<T> {
        let mut all = Vec::new();
        self.must("[");
        while !self.eat("]") {
            all.push(self.cof());
            self.must("↦");
            all.extend(parts.iter().map(|part| part(self)));
            self.eat("|");
        }
        all
    }

    /// (x y : A), if that comes: each name with the words of its type.
    fn binders(&mut self) -> Option<Vec<(&'a str, Vec<&'a str>)>> {
        let ahead = self.words.iter().rev().skip(1);
        let names = ahead
            .take_while(|w| !["(", ")", ":", "."].contains(w))
            .count();
        let colon = self.words.len().checked_sub(names + 2)?;
        (self.words.last() == Some(&"(") && self.words[colon] == ":").then(|| {
            let names = self.words.split_off(colon + 1);
            self.must(":");
            let (mut depth, mut at) = (1, self.words.len());
            while depth > 0 {
                at -= 1;
                depth += i32::from(self.words[at] == "(") - i32::from(self.words[at] == ")");
            }
            let ty = self.words.split_off(at);
            let names = names[..names.len() - 1].iter().rev();
            names.map(|x| (*x, ty.clone())).collect()
        })
    }

    /// The term in these words, which end with a bracket.
    fn within(&mut self, words: &[&'a str]) -> T {
        self.words.extend(words);
        let t = self.term();
        self.must(")");
        t
    }

    fn former(&mut self, x: &'a str, a: T) -> T {
        if self.eat("×") {
            let fields = [a, self.under(x, Self::term)];
            return T(8, vec![], true, fields.into());
        }
        self.eat("→");
        named(5, x, [a, self.under(x, Self::term)])
    }

    fn term(&mut self) -> T {
        if self.eat("λ") {
            if self.eat("[") {
                let c = self.cof();
                self.must("]");
                self.must(".");
                return plain(30, [c, self.under("", Self::term)]);
            }
            let mut binders = Vec::new();
            while !self.eat(".") {
                match self.binders() {
                    Some(all) => {
                        binders.extend(all.iter().map(|(x, ty)| (*x, 28 + u8::from(ty[1] == "𝔽"))))
                    }
                    None => binders.push((self.next(), 6)),
                }
            }
            self.scope.extend(binders.iter().map(|b| b.0));
            let body = self.term();
            self.scope.truncate(self.scope.len() - binders.len());
            return (binders.iter().rev()).fold(body, |t, (x, tag)| named(*tag, x, [t]));
        }
        if self.eat("let") {
            let x = self.next();
            self.must(":");
            let a = self.term();
            self.must("=");
            let t = self.term();
            self.must("in");
            return named(2, x, [a, t, self.under(x, Self::term)]);
        }
        if self.eat("⟨") {
            let x = self.next();
            self.must("⟩");
            return named(33, x, [self.under(x, Self::term)]);
        }
        if let Some(mut all) = self.binders() {
            let (x, ty) = all.pop().expect("a name");
            let doms = Vec::from_iter(all.iter().map(|(y, ty)| {
                let dom = self.within(ty);
                self.scope.push(y);
                dom
            }));
            let last = self.within(&ty);
            let end = self.former(x, last);
            self.scope.truncate(self.scope.len() - all.len());
            let doms = all.iter().zip(doms).rev();
            return doms.fold(end, |b, ((y, _), a)| named(5, y, [a, b]));
        }
        if self.words.last() == Some(&"[") {
            let close = self.words.iter().rposition(|w| ["]", "↦"].contains(w));
            if self.words[close.expect("a bracket")] == "↦" {
                return run(38, self.system(&[Self::term]));
            }
            self.must("[");
            let c = self.cof();
            self.must("]");
            return self.former("", plain(25, [c]));
        }
        let mut t = self.application();
        if self.eat("@") {
            t = run(34, vec![t, self.atom()]);
        }
        match self.words.last() {
            Some(&("→" | "×")) => self.former("", t),
            _ => t,
        }
    }

    /// Of a record or its type, after the brace. (No type names an earlier field.)
    fn fields(&mut self, tag: u8, between: &str) -> T {
        let (mut all, below) = (run(tag, vec![]), self.scope.len());
        while !self.eat("}") {
            all.1.push(Name(self.next().into()));
            self.must(between);
            all.3.push(self.term());
            self.scope.extend((tag == 8).then_some(""));
            self.eat(";");
        }
        self.scope.truncate(below);
        all
    }

    fn atoms(&mut self, n: usize) -> Vec<T> {
        (0..n).map(|_| self.atom()).collect()
    }

    fn ext(&mut self, family: T, a: T, b: T) -> T {
        let end = |tag| plain(20, [T(0, vec![Number(0)], false, vec![]), plain(tag, [])]);
        let faces = run(38, vec![end(17), a, end(18), b]);
        named(31, "i", [plain(32, [family, faces])])
    }

    fn application(&mut self) -> T {
        let tube = |r: &mut Self| r.bound(27, Self::term);
        let word = self.next();
        let mut t = match word {
            "coe" | "fcoe" => {
                let (ends, line) = (self.atoms(2), self.line(Self::term));
                let kids = ends.into_iter().chain([line, self.atom()]);
                plain(39 + u8::from(word == "fcoe"), Vec::from_iter(kids))
            }
            "tcoe" => {
                let sort = |r: &mut Self| run(50, r.atoms(2));
                let (ends, line) = (self.atoms(2), self.line(sort));
                self.must("⟨");
                let index = self.term();
                self.must("⟩");
                run(
                    41,
                    ends.into_iter().chain([line, self.atom(), index]).collect(),
                )
            }
            "hcom" | "cap" | "box" => {
                let front = self.atoms(3);
                let (tag, faces) = match word {
                    "box" => (46, self.system(&[|r| r.line(Self::term), Self::atom])),
                    _ => (if word == "cap" { 47 } else { 42 }, self.system(&[tube])),
                };
                run(
                    tag,
                    front
                        .into_iter()
                        .chain([self.atom()])
                        .chain(faces)
                        .collect(),
                )
            }
            "V" => plain(43, self.atoms(4)),
            "vin" => run(44, self.atoms(6)),
            "vproj" => run(45, self.atoms(5)),
            "the" => plain(3, self.atoms(2)),
            "\\nat" => {
                let n: BigUint = self.next().parse().expect("a numeral");
                let bytes = if n == BigUint::ZERO {
                    vec![]
                } else {
                    n.to_bytes_le()
                };
                T(48, vec![Bytes("nat".into()), Bytes(bytes)], false, vec![])
            }
            "in_s" => plain(36, [self.atom()]),
            "Sub" => {
                let base = self.atom();
                plain(
                    35,
                    Vec::from_iter([base].into_iter().chain(self.system(&[Self::term]))),
                )
            }
            "Path" => {
                let [family, a, b] = [(); 3].map(|()| self.under("", Self::atom));
                self.ext(family, a, b)
            }
            "PathP" | "Ext" => {
                let family = self.line(Self::term).3.pop().expect("a family");
                if word == "Ext" {
                    let faces = run(38, self.system(&[]));
                    return named(31, "i", [plain(32, [family, faces])]);
                }
                let [a, b] = [(); 2].map(|()| self.under("", Self::atom));
                self.ext(family, a, b)
            }
            "Type" => T(4, vec![self.level()], false, vec![]),
            "record" => {
                self.must("{");
                self.fields(9, "=")
            }
            "elim" => match self.globals[self.words.pop().expect("a sort")] {
                Global::Data(d, sort) => self.constant(13, &[d, sort]),
                _ => panic!("a sort"),
            },
            _ => match self
                .globals
                .get(word)
                .filter(|_| !self.scope.contains(&word))
            {
                Some(&Global::Con(d, c, fields @ 1.., 0)) => {
                    T(12, vec![Number(d), Number(c)], true, self.atoms(fields))
                }
                _ => {
                    self.words.push(word);
                    self.atom()
                }
            },
        };
        while self.words.last().is_some_and(|w| !ENDS.contains(w)) {
            t = plain(7, [t, self.atom()]);
        }
        t
    }

    fn atom(&mut self) -> T {
        let word = self.next();
        let local = self.scope.iter().rev().position(|x| *x == word);
        let mut t = match (word, local) {
            ("(", _) => self.within(&[]),
            (_, Some(ix)) => T(0, vec![Number(ix as u64)], false, vec![]),
            ("𝕀", _) => plain(16, []),
            ("0", _) => plain(17, []),
            ("1", _) => plain(18, []),
            ("𝔽", _) => plain(19, []),
            ("⊤", _) => plain(23, []),
            ("*", _) => plain(26, []),
            ("Υ", _) => match self.globals[self.words.pop().expect("a symbol")] {
                Global::Def(p) => T(49, vec![Number(p)], false, vec![]),
                _ => panic!("a symbol"),
            },
            ("{", _) => self.fields(8, ":"),
            _ => match *self.globals.get(word).expect(word) {
                Global::Def(d) => self.constant(1, &[d]),
                Global::Data(d, sort) => self.constant(11, &[d, sort]),
                Global::Con(d, c, _, 0) => T(12, vec![Number(d), Number(c)], true, vec![]),
                Global::Con(d, c, ..) => self.constant(14, &[d, c]),
            },
        };
        while let Some(label) = self.words.pop_if(|w| w.len() > 1 && w.starts_with('.')) {
            t = T(10, vec![Name(label[1..].into())], false, vec![t]);
        }
        t
    }

    /// Binders in brackets; they stay in scope.
    fn telescope(&mut self) -> Vec<(&'a str, T)> {
        let mut all = Vec::new();
        while let Some(some) = self.binders() {
            for (x, ty) in some {
                all.push((x, self.within(&ty)));
                self.scope.push(x);
            }
        }
        all
    }

    /// What stands before each arrow, and what is last. What `binds` stays in scope.
    fn arrows(&mut self, binds: impl Fn(&T) -> bool) -> (Vec<(&'a str, T)>, T) {
        let mut all = Vec::new();
        loop {
            let some = self.binders().unwrap_or(vec![("_", vec![])]);
            for (x, ty) in some {
                let t = if ty.is_empty() {
                    self.application()
                } else {
                    self.within(&ty)
                };
                if ty.is_empty() && self.words.last() != Some(&"→") {
                    return (all, t);
                }
                self.scope.extend(binds(&t).then_some(x));
                all.push((x, t));
            }
            self.must("→");
        }
    }
}

/// The domains of a type, and the sort and arguments in which it ends, if that is a sort of declaration `d`.
fn own(t: &T, d: u64) -> Option<(Vec<&T>, u64, Vec<&T>)> {
    match (t.0, &t.1[..]) {
        (11, &[Number(e), Number(sort), ..]) if e == d => Some((vec![], sort, vec![])),
        (5 | 7, _) => {
            let (mut doms, sort, mut args) = own(&t.3[usize::from(t.0 == 5)], d)?;
            match t.0 {
                5 => doms.insert(0, &t.3[0]),
                _ => args.push(&t.3[1]),
            }
            Some((doms, sort, args))
        }
        _ => None,
    }
}

fn put(out: &mut Vec<u8>, mut n: u64) {
    while n >= 128 {
        out.push(n as u8 | 128);
        n >>= 7;
    }
    out.push(n as u8);
}

fn text(out: &mut Vec<u8>, s: &str) {
    put(out, s.len() as u64);
    out.extend(s.as_bytes());
}

fn level(out: &mut Vec<u8>, n: u64, param: Option<u64>) {
    match param {
        None => [n, 0].into_iter().for_each(|n| put(out, n)),
        Some(p) => [0, 1, p, n].into_iter().for_each(|n| put(out, n)),
    }
}

/// A part's nodes, and how many names and levels the door has been told. Each is told anew.
#[derive(Default)]
struct Writer {
    nodes: Vec<u8>,
    count: u64,
    told: [u64; 2],
}

impl Writer {
    fn op(&mut self, op: &Op) {
        if matches!(op, Name(_) | Level(..)) {
            let list = usize::from(matches!(op, Level(..)));
            put(&mut self.nodes, self.told[list]);
            self.told[list] += 1;
        }
        match op {
            Number(n) => put(&mut self.nodes, *n),
            Name(s) => text(&mut self.nodes, s),
            Level(n, param) => level(&mut self.nodes, *n, *param),
            Bytes(bytes) => {
                put(&mut self.nodes, bytes.len() as u64);
                self.nodes.extend(bytes);
            }
        }
    }

    fn node(&mut self, T(tag, ops, counted, kids): &T) -> u64 {
        let kids = Vec::from_iter(kids.iter().map(|kid| self.node(kid)));
        let (first, last) = match tag {
            8 | 9 => (&[][..], &[][..]),
            10 => (&[][..], &ops[..]),
            _ => (&ops[..], &[][..]),
        };
        self.nodes.push(*tag);
        first.iter().for_each(|op| self.op(op));
        if *counted {
            put(&mut self.nodes, kids.len() as u64);
        }
        for (k, kid) in kids.into_iter().enumerate() {
            if matches!(tag, 8 | 9) {
                self.op(ops.get(k).unwrap_or(&Name(k.to_string())));
            }
            put(&mut self.nodes, self.count - kid);
        }
        last.iter().for_each(|op| self.op(op));
        self.count += 1;
        self.count - 1
    }

    fn list(&mut self, out: &mut Vec<u8>, all: &[&T]) {
        put(out, all.len() as u64);
        all.iter().for_each(|t| put(out, self.node(t)));
    }

    fn tele(&mut self, out: &mut Vec<u8>, all: &[(&str, T)]) {
        put(out, all.len() as u64);
        for (x, t) in all {
            text(out, x);
            put(out, self.node(t));
        }
    }
}

fn words(text: &str) -> String {
    let text = text.replace(". ", " . ").replace(".\n", " . ");
    let mut parts = text.split('.');
    let first = parts.next().unwrap_or_default().to_string();
    let text = parts.fold(first, |t, more| match t.ends_with("Prim") {
        true => format!("{t}.{more}"),
        false => format!("{t} .{more}"),
    });
    let spaced = |t: String, c| t.replace(c, &format!(" {c} "));
    "()[]{}⟨⟩;".chars().fold(text, spaced)
}

/// The answer's first byte for each item, within so many steps and bytes. Blank lines part the items.
pub fn answers(file: &str, steps: u64, bytes: u64) -> Vec<(String, u8)> {
    let items = file.split("\n\n").filter(|item| !item.starts_with("--"));
    let items = items.filter(|item| !item.trim().is_empty());
    let items = Vec::from_iter(items.map(|item| words(&(item.trim().to_string() + "\n"))));
    let (mut r, mut w, mut door) = (
        Reader::default(),
        Writer::default(),
        Kernel::open().connect(),
    );
    let mut send = |part: &[u8]| {
        let (mut frame, mut answer) = (vec![], vec![]);
        [steps, bytes].into_iter().for_each(|n| put(&mut frame, n));
        frame.extend(part);
        assert!(
            door.exchange(&frame, 0, &mut answer),
            "{}",
            String::from_utf8_lossy(&answer)
        );
        answer[0]
    };
    for (id, name) in (0..).zip(["Prim.Fiber", "Prim.IsContr", "Prim.Equiv"]) {
        let mut part = vec![0, id];
        text(&mut part, name);
        assert_eq!(send(&part), 0);
        r.globals.insert(name, Global::Def(id.into()));
    }
    let mut all = Vec::new();
    for (id, item) in (3..).zip(&items) {
        let first = item.split(' ').next().expect("a word");
        let data = first == "data";
        let kind = ["", "axiom", "sealed", "symbol"]
            .iter()
            .position(|it| *it == first);
        if first == "native" {
            // the sort of `nat`, or its operation of this number
            let mut part = vec![];
            match (Vec::from_iter(item.split_whitespace()), &mut part) {
                (w, part) if let Global::Data(d, _) = r.globals[w[1]] => {
                    part.extend([6, 3, b'n', b'a', b't', d as u8])
                }
                (w, part) => {
                    let Global::Def(d) = r.globals[w[1]] else {
                        panic!("a definition")
                    };
                    part.extend([
                        7,
                        3,
                        b'n',
                        b'a',
                        b't',
                        w[2].parse().expect("a number"),
                        d as u8,
                    ])
                }
            }
            assert_eq!(send(&part), 0);
            continue;
        }
        let name = item
            .split_whitespace()
            .nth((data || kind.is_some()).into())
            .expect("a name");
        let (head, rest) = match data {
            true => item.split_once("where\n").expect("constructors"),
            false => item
                .split_once(&format!("\n{name} ="))
                .unwrap_or((item, "")),
        };
        let read = |r: &mut Reader<'_>| r.words.is_empty().then_some(()).expect("all is read");
        r.words = head.split_whitespace().rev().collect();
        r.words
            .truncate(r.words.len() - 1 - usize::from(data || kind.is_some()));
        (r.scope, r.levels, w.nodes, w.count) = (vec![], vec![], vec![], 0);
        if r.eat("{") {
            while !r.eat("}") {
                let l = r.next();
                r.levels.push(l);
            }
        }
        let mut after = Vec::new();
        put(&mut after, r.levels.len() as u64);
        r.levels.iter().for_each(|l| text(&mut after, l));
        if data {
            let mut sorts = vec![name];
            while r.eat("|") {
                sorts.push(r.next());
            }
            let params = r.telescope();
            r.must(":");
            let (indices, universe) = r.arrows(|_| true);
            let [Level(n, param)] = universe.1[..] else {
                unreachable!()
            };
            level(&mut after, n, param);
            w.tele(&mut after, &params);
            after.push(sorts.len() as u8);
            for (sort, name) in (0..).zip(sorts) {
                w.tele(&mut after, &indices);
                r.globals.insert(name, Global::Data(id, sort));
            }
            let cons = Vec::from_iter(rest.lines().filter(|l| !l.trim().is_empty()));
            put(&mut after, cons.len() as u64);
            for (place, con) in (0..).zip(cons) {
                r.scope.truncate(params.len());
                r.words = con.split_whitespace().rev().collect();
                let con = r.next();
                r.must(":");
                let (mut fields, target) = r.arrows(|t| t.0 != 16 && own(t, id).is_none());
                let dims = fields.extract_if(.., |f| f.1.0 == 16).map(|f| f.0);
                let dims = Vec::from_iter(dims);
                r.scope.truncate(params.len());
                r.scope
                    .extend(fields.iter().map(|f| f.0).chain(dims.clone()));
                let faces = if dims.is_empty() {
                    vec![]
                } else {
                    r.system(&[Reader::term])
                };
                put(&mut after, fields.len() as u64);
                for (x, t) in fields
                    .iter()
                    .map(|(x, t)| (Some(x), t))
                    .chain([(None, &target)])
                {
                    let own = own(t, id);
                    if let Some(x) = x {
                        after.push(own.is_some().into());
                        text(&mut after, x);
                    }
                    let Some((doms, sort, args)) = own else {
                        put(&mut after, w.node(t));
                        continue;
                    };
                    after.extend(x.map(|_| doms.len() as u8));
                    for dom in doms {
                        text(&mut after, "_");
                        put(&mut after, w.node(dom));
                    }
                    after.push(sort as u8);
                    w.list(&mut after, &args[params.len()..]);
                }
                put(&mut after, dims.len() as u64);
                dims.iter().for_each(|i| text(&mut after, i));
                w.list(&mut after, &Vec::from_iter(&faces));
                r.globals
                    .insert(con, Global::Con(id, place, fields.len(), dims.len()));
                read(&mut r);
            }
        } else {
            let ty = if r.eat(":") { r.term() } else { plain(23, []) };
            read(&mut r);
            [id, kind.unwrap_or(0) as u64, w.node(&ty)]
                .into_iter()
                .for_each(|n| put(&mut after, n));
            if kind.is_none() {
                r.words = rest.split_whitespace().rev().collect();
                let body = r.term();
                read(&mut r);
                put(&mut after, w.node(&body));
            }
            r.globals.insert(name, Global::Def(id));
        }
        let mut part = vec![1 + u8::from(data)];
        [id, w.count].into_iter().for_each(|n| put(&mut part, n));
        all.push((
            name.to_string(),
            send(&[&part[..], &w.nodes, &after].concat()),
        ));
    }
    all
}
