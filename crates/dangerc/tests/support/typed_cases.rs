//! Random expressions and functions over integers of every width, whose results `rustc` gives.

use crate::programs::Rng;

pub const TYPES: [&str; 12] = ["u8", "i8", "u16", "i16", "u32", "i32", "u64", "i64", "usize", "isize", "u128", "i128"];

/// How many inputs each case has.
pub const ROWS: usize = 4;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Out {
    /// A literal of the case's type.
    Value(String),
    Overflow,
    Panic,
}

#[derive(Clone, Debug)]
pub struct Case {
    /// `fn NAME(mut x: T, mut y: U) -> R { .. }`, with `NAME` for its name.
    pub function: String,
    pub inputs: [&'static str; 2],
    pub output: &'static str,
    pub rows: Vec<[String; 2]>,
}

pub fn bits(ty: &str) -> usize {
    ty.trim_start_matches(['u', 'i']).parse().unwrap_or(64)
}

fn signed(ty: &str) -> bool {
    ty.starts_with('i')
}

/// A literal of `ty`, most often one at which its arithmetic changes.
fn edge(rng: &mut Rng, ty: &str) -> String {
    let small = |n: usize| format!("{n}{ty}");
    match rng.below(if signed(ty) { 12 } else { 8 }) {
        0 => format!("{ty}::MAX"),
        1 => format!("{ty}::MIN"),
        2 => format!("({ty}::MAX - 1)"),
        3 => format!("({ty}::MAX / {})", 2 + rng.below(3)),
        4 => small(bits(ty).min(100)),
        5 => small(bits(ty).min(100) - 1),
        8 => format!("({ty}::MIN + 1)"),
        9..=11 => format!("(-{})", small(1 + rng.below(9))),
        _ => small(rng.below(10)),
    }
}

struct Writer<'r> {
    rng: &'r mut Rng,
    types: Vec<&'static str>,
    /// Names with their types, and whether each may be assigned.
    names: Vec<(String, &'static str, bool)>,
    output: &'static str,
    fresh: usize,
}

impl Writer<'_> {
    fn ty(&mut self) -> &'static str {
        self.rng.pick(&self.types)
    }

    fn named(&mut self, ty: &str, assigned: bool) -> Option<String> {
        // A later name hides an earlier one that is the same.
        let seen = |k: usize| !self.names[k + 1..].iter().any(|n| n.0 == self.names[k].0);
        let all: Vec<String> = (0..self.names.len()).filter(|k| seen(*k)).map(|k| &self.names[k]).filter(|n| n.1 == ty && (n.2 || !assigned)).map(|n| n.0.clone()).collect();
        (!all.is_empty()).then(|| all[self.rng.below(all.len())].clone())
    }

    fn leaf(&mut self, ty: &'static str) -> String {
        match self.named(ty, false) {
            Some(name) if self.rng.chance(65) => name,
            // Rust takes the type of a bare literal from what stands beside it.
            _ if self.rng.chance(30) => self.rng.below(8).to_string(),
            _ => edge(self.rng, ty),
        }
    }

    /// What a method may be called on, whose type must be plain.
    fn receiver(&mut self, ty: &'static str, depth: usize) -> String {
        match self.named(ty, false) {
            Some(name) if self.rng.chance(60) => name,
            _ if depth > 0 && self.rng.chance(50) => format!("(({}) as {ty})", self.value(ty, depth - 1)),
            _ => edge(self.rng, ty),
        }
    }

    fn condition(&mut self, depth: usize) -> String {
        let ty = self.ty();
        if depth > 0 && self.rng.chance(30) {
            let (a, op, b) = (self.condition(depth - 1), self.rng.pick(&["&&", "||"]), self.condition(depth - 1));
            return format!("({a} {op} {b})");
        }
        if self.rng.chance(12) {
            if let Some(name) = self.named(ty, true) {
                let (value, than) = (self.leaf(ty), edge(self.rng, ty));
                return format!("{{ {name} = {value}; {name} != {than} }}");
            }
        }
        if self.rng.chance(10) {
            return format!("!{}", self.condition(0));
        }
        let (a, b) = (self.receiver(ty, depth), self.value(ty, depth.saturating_sub(1)));
        format!("({a} {} {b})", self.rng.pick(&["<", "<=", ">", ">=", "==", "!="]))
    }

    fn value(&mut self, ty: &'static str, depth: usize) -> String {
        if depth == 0 || self.rng.chance(15) {
            return self.leaf(ty);
        }
        let d = depth - 1;
        match self.rng.below(24) {
            0..=5 => {
                let (a, op, b) = (self.value(ty, d), self.rng.pick(&["+", "-", "*", "/", "%", "&", "|", "^"]), self.value(ty, d));
                // Half stand without brackets, so that precedence decides.
                if self.rng.chance(50) { format!("({a} {op} {b})") } else { format!("({a} {op} {b} {} {})", self.rng.pick(&["+", "-", "*", "&", "|", "^"]), self.leaf(ty)) }
            }
            6..=8 => {
                let (a, op) = (self.receiver(ty, d), self.rng.pick(&["<<", ">>"]));
                let by = if self.rng.chance(60) { self.rng.below(bits(ty)).to_string() } else { let by = self.ty(); self.receiver(by, 0) };
                format!("({a} {op} {by})")
            }
            9 => format!("(!{})", self.receiver(ty, d)),
            10 if signed(ty) => format!("(-{})", self.receiver(ty, d)),
            10..=13 => {
                let from = self.ty();
                format!("({} as {ty})", self.receiver(from, d))
            }
            14 => format!("(if {} {{ {} }} else {{ {} }})", self.condition(d), self.value(ty, d), self.value(ty, d)),
            15 => {
                let on = self.ty();
                let (on, a, guard, b, c) = (self.receiver(on, 0), self.value(ty, d), self.condition(0), self.value(ty, d), self.value(ty, d));
                format!("(match {on} {{ 0 => {a}, 1 | 2 if {guard} => {b}, _ => {c} }})")
            }
            16 => match self.named(ty, true) {
                Some(name) => format!("{{ {name} = {}; {name} }}", self.value(ty, d)),
                None => self.leaf(ty),
            },
            17 => {
                let (a, b, c) = (self.receiver(ty, 0), self.value(ty, d), self.leaf(ty));
                let at = self.receiver("usize", 0);
                format!("[{a}, {b}, {c}][({at}) % 3]")
            }
            _ => self.method(ty, d),
        }
    }

    fn method(&mut self, ty: &'static str, depth: usize) -> String {
        let on = self.receiver(ty, depth);
        let arg = self.value(ty, depth);
        let by = if self.rng.chance(70) { self.rng.below(bits(ty)).to_string() } else { edge(self.rng, "u32") };
        let op = self.rng.pick(&["add", "sub", "mul"]);
        // What every part knows comes most often, or a case seldom has nothing that one of them refuses.
        let all = if self.rng.chance(75) { 8 } else if signed(ty) { 17 } else { 14 };
        match self.rng.below(all) {
            0 | 1 => format!("{on}.wrapping_{op}({arg})"),
            2 | 3 => format!("{on}.saturating_{op}({arg})"),
            4 => format!("{on}.checked_{op}({arg}).unwrap_or({})", self.leaf(ty)),
            5 => format!("{on}.overflowing_{op}({arg}).0"),
            6 => format!("{on}.{}({arg})", self.rng.pick(&["min", "max"])),
            7 => {
                let (low, high) = (edge(self.rng, ty), edge(self.rng, ty));
                format!("{on}.clamp({low}, {high})")
            }
            8 => format!("{on}.rotate_{}({by})", self.rng.pick(&["left", "right"])),
            9 => format!("({on}.{}() as {ty})", self.rng.pick(&["trailing_zeros", "leading_zeros", "count_ones"])),
            10 => format!("{on}.checked_{}({arg}).unwrap_or({})", self.rng.pick(&["div", "rem"]), self.leaf(ty)),
            11 => format!("{on}.{}({})", self.rng.pick(&["pow", "wrapping_pow", "saturating_pow"]), self.rng.below(5)),
            12 => format!("{on}.wrapping_{}({by})", self.rng.pick(&["shl", "shr"])),
            13 => format!("{on}.{}({arg})", self.rng.pick(&["rem_euclid", "div_euclid"])),
            14 => format!("{on}.{}()", self.rng.pick(&["abs", "signum", "wrapping_abs"])),
            15 => format!("{on}.checked_neg().unwrap_or({})", self.leaf(ty)),
            _ => format!("({on}.unsigned_abs() as {ty})"),
        }
    }

    fn statement(&mut self, depth: usize, looped: bool) -> String {
        let ty = self.ty();
        let Some(name) = self.named(ty, true) else {
            return format!("if {} {{ return {}; }}", self.condition(1), self.value(self.output, 1));
        };
        match self.rng.below(12) {
            0..=2 => format!("{name} = {};", self.value(ty, 2)),
            3..=5 => format!("{name} {} {};", self.rng.pick(&["+=", "-=", "*=", "^=", "|=", "&=", "<<=", ">>="]), self.value(ty, 1)),
            6 if depth > 0 => format!("if {} {{ {} }} else {{ {} }}", self.condition(1), self.block(depth - 1, looped), self.block(depth - 1, looped)),
            7 if depth > 0 => {
                self.fresh += 1;
                let k = format!("k{}", self.fresh);
                self.names.push((k.clone(), "u8", false));
                let body = self.block(depth - 1, true);
                self.names.pop();
                format!("for {k} in {} {{ {body} }}", self.rng.pick(&["0..3u8", "1..=3u8", "2..2u8", "253..=255u8"]))
            }
            8 if looped => format!("if {} {{ {}; }}", self.condition(0), self.rng.pick(&["break", "continue"])),
            9 => format!("if {} {{ return {}; }}", self.condition(1), self.value(self.output, 1)),
            10 if depth > 0 => {
                let value = self.value(ty, 1);
                self.names.push((name.clone(), ty, true));
                let body = self.block(depth - 1, looped);
                self.names.pop();
                format!("{{ let mut {name}: {ty} = {value}; {body} }}")
            }
            _ => format!("{name} = {};", self.value(ty, 1)),
        }
    }

    fn block(&mut self, depth: usize, looped: bool) -> String {
        let count = 1 + self.rng.below(2);
        (0..count).map(|_| self.statement(depth, looped)).collect::<Vec<_>>().join(" ")
    }
}

/// A case whose function is one expression, or with `statements` some that write to its parameters.
pub fn case(rng: &mut Rng, statements: bool) -> Case {
    // The widest types stand last, and the parts refuse much about them. One case in ten may use them.
    let known = if rng.chance(10) { &TYPES[..] } else { &TYPES[..10] };
    let types: Vec<&'static str> = (0..1 + rng.below(3)).map(|_| rng.pick(known)).collect();
    let (inputs, output) = ([rng.pick(&types), rng.pick(&types)], rng.pick(&types));
    let rows = (0..ROWS).map(|_| [edge(rng, inputs[0]), edge(rng, inputs[1])]).collect();
    let names = vec![("x".to_owned(), inputs[0], true), ("y".to_owned(), inputs[1], true)];
    let mut w = Writer { rng, types, names, output, fresh: 0 };
    let body = if statements { (0..2).map(|_| w.statement(2, false)).collect::<Vec<_>>().join(" ") } else { String::new() };
    let depth = if statements { 1 } else { 1 + w.rng.below(3) };
    let value = w.value(output, depth);
    Case { function: format!("fn NAME(mut x: {}, mut y: {}) -> {output} {{ {body} let r: {output} = {value}; r }}", inputs[0], inputs[1]), inputs, output, rows }
}
