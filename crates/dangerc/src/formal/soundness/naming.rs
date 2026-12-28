//! Random code that gives new names to two mutable references, chooses between them and writes through
//! the names. The checker's borrow rules do not matter here: each name means one of the two numbers.

use super::programs::Rng;
use std::fmt::Write;

#[derive(Clone, Copy, Debug)]
enum Cond {
    /// What another process may have stored before.
    Told,
    Above(usize, u8),
    Odd(usize),
}

/// A name by its number. The first two are the references themselves.
#[derive(Clone, Debug)]
enum Step {
    /// `let c = if .. { a } else { b };`
    Choose(Cond, usize, usize),
    /// `let (c, d) = if .. { (a, b) } else { (b, a) };`
    Swap(Cond, usize, usize),
    /// `match a { c => .. }`
    Match(usize, Vec<Step>),
    Again(usize, usize),
    Flip(usize, u8),
    Copy(usize, usize),
    /// Passes a reference on to a function that renames it.
    Pass(usize, u8),
    If(Cond, Vec<Step>, Vec<Step>),
}

#[derive(Debug)]
pub struct Named {
    start: [u8; 2],
    steps: Vec<Step>,
    /// Whether the code stands in the process and not in a function.
    inline: bool,
}

fn block(rng: &mut Rng, names: usize, deep: usize) -> Vec<Step> {
    let mut names = names;
    let cond = |rng: &mut Rng, names: usize| match rng.below(4) {
        0 | 1 => Cond::Told,
        2 => Cond::Above(rng.below(names), rng.pick(&[0, 2, 100])),
        _ => Cond::Odd(rng.below(names)),
    };
    (0..2 + rng.below(4))
        .map(|_| {
            let (a, b) = (rng.below(names), rng.below(names));
            match rng.below(if deep > 0 { 12 } else { 9 }) {
                0 | 1 => {
                    names += 1;
                    Step::Choose(cond(rng, names - 1), a, b)
                }
                2 => {
                    names += 2;
                    Step::Swap(cond(rng, names - 2), a, b)
                }
                3 if a >= 2 => Step::Again(a, b),
                4 => Step::Copy(a, b),
                5 => Step::Pass(a, 1 + rng.below(7) as u8),
                9 => Step::Match(a, block(rng, names + 1, deep - 1)),
                10 | 11 => Step::If(cond(rng, names), block(rng, names, deep - 1), block(rng, names, deep - 1)),
                _ => Step::Flip(a, 1 + rng.below(7) as u8),
            }
        })
        .collect()
}

impl Named {
    pub fn random(rng: &mut Rng) -> Named {
        Named { start: [rng.below(4) as u8, rng.below(4) as u8], steps: block(rng, 2, 2), inline: rng.chance(30) }
    }

    /// The program, which claims that it ends with one of `ends` and changes nothing before.
    pub fn source(&self, ends: [[u8; 2]; 2]) -> String {
        let mut body = String::new();
        text(&self.steps, 2, self.inline, &mut body);
        let ends = ends.map(|[a, b]| format!("(*a == {a} && *b == {b})")).join(" || ");
        let [a, b] = self.start;
        let (function, code) = if self.inline {
            ("fn unused() -> u8 { 0 }".to_owned(), body.replace("r0", "x").replace("r1", "y"))
        } else {
            (format!("fn f(r0: &mut u8, r1: &mut u8, k: u8) {{ {body} }}"), "f(x, y, k);".to_owned())
        };
        format!(
            "shared a: Mutex<u8> = {a};\nshared b: Mutex<u8> = {b};\nshared told: u8 = 0;\nfn flip(t: &mut u8, n: u8) {{ let s = t; *s ^= n; }}\n{function}\n\
             proc q {{ store told = 1; }}\nproc p {{ let k = load told; lock x = a {{ lock y = b {{ {code} }} }} }}\ninvariant ends: if p.done() {{ {ends} }} else {{ *a == {a} && *b == {b} }};\n"
        )
    }

    /// Where it ends if the other process has stored nothing before, and if it has.
    pub fn ends(&self) -> [[u8; 2]; 2] {
        [false, true].map(|told| {
            let mut words = self.start;
            run(&self.steps, &mut vec![0, 1], &mut words, told);
            words
        })
    }
}

fn condition(c: Cond) -> String {
    match c {
        Cond::Told => "k == 1".into(),
        Cond::Above(a, n) => format!("*r{a} > {n}"),
        Cond::Odd(a) => format!("*r{a} & 1 == 1"),
    }
}

/// A plain `let` of a process is part of its state, which holds no reference, so `inline` code has a pattern.
fn text(steps: &[Step], names: usize, inline: bool, out: &mut String) {
    let mut n = names;
    for step in steps {
        match step {
            Step::Choose(c, a, b) => {
                let c = condition(*c);
                if inline {
                    write!(out, "let (mut r{n}, _) = if {c} {{ (r{a}, 0u8) }} else {{ (r{b}, 1u8) }}; ").unwrap();
                } else {
                    write!(out, "let mut r{n} = if {c} {{ r{a} }} else {{ r{b} }}; ").unwrap();
                }
                n += 1;
            }
            Step::Swap(c, a, b) => {
                write!(out, "let (mut r{n}, mut r{}) = if {} {{ (r{a}, r{b}) }} else {{ (r{b}, r{a}) }}; ", n + 1, condition(*c)).unwrap();
                n += 2;
            }
            Step::Match(a, body) => {
                write!(out, "match r{a} {{ mut r{n} => {{ ").unwrap();
                text(body, n + 1, inline, out);
                out.push_str("} } ");
            }
            Step::Again(a, b) => write!(out, "r{a} = r{b}; ").unwrap(),
            Step::Flip(a, by) => write!(out, "*r{a} ^= {by}; ").unwrap(),
            Step::Copy(a, b) => write!(out, "*r{a} = *r{b}; ").unwrap(),
            Step::Pass(a, by) => write!(out, "flip(r{a}, {by}); ").unwrap(),
            Step::If(c, then, other) => {
                write!(out, "if {} {{ ", condition(*c)).unwrap();
                text(then, n, inline, out);
                out.push_str("} else { ");
                text(other, n, inline, out);
                out.push_str("} ");
            }
        }
    }
}

/// `names` holds which of `words` each name means.
fn run(steps: &[Step], names: &mut Vec<usize>, words: &mut [u8; 2], told: bool) {
    let outer = names.len();
    for step in steps {
        let holds = |c: Cond| match c {
            Cond::Told => told,
            Cond::Above(a, n) => words[names[a]] > n,
            Cond::Odd(a) => words[names[a]] & 1 == 1,
        };
        match step {
            Step::Choose(c, a, b) => {
                let to = names[if holds(*c) { *a } else { *b }];
                names.push(to);
            }
            Step::Swap(c, a, b) => {
                let (a, b) = if holds(*c) { (names[*a], names[*b]) } else { (names[*b], names[*a]) };
                names.extend([a, b]);
            }
            Step::Match(a, body) => {
                names.push(names[*a]);
                run(body, names, words, told);
                names.pop();
            }
            Step::Again(a, b) => names[*a] = names[*b],
            Step::Flip(a, by) | Step::Pass(a, by) => words[names[*a]] ^= by,
            Step::Copy(a, b) => words[names[*a]] = words[names[*b]],
            Step::If(c, then, other) => {
                let body = if holds(*c) { then } else { other };
                run(body, names, words, told);
            }
        }
    }
    names.truncate(outer);
}
