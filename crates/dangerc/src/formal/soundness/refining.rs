//! Random specs over two `u8` words, proved by themselves and beside a program that refines them, and
//! an evaluator that types an action's parameter as rustc does.

use super::programs::Rng;
use std::collections::HashSet;

#[derive(Clone, Debug)]
enum Expr {
    X,
    Y,
    K,
    Number(i64),
    Op(&'static str, Box<Expr>, Box<Expr>),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Fault {
    Panic,
    Overflow,
}

impl Expr {
    /// With `words`, it reads the variables, and is a `u8` as they are.
    fn random(rng: &mut Rng, depth: usize, words: bool, k: bool) -> Expr {
        if depth == 0 || rng.chance(35) {
            return match rng.below(4) {
                0 if words => Expr::X,
                1 if words => Expr::Y,
                2 if k => Expr::K,
                _ => Expr::Number(rng.below(5) as i64),
            };
        }
        let op = rng.pick(&["+", "+", "-", "*", "/", "%"]);
        Expr::Op(op, Box::new(Expr::random(rng, depth - 1, words, k)), Box::new(Expr::random(rng, depth - 1, words, k)))
    }

    fn text(&self) -> String {
        match self {
            Expr::X => "x".into(),
            Expr::Y => "y".into(),
            Expr::K => "k".into(),
            Expr::Number(n) => n.to_string(),
            Expr::Op(op, a, b) => format!("({} {op} {})", a.text(), b.text()),
        }
    }

    fn reads_k(&self) -> bool {
        match self {
            Expr::K => true,
            Expr::Op(_, a, b) => a.reads_k() || b.reads_k(),
            _ => false,
        }
    }

    fn value(&self, (x, y, k): (i64, i64, i64), signed: bool) -> Result<i64, Fault> {
        Ok(match self {
            Expr::X => x,
            Expr::Y => y,
            Expr::K => k,
            Expr::Number(n) => *n,
            Expr::Op(op, a, b) => {
                let (a, b) = (a.value((x, y, k), signed)?, b.value((x, y, k), signed)?);
                let v = match *op {
                    "+" => a + b,
                    "-" => a - b,
                    "*" => a * b,
                    _ if b == 0 => return Err(Fault::Panic),
                    "/" => a / b,
                    _ => a % b,
                };
                let fits = if signed { i32::try_from(v).is_ok() } else { u8::try_from(v).is_ok() };
                if fits { v } else { return Err(Fault::Overflow) }
            }
        })
    }
}

/// `left op right`, of the variables or of the parameter and numbers alone.
#[derive(Clone, Debug)]
struct Compare {
    words: bool,
    left: Expr,
    op: &'static str,
    right: Expr,
}

impl Compare {
    fn random(rng: &mut Rng, words: bool, k: bool) -> Compare {
        let left = match (words, rng.chance(50)) {
            (true, true) => Expr::X,
            (true, false) => Expr::Y,
            _ => Expr::Op(rng.pick(&["+", "-", "*"]), Box::new(Expr::K), Box::new(Expr::Number(rng.below(4) as i64))),
        };
        let right = if words { Expr::random(rng, 1, true, k) } else { Expr::Number(rng.below(4) as i64) };
        Compare { words, left, op: rng.pick(&["<", "<=", "==", "!=", ">"]), right }
    }

    fn text(&self) -> String {
        format!("{} {} {}", self.left.text(), self.op, self.right.text())
    }

    fn value(&self, at: (i64, i64, i64), signed: bool) -> Result<bool, Fault> {
        let signed = signed && !self.words;
        let (a, b) = (self.left.value(at, signed)?, self.right.value(at, signed)?);
        Ok(match self.op {
            "<" => a < b,
            "<=" => a <= b,
            "==" => a == b,
            "!=" => a != b,
            _ => a > b,
        })
    }
}

#[derive(Clone, Debug)]
struct Action {
    /// The range of its parameter, and whether the type is written.
    range: Option<(i64, i64, bool)>,
    guards: Vec<Compare>,
    sets: Vec<(bool, Expr)>,
}

impl Action {
    fn random(rng: &mut Rng) -> Action {
        let from = rng.below(3) as i64;
        let range = rng.chance(60).then(|| (from, from + rng.below(4) as i64, rng.chance(40)));
        let k = range.is_some();
        let guards = (0..rng.below(3)).map(|_| {
            let words = !k || rng.chance(65);
            Compare::random(rng, words, k)
        });
        let guards = guards.collect();
        let sets = (0..1 + rng.below(2)).map(|_| (rng.chance(60), Expr::random(rng, 2, true, k))).collect();
        Action { range, guards, sets }
    }

    /// One that runs or not by what its parameter and numbers alone come to.
    fn on_a_number(rng: &mut Rng) -> Action {
        let range = Some((0, 1 + rng.below(4) as i64, rng.chance(25)));
        let mut guard = Compare::random(rng, false, true);
        if rng.chance(60) {
            guard.left = Expr::Op("-", Box::new(Expr::K), Box::new(Expr::Number(1 + rng.below(4) as i64)));
        }
        Action { range, guards: vec![guard], sets: vec![(true, Expr::Number(1 + rng.below(4) as i64))] }
    }

    /// Whether nothing but numbers says the type of the parameter, which makes it an `i32`.
    fn loose(&self) -> bool {
        let typed = self.range.is_some_and(|r| r.2);
        let meets = self.guards.iter().any(|g| g.words && g.right.reads_k()) || self.sets.iter().any(|s| s.1.reads_k());
        !typed && !meets
    }

    fn text(&self, name: usize) -> String {
        let ty = |typed| if typed { ": u8" } else { "" };
        let k = self.range.map_or(String::new(), |(a, b, typed)| format!("k{} in {a}..{b}", ty(typed)));
        let guards: Vec<String> = self.guards.iter().map(Compare::text).collect();
        let when = if guards.is_empty() { String::new() } else { format!("when {} ", guards.join(" && ")) };
        let sets: String = self.sets.iter().map(|(x, e)| format!("{} = {}; ", if *x { "x" } else { "y" }, e.text())).collect();
        format!("    action a{name}({k}) {when}{{ {sets}}}\n")
    }

    fn next(&self, (mut x, mut y): State, k: i64) -> Result<Option<State>, Fault> {
        for g in &self.guards {
            if !g.value((x, y, k), self.loose())? {
                return Ok(None);
            }
        }
        for (first, e) in &self.sets {
            let v = e.value((x, y, k), false)?;
            *(if *first { &mut x } else { &mut y }) = v;
        }
        Ok(Some((x, y)))
    }

    /// The result of every value of the parameter.
    fn all(&self, state: State) -> impl Iterator<Item = Result<Option<State>, Fault>> + '_ {
        let (from, to) = self.range.map_or((0, 1), |(a, b, _)| (a, b));
        (from..to).map(move |k| self.next(state, k))
    }
}

type State = (i64, i64);

#[derive(Clone, Debug)]
pub struct Refining {
    actions: Vec<Action>,
    claims: Vec<Compare>,
    /// What the program stores, and how its word maps to the spec's `x`.
    stores: Vec<i64>,
    map: Expr,
}

impl Refining {
    pub fn random(rng: &mut Rng) -> Refining {
        let lone = rng.chance(20).then(|| vec![Action::on_a_number(rng)]);
        let still = lone.is_some();
        let actions = lone.unwrap_or_else(|| (0..1 + rng.below(3)).map(|_| Action::random(rng)).collect());
        let mut claims: Vec<Compare> = (0..2).map(|_| Compare { right: Expr::Number([0, 1, 3, 6, 200, 254][rng.below(6)]), ..Compare::random(rng, true, false) }).collect();
        if still {
            claims[0] = Compare { words: true, left: Expr::X, op: "==", right: Expr::Number(0) };
        }
        let stores = (0..1 + rng.below(3)).map(|_| [0, 1, 2, 5, 250, 255][rng.below(6)]).collect();
        let map = if rng.chance(50) { Expr::X } else { Expr::Op(rng.pick(&["+", "-", "/"]), Box::new(Expr::X), Box::new(Expr::Number(rng.below(3) as i64))) };
        Refining { actions, claims, stores, map }
    }

    fn spec(&self) -> String {
        let actions: String = self.actions.iter().enumerate().map(|(n, a)| a.text(n)).collect();
        let claims: String = self.claims.iter().enumerate().map(|(n, c)| format!("    invariant c{n}: {};\n", c.text())).collect();
        format!("spec S {{\n    var x: u8 = 0;\n    var y: u8 = 1;\n{actions}{claims}}}\n")
    }

    /// The spec, beside a program that is said to refine it.
    pub fn source(&self) -> String {
        let stores: String = self.stores.iter().map(|n| format!("store g = {n}; ")).collect();
        let map = self.map.text().replace('x', "g");
        format!("{}shared g: u8 = 0;\nproc p {{ {stores}}}\nrefines S {{ x: {map}, y: 1 }}\n", self.spec())
    }

    /// The first fault of each action in some state of the program, read as the refinement reads it.
    pub fn faults(&self) -> HashSet<Fault> {
        let mut out = HashSet::new();
        for g in [0].iter().chain(&self.stores) {
            match self.map.value((*g, 0, 0), false) {
                Ok(x) => out.extend(self.actions.iter().flat_map(|a| a.all((x, 1))).filter_map(Result::err)),
                Err(fault) => drop(out.insert(fault)),
            }
        }
        out
    }

    /// Whether each claim holds in every state that the actions reach, and the faults they come to.
    pub fn run(&self) -> (Vec<bool>, HashSet<Fault>) {
        let (mut holds, mut faults) = (vec![true; self.claims.len()], HashSet::new());
        let (mut seen, mut left) = (HashSet::from([(0, 1)]), vec![(0, 1)]);
        while let Some(state) = left.pop() {
            for (ok, claim) in holds.iter_mut().zip(&self.claims) {
                *ok &= claim.value((state.0, state.1, 0), false) == Ok(true);
            }
            for next in self.actions.iter().flat_map(|a| a.all(state)) {
                match next {
                    Ok(Some(next)) if seen.insert(next) => left.push(next),
                    Ok(_) => {}
                    Err(fault) => drop(faults.insert(fault)),
                }
            }
        }
        (holds, faults)
    }
}
