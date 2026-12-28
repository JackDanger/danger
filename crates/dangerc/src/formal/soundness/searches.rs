//! Random programs that search ranges whose bounds are known only when they run: in steps, in
//! functions, in assertions and at every position of a claim. An engine that does not know the
//! outcome of a search has to refuse the program or fail the claim.

use super::programs::Rng;
use std::collections::HashSet;

/// `any` or `all` over the numbers from a literal to a bound, of a comparison with a literal, or of
/// whether some number below the member compares so.
#[derive(Clone, Copy, Debug)]
pub struct Search {
    all: bool,
    not: bool,
    from: u64,
    whole: bool,
    nested: bool,
    op: &'static str,
    k: u64,
}

fn compare(a: u64, op: &str, b: u64) -> bool {
    match op {
        "==" => a == b,
        "!=" => a != b,
        "<" => a < b,
        _ => a >= b,
    }
}

impl Search {
    fn random(rng: &mut Rng) -> Self {
        let from = if rng.chance(70) { 0 } else { rng.below(4) as u64 };
        let (whole, nested) = (rng.chance(20), rng.chance(15));
        Self { all: rng.chance(50), not: rng.chance(40), from, whole, nested, op: rng.pick(&["==", "!=", "<", ">="]), k: rng.below(6) as u64 }
    }

    fn text(self, bound: &str) -> String {
        let (not, which) = (if self.not { "!" } else { "" }, if self.all { "all" } else { "any" });
        let to = if self.whole { "..=" } else { ".." };
        let of = if self.nested { format!("(0..j).any(|i| i {} {})", self.op, self.k) } else { format!("j {} {}", self.op, self.k) };
        format!("{not}({}{to}{bound}).{which}(|j| {of})", self.from)
    }

    fn holds(self, bound: u64) -> bool {
        let one = |j: u64| if self.nested { (0..j).any(|i| compare(i, self.op, self.k)) } else { compare(j, self.op, self.k) };
        let mut each = (self.from..bound + u64::from(self.whole)).map(one);
        self.not != if self.all { each.all(|b| b) } else { each.any(|b| b) }
    }
}

/// Where a step asks for the outcome of its search before it stores.
const STEPS: [&str; 7] = ["let", "if", "assert", "function", "await", "match", "cast"];

/// Where a claim has its search, beside whether `y` is still 0.
const SHAPES: [&str; 14] = ["crowd", "all done", "alone", "or", "not", "before", "let", "if", "same", "and", "panics", "guarded", "spills", "cast"];

#[derive(Clone, Debug)]
pub struct Program {
    first: u64,
    then: Option<u64>,
    step: &'static str,
    asks: Search,
    pub claims: Vec<(&'static str, &'static str, Search)>,
}

type State = (u64, u64, usize, bool);

impl Program {
    pub fn random(rng: &mut Rng) -> Self {
        let asks = Search::random(rng);
        let claims = (0..3)
            .map(|_| {
                let search = if rng.chance(30) { asks } else { Search::random(rng) };
                match (rng.pick(&["invariant", "invariant", "lemma", "transition"]), rng.pick(&SHAPES)) {
                    ("transition", "crowd") => ("transition", "all done", search),
                    (kind, shape) => (kind, shape, search),
                }
            })
            .collect();
        let then = rng.chance(60).then(|| rng.below(6) as u64);
        Self { first: rng.below(6) as u64, then, step: if rng.chance(60) { "none" } else { rng.pick(&STEPS) }, asks, claims }
    }

    fn claim(&self, k: usize) -> String {
        let (kind, shape, search) = self.claims[k];
        let q = search.text(if kind == "transition" { "old.n" } else { "n" });
        let text = match shape {
            "alone" => q,
            "or" => format!("{q} || y == 0"),
            "not" => format!("!({q}) || y == 0"),
            "before" => format!("y == 0 || {q}"),
            "let" => format!("{{ let a: bool = {q}; !a || y == 0 }}"),
            "if" => format!("if {q} {{ y == 0 }} else {{ true }}"),
            "same" => format!("({q}) == (y == 0)"),
            "and" => format!("{q} && y == 0"),
            "panics" => format!("({q} && fresh(y)) || y <= 1"),
            "guarded" => format!("({q} || fresh(y)) || y <= 1"),
            "crowd" => format!("(exists i in 0..N {{ w[i].done() }}) == ({q})"),
            "all done" => format!("(forall i in 0..N {{ w[i].done() }}) == ({q}) || y == 0"),
            "spills" => format!("({q} && y + 255 > 0) || y <= 1"),
            _ => format!("({q}) as u8 <= y"),
        };
        format!("{kind} c{k}: {text};\n")
    }

    pub fn source(&self) -> String {
        let q = self.asks.text("v");
        let step = match self.step {
            "none" => "let v = load n; store y = 1;".to_owned(),
            "let" => format!("let v = load n; let ok: bool = {q}; if ok {{ store y = 1; }}"),
            "if" => format!("let v = load n; if {q} {{ store y = 1; }}"),
            "assert" => format!("let v = load n; assert!({q}); store y = 1;"),
            "function" => "let v = load n; if asks(v) { store y = 1; }".to_owned(),
            "await" => format!("load n until |v| {q}; store y = 1;"),
            "match" => format!("let v = load n; match {q} {{ true => {{ store y = 1; }} _ => {{}} }}"),
            _ => format!("let v = load n; let b: u8 = ({q}) as u8; if b == 1 {{ store y = 1; }}"),
        };
        let asks = if self.step == "function" { format!("fn asks(v: u64) -> bool {{ {q} }}\n") } else { String::new() };
        let then = self.then.map_or(String::new(), |k| format!("proc q {{ store n = {k}; }}\n"));
        let crowd = if self.crowded() { "param N: usize = 2;\nproc w[i in 0..N] { let v = load n; }\n" } else { "" };
        let claims: String = (0..self.claims.len()).map(|k| self.claim(k)).collect();
        format!(
            "fn fresh(y: u8) -> bool {{ assert!(y == 0); true }}\n{asks}shared n: u64 = {};\nshared y: u8 = 0;\nproc p {{ {step} }}\n{crowd}{then}{claims}",
            self.first
        )
    }

    /// Whether some claim is about a set of processes.
    fn crowded(&self) -> bool {
        self.claims.iter().any(|c| matches!(c.1, "crowd" | "all done"))
    }

    /// Whether claim `k` is true of a state, or of the step from `old`, without a panic. A process of
    /// the set `w` may take its one step before or after any other, so both are true somewhere.
    fn fine(&self, k: usize, old: u64, state: State) -> bool {
        let (kind, shape, search) = self.claims[k];
        let q = search.holds(if kind == "transition" { old } else { state.0 });
        let clear = state.1 == 0;
        match shape {
            "alone" => q,
            "or" | "before" => q || clear,
            "not" | "let" | "if" => !q || clear,
            "same" => q == clear,
            "and" => q && clear,
            "panics" => !q || clear,
            "guarded" => q || clear,
            "crowd" => false,
            "all done" => clear,
            "spills" => true,
            _ => u64::from(q) <= state.1,
        }
    }

    /// Whether some claim has a sum that is too large once `y` is 1.
    fn spills(&self, state: State) -> bool {
        state.1 == 1 && self.claims.iter().any(|c| c.1 == "spills")
    }

    /// Shows `visit` the start and every step of every run, until it says to go no further there.
    /// Says whether an assertion of a step fails.
    fn walk(&self, mut visit: impl FnMut(Option<State>, State) -> bool) -> bool {
        let start: State = (self.first, 0, 0, self.then.is_none());
        if !visit(None, start) {
            return false;
        }
        let mut fails = false;
        let (mut seen, mut left) = (HashSet::from([start]), vec![start]);
        while let Some(state) = left.pop() {
            let (n, y, at, stored) = state;
            if self.crowded() {
                visit(Some(state), state);
            }
            let yes = self.step == "none" || self.asks.holds(n);
            let mut next = Vec::new();
            match (at, yes, self.step) {
                (0, true, _) => next.push((n, y, 1, stored)),
                (0, false, "assert") => fails = true,
                (0, false, "await") => {}
                (0, false, _) => next.push((n, y, 2, stored)),
                (1, ..) => next.push((n, 1, 2, stored)),
                _ => {}
            }
            if let (false, Some(k)) = (stored, self.then) {
                next.push((k, y, at, true));
            }
            for to in next {
                if visit(Some(state), to) && seen.insert(to) {
                    left.push(to);
                }
            }
        }
        fails
    }

    /// Whether some run panics, and whether one overflows. A claim that does ends no run.
    pub fn faults(&self) -> (bool, bool) {
        let (mut panics, mut overflows) = (false, false);
        let fails = self.walk(|old, to| {
            for (kind, shape, search) in &self.claims {
                let n = match (*kind, old) {
                    ("transition", None) => continue,
                    ("transition", Some(old)) => old.0,
                    _ => to.0,
                };
                let q = search.holds(n);
                panics |= to.1 == 1 && (*shape == "panics" && q || *shape == "guarded" && !q);
                overflows |= to.1 == 1 && *shape == "spills" && q;
            }
            true
        });
        (panics || fails, overflows)
    }

    /// Whether claim `k` is true in every run, up to the first panic of a step and, unless the
    /// proof covers sums that wrap, up to the first state where a claim may overflow.
    pub fn holds(&self, k: usize, wraps: bool) -> bool {
        let step = self.claims[k].0 == "transition";
        let mut fine = true;
        self.walk(|old, to| {
            if old.is_some() && !wraps && self.spills(to) {
                return false;
            }
            if old.is_some() || !step {
                fine &= self.fine(k, old.map_or(0, |o| o.0), to);
            }
            fine
        });
        fine
    }
}
