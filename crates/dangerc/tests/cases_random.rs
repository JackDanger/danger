//! Proofs by cases of random specs, through the real commands and a real Z3. Each claim is held against a
//! search of every state, each split that is said to cover its steps against the same search, and each run
//! that is said to break a claim is taken again by the search, step for step. `DANGER_SOUNDNESS_CASES` and `DANGER_SOUNDNESS_SEED` widen the search.

use std::collections::HashMap;
use std::fs;
use std::path::Path;
use std::sync::atomic::{AtomicU64, Ordering};

#[path = "support/start.rs"]
mod start;

/// The same numbers for the same seed, on every machine.
struct Rng(u64);

impl Rng {
    fn new(seed: u64) -> Self {
        Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    fn below(&mut self, n: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0.wrapping_mul(0x2545_f491_4f6c_dd1d) >> 33) as usize % n
    }

    fn of(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    fn pick<'a>(&mut self, all: &[&'a str]) -> &'a str {
        all[self.below(all.len())]
    }
}

/// The shape of a random spec.
struct Shape {
    cap: usize,
    names: &'static [&'static str],
    has_array: bool,
    ty: &'static str,
}

/// A word that an action splits on and the end of its domain, which starts at 0.
struct Split {
    word: String,
    /// The word as the cases read it: a sum in it wraps.
    wrapped: String,
    end: usize,
}

struct Action {
    /// The end of the domain of `k`.
    arg: Option<usize>,
    guard: Option<String>,
    split: Option<Split>,
    body: String,
}

impl Action {
    fn text(&self, name: &str, ty: &str) -> String {
        let arg = self.arg.map(|end| format!("k: {ty} in 0..{end}")).unwrap_or_default();
        let when = self.guard.as_ref().map(|g| format!(" when {g}")).unwrap_or_default();
        let split = self.split.as_ref().map(|s| format!(" split on {} in 0..{}", s.word, s.end)).unwrap_or_default();
        format!("    action {name}({arg}){when}{split} {{ {} }}\n", self.body)
    }

    /// That no step of the action is outside its split.
    fn covered(&self, ty: &str) -> Option<String> {
        let split = self.split.as_ref()?;
        let inside = format!("!({}) || {} < {}", self.guard.as_deref().unwrap_or("true"), split.wrapped, split.end);
        Some(self.arg.map_or(inside.clone(), |end| format!("(0..{end}{ty}).all(|k| {inside})")))
    }
}

struct Spec {
    ty: &'static str,
    vars: String,
    actions: Vec<Action>,
    /// Whether each is a lemma, and what it says.
    claims: Vec<(bool, String)>,
}

/// A run as a proof shows it: the steps, each with its action and `k`, and the state they lead to.
struct Run {
    claim: usize,
    steps: Vec<(usize, Option<usize>)>,
    ends: Vec<String>,
}

impl Shape {
    fn value(&self, r: &mut Rng, arg: bool) -> String {
        let mut all: Vec<&str> = self.names.to_vec();
        let number = r.below(self.cap + 2).to_string();
        all.push(&number);
        if arg {
            all.push("k");
        }
        if self.has_array {
            all.extend(["a[0]", "a[1]"]);
        }
        let one = r.pick(&all).to_owned();
        if r.of(10) { format!("({} + {})", r.pick(self.names), self.much(r, &one)) } else { one }
    }

    /// `one`, or a number that few others can be added to.
    fn much(&self, r: &mut Rng, one: &str) -> String {
        let most = if self.ty == "u8" { u8::MAX.into() } else { u64::MAX };
        if r.of(50) { (most - r.below(self.cap + 2) as u64).to_string() } else { one.to_owned() }
    }

    fn condition(&self, r: &mut Rng, arg: bool) -> String {
        format!("{} {} {}", self.value(r, arg), r.pick(&["<", "<=", "==", "!=", ">=", ">"]), self.value(r, arg))
    }

    fn statement(&self, r: &mut Rng, arg: bool, depth: usize) -> String {
        let (v, cap) = (r.pick(self.names), self.cap);
        if depth < 2 && r.of(25) {
            let then = format!("if {} {{ {} }}", self.condition(r, arg), self.statement(r, arg, depth + 1));
            return if r.of(60) { format!("{then} else {{ {} }}", self.statement(r, arg, depth + 1)) } else { then };
        }
        if self.has_array && r.of(20) {
            let by_name = format!("{v} as usize");
            let at = r.pick(if arg { &["0", "1", "k as usize", "v"] } else { &["0", "1", "v"] });
            return format!("a[{}] = {} % {};", if at == "v" { &by_name } else { at }, self.value(r, arg), cap + 1);
        }
        match r.below(9) {
            0 => format!("{v} = {};", self.value(r, arg)),
            1 => format!("{v} += 1;"),
            2 => format!("{v} -= 1;"),
            3 => format!("{v} = ({} + {}) % {};", self.value(r, arg), self.value(r, arg), cap + 1),
            4 => format!("{v} = {} / {cap};", self.value(r, arg)),
            5 => format!("{v} = {} / {v};", self.value(r, arg)),
            6 => format!("if {v} < {cap} {{ {v} += 1; }}"),
            7 => format!("if {v} > 0 {{ {v} -= 1; }}"),
            _ => format!("{v} = 0;"),
        }
    }

    fn action(&self, r: &mut Rng) -> Action {
        let (arg, domain) = (r.of(60), 1 + r.below(self.cap + 1));
        let guard = match r.below(4) {
            0 => None,
            1 => Some(format!("{} && {}", self.condition(r, arg), self.condition(r, arg))),
            _ => Some(self.condition(r, arg)),
        };
        let split = match r.below(5) {
            0..=2 => {
                let (word, end) = (r.pick(self.names), self.cap + 1 + r.below(3));
                if r.of(15) {
                    let much = self.much(r, "1");
                    Some(Split { word: format!("{word} + {much}"), wrapped: format!("{word}.wrapping_add({much})"), end })
                } else {
                    Some(Split { word: word.to_owned(), wrapped: word.to_owned(), end })
                }
            }
            3 if arg => Some(Split { word: "k".to_owned(), wrapped: "k".to_owned(), end: domain }),
            _ => None,
        };
        let body: Vec<String> = (0..=r.below(3)).map(|_| self.statement(r, arg, 0)).collect();
        Action { arg: arg.then_some(domain), guard, split, body: body.join(" ") }
    }
}

impl Spec {
    /// A small spec with several claims, of which some hold, some don't and some hold without being inductive.
    fn random(r: &mut Rng) -> Self {
        let ty = if r.of(33) { "u8" } else { "u64" };
        let it = Shape { cap: 2 + r.below(4), names: if r.of(50) { &["x", "y"] } else { &["x", "y", "z"] }, has_array: r.of(40), ty };
        let mut vars: String = it.names.iter().map(|name| format!("    var {name}: {ty} = {};\n", r.pick(&["0", "0", "1"]))).collect();
        if it.has_array {
            vars += &format!("    var a: [{ty}; 2] = [0; 2];\n");
        }
        let actions = (0..=r.below(4)).map(|_| it.action(r)).collect();
        let mut claims: Vec<String> = Vec::new();
        for name in it.names {
            if r.of(80) {
                claims.push(format!("{name} <= {}", it.cap + r.below(3) - 1));
            }
        }
        if it.has_array {
            claims.push(format!("a[0] <= {0} && a[1] <= {0}", it.cap));
            if r.of(40) {
                let with = it.much(r, "1");
                let each = format!("(0..2).{}(|i| a[i] + {with} {} {})", r.pick(&["all", "any"]), r.pick(&["<=", ">="]), 1 + r.below(it.cap + 1));
                claims.push(if r.of(50) { format!("{} || {each}", it.condition(r, false)) } else { each });
            }
        }
        for _ in 0..=r.below(3) {
            let (a, b) = (it.condition(r, false), it.condition(r, false));
            claims.push(r.pick(&["A", "(A) || (B)", "!(A) || (B)"]).replace('A', &a).replace('B', &b));
        }
        Spec { ty, vars, actions, claims: claims.into_iter().map(|c| (r.of(50), c)).collect() }
    }

    fn actions(&self) -> String {
        self.actions.iter().enumerate().map(|(k, a)| a.text(&format!("act{k}"), self.ty)).collect()
    }

    /// The spec with its claims, and with `splits` also that each split covers the steps of its action.
    /// `check` says nothing of a lemma.
    fn source(&self, lemmas: bool, splits: bool) -> String {
        let mut claims: String = self.claims.iter().enumerate().map(|(k, (lemma, claim))| format!("    {} c{k}: {claim};\n", if lemmas && *lemma { "lemma" } else { "invariant" })).collect();
        if splits {
            claims = self.actions.iter().enumerate().filter_map(|(k, a)| Some(format!("    invariant covers{k}: {};\n", a.covered(self.ty)?))).collect();
        }
        format!("spec F {{\n{}{}{claims}}}\n", self.vars, self.actions())
    }

    /// A spec that can only take the steps of `run`, and claims that it does not take them all to a state
    /// that is as shown and breaks the claim.
    fn replay(&self, run: &Run) -> String {
        let steps: String = run
            .steps
            .iter()
            .enumerate()
            .map(|(n, (action, k))| {
                let a = &self.actions[*action];
                let arg = k.map(|k| format!("k: {} in {k}..{}", self.ty, k + 1)).unwrap_or_default();
                let guard = a.guard.as_deref().unwrap_or("true");
                format!("    action step{n}({arg}) when taken == {n} && ({guard}) {{ {} taken = {}; }}\n", a.body, n + 1)
            })
            .collect();
        let ends = run.ends.join(" && ");
        format!("spec F {{\n{}    var taken: u64 = 0;\n{steps}    invariant replayed: taken != {} || !({ends}) || ({});\n}}\n", self.vars, run.steps.len(), self.claims[run.claim].1)
    }
}

/// The runs that `danger prove --cases` shows, each to a state that breaks a claim.
fn runs(text: &str) -> Vec<Run> {
    let mut out = Vec::new();
    let mut lines = text.lines();
    while let Some(line) = lines.next() {
        let Some((about, _)) = line.split_once("` is broken: a run reaches a state that violates it") else { continue };
        let claim = about.rsplit_once("`c").unwrap().1.parse().unwrap();
        let steps = lines.by_ref().take_while(|l| l.trim() != "reaches").map(|l| {
            let (_, step) = l.trim().split_once(". act").unwrap_or_else(|| panic!("no step: {l}\n{text}"));
            let end = step.find(|c: char| !c.is_ascii_digit()).unwrap_or(step.len());
            let k = step[end..].strip_prefix('(').map(|rest| rest.split_once(')').unwrap().0.parse().unwrap());
            (step[..end].parse().unwrap(), k)
        });
        let steps = steps.collect();
        let ends = lines.next().unwrap().trim().split(" && ").map(|e| e.strip_prefix("F.").unwrap_or_else(|| panic!("no word: {e}\n{text}")).to_owned()).collect();
        out.push(Run { claim, steps, ends });
    }
    out
}

fn said(dir: &Path, args: &[&str], work: Option<&str>) -> (i32, String) {
    let mut cmd = start::danger();
    cmd.current_dir(dir).args(args).env("DANGER_TARGET_DIR", dir.join("target"));
    if let Some(work) = work {
        cmd.env("DANGER_PROVE_WORK", work);
    }
    let out = cmd.output().unwrap();
    (out.status.code().unwrap_or(-1), format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr)))
}

/// What `danger check` says of each claim.
fn searched(text: &str) -> HashMap<&str, &str> {
    text.lines().filter_map(|l| l.strip_prefix("  ")?.split_once(' ')).filter_map(|(is, rest)| Some((rest.split_whitespace().next()?, is))).collect()
}

/// The claims that `danger prove --cases` says are proved.
fn proved(text: &str) -> Vec<String> {
    let built_in = [("`panic`: no step panics", "panic"), ("`overflow`: no step overflows", "overflow"), ("`deadlock`: no state is stuck", "deadlock")];
    let mut out: Vec<String> = built_in.iter().filter(|(words, _)| text.contains(words)).map(|(_, id)| (*id).to_owned()).collect();
    for line in text.lines().filter(|l| l.contains(": proved for runs of every length")) {
        out.extend(line.split('`').nth(1).map(str::to_owned));
    }
    out
}

#[test]
fn no_run_breaks_a_claim_that_is_proved_by_cases() {
    let setting = |name: &str, default: u64| std::env::var(name).ok().map_or(default, |v| v.parse().unwrap());
    let (count, first) = (setting("DANGER_SOUNDNESS_CASES", 40), setting("DANGER_SOUNDNESS_SEED", 4000));
    let next = AtomicU64::new(first);
    let [claims, broken] = [const { AtomicU64::new(0) }; 2];
    let [splits, uncovered, replayed] = [const { AtomicU64::new(0) }; 3];
    let hold = |seed: u64| {
        let mut r = Rng::new(seed);
        let spec = Spec::random(&mut r);
        let source = spec.source(true, false);
        // With little work z3 gives up on much, and is asked again in other ways.
        let work = [None, None, None, Some("1000"), Some("20000"), Some("300000")][r.below(6)];
        let dir = std::env::temp_dir().join(format!("danger-cases-{}-{seed}", std::process::id()));
        fs::create_dir(&dir).unwrap();
        fs::write(dir.join("m.dg"), &source).unwrap();
        let mut args = vec!["prove", "m.dg", "--spec", "F", "--cases"];
        if r.of(20) {
            args.push("--no-split");
        }
        let (_, proof) = said(&dir, &args, work);
        assert!(!proof.contains("unexpected z3 answer") && !proof.contains("panicked at"), "seed {seed}, work {work:?}\n{source}\n{proof}");
        let search = |source: String| {
            fs::write(dir.join("m.dg"), &source).unwrap();
            let (code, text) = said(&dir, &["check", "m.dg", "--spec", "F", "--max-states", "60000"], None);
            assert!(code != 4, "seed {seed}: no search of\n{source}\n{text}");
            text
        };
        let held = search(spec.source(false, false));
        let found = searched(&held);
        broken.fetch_add(found.values().filter(|is| **is == "BROKEN").count() as u64, Ordering::Relaxed);
        let proved = proved(&proof);
        for claim in &proved {
            assert!(found.get(claim.as_str()) != Some(&"BROKEN"), "seed {seed}, work {work:?}: `{claim}` is proved, and a run breaks it\n{source}\n{proof}\n{held}");
            claims.fetch_add(u64::from(found.contains_key(claim.as_str())), Ordering::Relaxed);
        }
        if !args.contains(&"--no-split") && proved.iter().any(|c| c.starts_with('c')) && spec.actions.iter().any(|a| a.split.is_some()) {
            let text = search(spec.source(false, true));
            let found = searched(&text);
            for k in (0..spec.actions.len()).filter(|k| spec.actions[*k].split.is_some()) {
                assert!(found.get(format!("covers{k}").as_str()) != Some(&"BROKEN"), "seed {seed}, work {work:?}: a run steps outside the split of `act{k}`, which is said to cover\n{source}\n{proof}\n{text}");
                splits.fetch_add(1, Ordering::Relaxed);
            }
        }
        uncovered.fetch_add(u64::from(proof.contains("does not cover its steps")), Ordering::Relaxed);
        for run in runs(&proof) {
            let again = spec.replay(&run);
            let text = search(again.clone());
            assert!(searched(&text).get("replayed") == Some(&"BROKEN"), "seed {seed}, work {work:?}: the run shown against `c{}` does not break it\n{source}\n{proof}\n{again}\n{text}", run.claim);
            replayed.fetch_add(1, Ordering::Relaxed);
        }
        fs::remove_dir_all(&dir).unwrap();
    };
    let workers = std::thread::available_parallelism().map_or(1, |n| (n.get() / 2).clamp(1, 4));
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| loop {
                let seed = next.fetch_add(1, Ordering::Relaxed);
                if seed >= first + count {
                    return;
                }
                hold(seed);
            });
        }
    });
    let (claims, broken) = (claims.into_inner(), broken.into_inner());
    let [splits, uncovered, replayed] = [splits, uncovered, replayed].map(AtomicU64::into_inner);
    println!("cases: {count} specs, {claims} claims proved and searched, {broken} claims broken by a run, {splits} splits searched and {uncovered} specs with one that does not cover, {replayed} runs taken again");
    assert!(splits * 5 > count && uncovered > 0 && replayed > 0, "too few splits or runs to mean anything: {splits} covered, {uncovered} not, {replayed} runs");
    assert!(claims * 2 > count && broken * 2 > count, "too few answers to mean anything: {claims} proved, {broken} broken");
}
