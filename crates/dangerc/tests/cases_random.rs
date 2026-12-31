//! Proofs by cases of random specs, each claim held against a search of every state, through the real
//! commands and a real Z3. `DANGER_SOUNDNESS_CASES` and `DANGER_SOUNDNESS_SEED` widen the search.

use std::collections::HashMap;
use std::fs;
use std::path::Path;
use std::process::Command;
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

struct Spec {
    cap: usize,
    names: &'static [&'static str],
    has_array: bool,
}

impl Spec {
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
        r.pick(&all).to_owned()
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

    fn action(&self, r: &mut Rng, name: usize, ty: &str) -> String {
        let (arg, domain) = (r.of(60), 1 + r.below(self.cap + 1));
        let when = match r.below(4) {
            0 => String::new(),
            1 => format!(" when {} && {}", self.condition(r, arg), self.condition(r, arg)),
            _ => format!(" when {}", self.condition(r, arg)),
        };
        let split = match r.below(5) {
            0..=2 => format!(" split on {} in 0..{}", r.pick(self.names), self.cap + 1 + r.below(3)),
            3 if arg => format!(" split on k in 0..{domain}"),
            _ => String::new(),
        };
        let body: Vec<String> = (0..=r.below(3)).map(|_| self.statement(r, arg, 0)).collect();
        let arg = if arg { format!("k: {ty} in 0..{domain}") } else { String::new() };
        format!("    action act{name}({arg}){when}{split} {{ {} }}\n", body.join(" "))
    }

    /// A small spec with several claims, of which some hold, some don't and some hold without being inductive.
    fn source(r: &mut Rng) -> String {
        let it = Spec { cap: 2 + r.below(4), names: if r.of(50) { &["x", "y"] } else { &["x", "y", "z"] }, has_array: r.of(40) };
        let ty = r.pick(&["u8", "u64", "u64"]);
        let mut out = "spec F {\n".to_owned();
        for name in it.names {
            out += &format!("    var {name}: {ty} = {};\n", r.pick(&["0", "0", "1"]));
        }
        if it.has_array {
            out += &format!("    var a: [{ty}; 2] = [0; 2];\n");
        }
        for name in 0..=r.below(4) {
            out += &it.action(r, name, ty);
        }
        let mut claims: Vec<String> = Vec::new();
        for name in it.names {
            if r.of(80) {
                claims.push(format!("{name} <= {}", it.cap + r.below(3) - 1));
            }
        }
        if it.has_array {
            claims.push(format!("a[0] <= {0} && a[1] <= {0}", it.cap));
        }
        for _ in 0..=r.below(3) {
            let (a, b) = (it.condition(r, false), it.condition(r, false));
            claims.push(r.pick(&["A", "(A) || (B)", "!(A) || (B)"]).replace('A', &a).replace('B', &b));
        }
        for (k, claim) in claims.iter().enumerate() {
            out += &format!("    {} c{k}: {claim};\n", r.pick(&["invariant", "lemma"]));
        }
        out + "}\n"
    }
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
    assert!(Command::new("z3").arg("--version").output().is_ok_and(|o| o.status.success()), "install z3 and put it on PATH: without it this test checks nothing");
    let setting = |name: &str, default: u64| std::env::var(name).ok().map_or(default, |v| v.parse().unwrap());
    let (count, first) = (setting("DANGER_SOUNDNESS_CASES", 40), setting("DANGER_SOUNDNESS_SEED", 4000));
    let next = AtomicU64::new(first);
    let [claims, broken] = [const { AtomicU64::new(0) }; 2];
    let hold = |seed: u64| {
        let mut r = Rng::new(seed);
        let source = Spec::source(&mut r);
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
        // `check` says nothing of a lemma.
        fs::write(dir.join("m.dg"), source.replace("    lemma ", "    invariant ")).unwrap();
        let (_, search) = said(&dir, &["check", "m.dg", "--spec", "F", "--max-states", "60000"], None);
        let found: HashMap<&str, &str> = search.lines().filter_map(|l| l.strip_prefix("  ")?.split_once(' ')).filter_map(|(is, rest)| Some((rest.split_whitespace().next()?, is))).collect();
        broken.fetch_add(found.values().filter(|is| **is == "BROKEN").count() as u64, Ordering::Relaxed);
        for claim in proved(&proof) {
            assert!(found.get(claim.as_str()) != Some(&"BROKEN"), "seed {seed}, work {work:?}: `{claim}` is proved, and a run breaks it\n{source}\n{proof}\n{search}");
            claims.fetch_add(u64::from(found.contains_key(claim.as_str())), Ordering::Relaxed);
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
    println!("cases: {count} specs, {claims} claims proved and searched, {broken} claims broken by a run");
    assert!(claims * 2 > count && broken * 2 > count, "too few answers to mean anything: {claims} proved, {broken} broken");
}
