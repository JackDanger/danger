//! Every claim gets its own answer, and nothing undecided is shown as settled.
#![cfg(unix)]
#[path = "support/start.rs"]
mod start;

use std::fs;
use std::path::{Path, PathBuf};

struct Project(PathBuf);

struct Run {
    code: i32,
    text: String,
}

impl Project {
    fn new(label: &str) -> Self {
        let path = std::env::temp_dir().join(format!("danger-claims-{label}-{}", std::process::id()));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn run(&self, source: &str, args: &[&str]) -> Run {
        self.with(source, args, &[])
    }

    fn with(&self, source: &str, args: &[&str], env: &[(&str, &str)]) -> Run {
        fs::write(self.0.join("m.dg"), source).unwrap();
        self.execute(&[&[args[0], "m.dg"], &args[1..]].concat(), env)
    }

    /// Makes the folder a package whose modules are `files`.
    fn package(&self, files: &[(&str, &str)]) {
        fs::create_dir_all(self.0.join("src")).unwrap();
        fs::write(self.0.join("Cargo.toml"), "[package]\nname = \"small\"\nversion = \"0.1.0\"\nedition = \"2021\"\n\n[workspace]\n").unwrap();
        let modules: String = files.iter().map(|(name, _)| format!("mod {name};\n")).collect();
        fs::write(self.0.join("src/main.rs"), format!("{modules}fn main() {{}}\n")).unwrap();
        for (name, text) in files {
            fs::write(self.0.join(format!("src/{name}.dg")), text).unwrap();
        }
    }

    fn execute(&self, args: &[&str], env: &[(&str, &str)]) -> Run {
        let out = start::prover()
            .current_dir(&self.0)
            .env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .env("DANGER_TARGET_DIR", self.0.join("cache"))
            .env("CARGO_TARGET_DIR", self.0.join("target"))
            .env("CARGO_NET_OFFLINE", "true")
            .envs(env.iter().copied())
            .args(args)
            .output()
            .unwrap();
        let text = format!("{}{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        Run { code: out.status.code().unwrap(), text }
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

impl Run {
    /// `outcome status` of one claim in the JSON report.
    fn claim(&self, id: &str) -> String {
        let from = self.text.find(&format!(r#"{{"id":"{id}","#)).unwrap_or_else(|| panic!("no claim {id}: {}", self.text));
        let field = |name: &str| {
            let rest = &self.text[from..];
            let at = rest.find(&format!(r#""{name}":""#)).unwrap() + name.len() + 4;
            rest[at..].split('"').next().unwrap().to_owned()
        };
        format!("{} {}", field("outcome"), field("status"))
    }
}

const COUNTER: &str = "shared x: u8 = 0;
proc w[i in 0..2] { fetch x += 1; }
invariant small: x <= 2;
";

const PLAIN: &str = "shared x: u8 = 0;\nproc w[i in 0..2] { store x = 1; }\ninvariant small: x <= 2;\n";

const TICKET: &str = "param N: usize = 8;
model { N = 2; }
shared next: u32 = 0;
shared serving: u32 = 0;
proc worker[i in 0..N] {
    loop {
        let mut mine: u32 = 0;
        mine = fetch next += 1;
        load serving until |now| now == mine;
        label critical;
        fetch serving += 1;
    }
}
invariant exclusion: forall a in 0..N { forall b in 0..N { a == b || !(worker[a].at(critical) && worker[b].at(critical)) } };
";

#[test]
fn a_full_search_settles_each_claim_and_a_bound_settles_none() {
    let p = Project::new("search");
    let all = p.run(COUNTER, &["check", "--json"]);
    assert_eq!(all.code, 0, "{}", all.text);
    assert!(all.text.contains(r#""overall":"settled""#));
    for id in ["small", "panic", "overflow", "deadlock", "leak"] {
        assert_eq!(all.claim(id), "settled checked");
    }
    let cut = p.run(COUNTER, &["check", "--json", "--max-states", "2"]);
    assert_eq!(cut.code, 2, "{}", cut.text);
    for id in ["small", "panic", "overflow", "deadlock", "leak"] {
        assert_eq!(cut.claim(id), "undecided unchecked");
    }
    assert!(cut.text.contains(r#""next":"check again with --max-states "#), "{}", cut.text);
}

#[test]
fn a_lost_update_breaks_its_claim_and_no_other() {
    let p = Project::new("failure");
    let source = "shared x: u8 = 0;
proc w[i in 0..2] { let t: u8 = load x; store x = t + 1; }
invariant small: x <= 2;
invariant sum: !(w[0].done() && w[1].done()) || x == 2;
";
    let run = p.run(source, &["check", "--json"]);
    assert_eq!((run.code, run.claim("sum").as_str(), run.claim("small").as_str()), (1, "broken broken", "settled checked"));
    let accepted = p.run(&format!("{source}accept sum: \"a lost update is fine\";"), &["check", "--json"]);
    assert_eq!((accepted.code, accepted.claim("sum").as_str()), (1, "broken broken"));
}

#[test]
fn one_run_finds_every_broken_claim_and_settles_the_rest() {
    let p = Project::new("several");
    let source = "shared x: u8 = 0;\nproc w[i in 0..2] { fetch x += 1; }\ninvariant bad: x <= 1;\ninvariant good: x <= 2;\ninvariant later: x != 2;\n";
    let run = p.run(source, &["check", "--json"]);
    let claims = ["bad", "good", "later", "panic"].map(|id| run.claim(id));
    assert_eq!((run.code, claims.each_ref().map(String::as_str)), (1, ["broken broken", "settled checked", "broken broken", "settled checked"]), "{}", run.text);
    let text = p.run(source, &["check"]);
    assert_eq!(text.text.matches("Counterexample, 4 steps").count(), 2, "{}", text.text);
    assert!(text.text.contains("trace: above, from the line \"INVARIANT VIOLATED: `later`\""), "{}", text.text);

    // The failure that an `expect` line names is the first one, as it always was.
    assert_eq!(p.run(&format!("{source}expect [] => violates bad;"), &["test"]).code, 0);
    assert_eq!(p.run(&format!("{source}expect [] => violates later;"), &["test"]).code, 1);
}

#[test]
fn every_failure_goes_on_to_a_claim_that_breaks_much_later() {
    let p = Project::new("every");
    let source = "shared x: u32 = 0;\nproc w { loop { fetch x += 1; } }\ninvariant early: x < 3;\ninvariant late: x < 30000;\n";
    let args = ["check", "--json", "--no-liveness", "--max-states", "40000"];
    let first = p.run(source, &args);
    assert_eq!((first.code, first.claim("early").as_str(), first.claim("late").as_str()), (1, "broken broken", "undecided unchecked"), "{}", first.text);
    let every = p.run(source, &[&args[..], &["--every-failure"]].concat());
    assert_eq!((every.code, every.claim("early").as_str(), every.claim("late").as_str()), (1, "broken broken", "broken broken"), "{}", every.text);
}

#[test]
fn nothing_is_settled_past_a_step_that_panics() {
    let p = Project::new("crash");
    let source = "shared x: u8 = 0;\nproc a { store x = 1; assert!(false); store x = 9; }\ninvariant small: x <= 1;\ninvariant none: x == 0;\nproperty ends: eventually (x == 9);\n";
    let run = p.run(source, &["check", "--json"]);
    let claims = ["panic", "small", "none", "ends", "deadlock"].map(|id| run.claim(id));
    let open = "undecided unchecked";
    assert_eq!((run.code, claims.each_ref().map(String::as_str)), (1, ["broken broken", open, open, open, open]), "{}", run.text);
    assert!(run.text.contains("no run was followed past a step that breaks `panic`"), "{}", run.text);
}

#[test]
fn a_parameter_domain_too_wide_to_list_is_refused_and_breaks_no_claim() {
    let p = Project::new("wide_domain");
    let source = "spec Wide {\n    var x: u64 = 0;\n    action set(v in 0..18446744073709551615u64) { x = v; }\n    invariant same: x == x;\n}\n";
    let run = p.run(source, &["check", "--spec", "Wide", "--no-liveness"]);
    assert_eq!(run.code, 3, "{}", run.text);
    assert!(
        run.text.contains("action `set` ranges parameter `v` over `0 .. 18446744073709551615u64`, 18446744073709551615 values"),
        "{}",
        run.text
    );
    assert!(run.text.contains("cannot enumerate this domain") && run.text.contains("`danger prove`"), "{}", run.text);
    assert!(!run.text.contains("BROKEN") && !run.text.contains("capacity overflow"), "{}", run.text);
    let narrow = p.run(&source.replace("18446744073709551615u64", "4u64"), &["check", "--spec", "Wide", "--no-liveness"]);
    assert_eq!(narrow.code, 0, "{}", narrow.text);
}

#[test]
fn an_overflow_of_either_kind_breaks_the_overflow_claim() {
    let p = Project::new("overflow");
    for body in ["fetch x += 100;", "let t: u8 = load x; store x = t + 100;"] {
        let run = p.run(&format!("shared x: u8 = 200;\nproc w {{ {body} }}\ninvariant some: x >= 0;"), &["check", "--json"]);
        assert_eq!((run.code, run.claim("overflow").as_str(), run.claim("panic").as_str()), (1, "broken broken", "undecided unchecked"), "{}", run.text);
    }
}

#[test]
fn a_property_left_out_or_never_tested_stays_open() {
    let p = Project::new("liveness");
    let source = "shared x: u8 = 0;\nproc w { store x = 1; }\nproperty tried: x == 0 leads_to x == 1;\nproperty never: x == 5 leads_to x == 6;";
    let run = p.run(source, &["check", "--json"]);
    assert_eq!((run.code, run.claim("tried").as_str(), run.claim("never").as_str()), (2, "settled checked", "undecided unchecked"));
    let skipped = p.run(source, &["check", "--json", "--no-liveness"]);
    assert_eq!((skipped.code, skipped.claim("tried").as_str()), (2, "undecided unchecked"));
}

#[test]
fn a_constraint_narrows_what_is_settled() {
    let p = Project::new("constraint");
    let run = p.run("shared x: u32 = 0;\nmodel { constraint x < 5; }\nproc w { loop { fetch x += 1; } }\ninvariant small: x <= 5;", &["check", "--json"]);
    assert_eq!((run.code, run.claim("small").as_str()), (0, "settled checked"));
    assert!(run.text.contains(r#""scope":"constrained""#) && !run.text.contains(r#""scope":"model""#), "{}", run.text);
}

#[test]
fn a_proof_within_a_constraint_on_a_param_says_so_and_only_where_it_needs_it() {
    if !start::live_z3() {
        return;
    }
    let p = Project::new("limited");
    let source = "param N: u64 = 2;\nmodel { N = 2; constraint N <= 1000000; }\nshared x: u64 = 0;\n\
                  proc p[i in 0..2] { store x = N; }\ninvariant small: x <= 1000000;\ninvariant set: x == 0 || x == N;";
    let run = p.run(source, &["check", "--prove"]);
    assert_eq!(run.code, 0, "{}", run.text);
    let line = |id: &str| run.text.lines().find(|l| l.contains(&format!("ok        {id} "))).unwrap_or_else(|| panic!("{}", run.text));
    assert!(line("small").contains("proved, every value of the params where N <= 1000000"), "{}", run.text);
    assert!(line("set").contains("proved, every value of the params  "), "{}", run.text);
    let json = p.run(source, &["check", "--prove", "--json"]);
    assert_eq!(json.text.matches(r#""scope":"limited""#).count(), 1, "{}", json.text);
    assert!(!json.text.contains(r#""scope":"model""#), "{}", json.text);
}

#[test]
fn a_claim_names_a_position_by_its_statement() {
    let p = Project::new("position");
    let source = |claims: &str| {
        format!(
            "shared x: u8 = 0;\nshared m: Mutex<u8> = 0;\nproc w {{ store x = 1; lock g = m {{ *g = 1; }} let t = load x; store x = 1; }}\n\
             proc q {{ store x = 1; }}\n{claims}"
        )
    };
    let good = "invariant first: !w.at(\"store x = 1\", 1) || !w.at(\"store x = 1\", 2);\n\
                invariant read: !w[0].at(\"load x\") || *m == 1;\ninvariant locked: !w[0].at(\"lock g = m\") || x == 1;\n\
                property ends: eventually w.at(\"store x = 1\", 2);\n";
    let run = p.run(&source(good), &["check"]);
    assert_eq!(run.code, 0, "{}", run.text);
    let bad = p.run(&source("invariant never: !w.at(\"store x = 1\", 2);"), &["check"]);
    assert!(bad.code == 1 && bad.text.contains("never"), "{}", bad.text);
    for (claim, why) in [
        ("w.at(\"store x = 2\")", "`w` does not stop before a statement `store x = 2`"),
        ("w.at(\"store x = 1\", 3)", "number 3"),
        ("q.at(\"load x\")", "`q` does not stop before a statement `load x`"),
    ] {
        let run = p.run(&source(&format!("invariant wrong: !{claim};")), &["check"]);
        assert!(run.code == 4 && run.text.contains("m.dg:5") && run.text.contains(why) && run.text.contains("`store x = 1`"), "{claim}\n{}", run.text);
    }
    let reduced = "shared x: u8 = 0;\n#[derive(Clone, Copy)] enum M { Ping }\n\
        proc w { store x = 1; send to q: M::Ping; }\n\
        proc q mailbox<M> { receive { M::Ping => {} } }\n\
        lemma after_store: !w.at(\"send to q : M::Ping\") || x == 1;\n\
        invariant done_one: !w.done() || x == 1;\n";
    let checked = p.run(reduced, &["check"]);
    assert_eq!(checked.code, 0, "{}", checked.text);
}

#[test]
fn expects_a_specs_lemma_and_proves_a_split_spec_by_cases() {
    if !start::live_z3() {
        return;
    }
    let p = Project::new("spec_lemma_split");
    let source = "param N: u64 = 3;
spec Two {
    var x: u64 = 0;
    var y: u64 = 0;
    action up() when x < N { x += 1; y += 1; }
    invariant le: y <= N;
    lemma same: x == y;
}
spec Split {
    var s: [u64; 2] = [0; 2];
    action step(k: u64 in 0..2) when s[0] < 2 split on s[0] in 0..2 {
        if s[0] == 0 { s[0] = 1; s[1] = 1; } else { s[0] = 2; s[1] = 2; }
    }
    invariant bounded: s[1] <= 2;
    lemma tied: s[0] == s[1];
}
expect [] => proved same;
expect [] => proved tied;
expect [] => proved bounded;
";
    let tested = p.run(source, &["test"]);
    assert_eq!(tested.code, 0, "{}", tested.text);
    let checked = p.run(source, &["check", "--spec", "Split", "--prove"]);
    assert_eq!(checked.code, 0, "{}", checked.text);
}

#[test]
fn an_acceptance_excuses_a_gap_and_goes_stale_with_it() {
    let p = Project::new("accept");
    let accepts: String = ["small", "panic", "overflow", "deadlock", "leak"].map(|id| format!("accept {id}: \"why {id}\";\n")).concat();
    let gap = p.run(&format!("{COUNTER}{accepts}"), &["check", "--json", "--max-states", "2"]);
    assert_eq!((gap.code, gap.claim("small").as_str()), (0, "accepted unchecked"), "{}", gap.text);
    assert!(gap.text.contains(r#""overall":"accepted""#) && gap.text.contains(r#""accepted":"why overflow""#));
    let stale = p.run(&format!("{COUNTER}accept leak: \"why\";"), &["check", "--json"]);
    assert_eq!(stale.code, 4, "{}", stale.text);
    assert!(stale.text.contains(r#""outcome":"error","verdict":null"#) && stale.text.contains(r#""stale_acceptances":["leak"]"#), "{}", stale.text);
    let tested = p.run(&format!("{COUNTER}accept leak: \"why\";\nexpect [] => pass;"), &["test"]);
    assert_eq!(tested.code, 4, "{}", tested.text);
    let unknown = p.run(&format!("{COUNTER}accept lead: \"why\";"), &["check"]);
    assert!(unknown.code == 4 && unknown.text.contains("m.dg:4") && unknown.text.contains("names no claim"), "{}", unknown.text);
}

#[test]
fn a_proof_past_an_endless_search_names_what_is_still_open() {
    if !start::live_z3() {
        return;
    }
    let p = Project::new("ticket");
    let args = ["check", "--json", "--prove", "--max-states", "2000"];
    let run = p.run(TICKET, &args);
    assert_eq!(run.code, 2, "{}", run.text);
    for (claim, status) in [("exclusion", "settled proved"), ("deadlock", "settled proved"), ("panic", "settled proved"), ("overflow", "undecided unproved")] {
        assert_eq!(run.claim(claim), status, "{claim}: {}", run.text);
    }
    assert!(run.text.contains("times overflows here. No run was taken that far"), "{}", run.text);

    let accepted = p.run(&format!("{TICKET}accept overflow: \"2^32 tickets\";"), &args);
    assert_eq!(accepted.code, 0, "no other claim rests on the overflow: {}", accepted.text);

    let test = p.run(&format!("{TICKET}expect [] => proved exclusion;"), &["test", "--max-states", "2000"]);
    assert_eq!(test.code, 0, "{}", test.text);
}

#[test]
fn an_accepted_overflow_settles_nothing_that_rests_on_it() {
    if !start::live_z3() {
        return;
    }
    let p = Project::new("resting");
    let source = "shared a: u8 = 0;\nshared b: u8 = 0;\nproc p { loop { fetch a += 1; fetch b += 1; } }\ninvariant lag: b <= a;\n";
    let accepted = format!("{source}accept overflow: \"it restarts\";\n");
    let run = p.run(&accepted, &["check", "--json", "--prove", "--max-states", "100"]);
    assert_eq!((run.code, run.claim("lag").as_str()), (2, "undecided proved"), "{}", run.text);
    assert!(run.text.contains(r#""given":["overflow"]"#) && run.text.contains(r#""next":"settle `overflow`""#), "{}", run.text);

    let test = |line: &str| p.run(&format!("{source}expect [] => {line};"), &["test", "--max-states", "100"]);
    let exact = test("proved lag given overflow");
    assert_eq!(exact.code, 0, "{}", exact.text);
    for wrong in ["proved lag", "proved lag given overflow, panic", "proved overflow"] {
        let run = test(wrong);
        assert_eq!(run.code, 2, "{wrong}: {}", run.text);
    }
}

/// A proof at the model's own sizes does not pass for one at every size.
#[test]
fn an_expected_proof_can_ask_for_every_size() {
    if !start::live_z3() {
        return;
    }
    let p = Project::new("every-size");
    let source = "param N: usize = 2;\nparam M: u64 = 3;\nmodel { constraint M <= 9; }\nshared x: u64 = 0;\nproc p[i in 0..N] { store x = M; }\n\
                  invariant set: x == 0 || x == M;\ninvariant small: x <= 9;\n";
    for (line, code) in [
        ("proved set for every size", 0),
        ("proved small for every size", 0),
    ] {
        let test = p.run(&format!("{source}expect [] => {line};"), &["test"]);
        assert_eq!(test.code, code, "{line}: {}", test.text);
    }
    let only_two = "param N: usize = 2;\nshared c: u64 = 0;\nproc p[i in 0..N] { fetch c += 1; }\nproperty both: eventually c == 2;\n";
    for (line, code) in [("proved both", 0), ("proved both for every size", 1)] {
        let test = p.run(&format!("{only_two}expect [] => {line};"), &["test"]);
        assert_eq!(test.code, code, "{line}: {}", test.text);
    }
    let typo = p.run(&format!("{source}expect [] => proved set for all;"), &["test"]);
    assert!(typo.code == 4 && typo.text.contains("comes `every size`"), "{}", typo.text);
}

#[test]
fn an_endless_search_names_the_word_that_grows_and_a_step_that_ends_it() {
    let p = Project::new("endless");
    let cut = p.run(TICKET, &["check", "--json", "--max-states", "2000"]);
    assert_eq!(cut.code, 2, "{}", cut.text);
    assert!(cut.text.contains("`next` and `serving` kept growing, to ") && cut.text.contains(r#""next":"check again with --prove, "#), "{}", cut.text);
    assert!(!cut.text.contains(r#""next":"check again with --max-states"#), "{}", cut.text);
    if !start::live_z3() {
        return;
    }
    // The prover cannot read `leading_zeros`, so the search is all there is.
    let unread = "shared n: u64 = 0;\nproc w {\n    loop {\n        let v = fetch n += 1;\n        if v.leading_zeros() == 0 { store n = 0; }\n    }\n}\ninvariant low: n < 1000000;\nmodel { }\n";
    let refused = p.run(unread, &["check", "--json", "--prove", "--max-states", "2000"]);
    let constraint = refused.text.split(r#""next":"add `"#).nth(1).unwrap_or_else(|| panic!("{}", refused.text)).split('`').next().unwrap();
    let ended = p.run(&unread.replace("model { }", &format!("model {{ {constraint} }}")), &["check", "--json", "--prove"]);
    assert_eq!((ended.code, ended.claim("low").as_str()), (0, "settled checked"), "{constraint}: {}", ended.text);
    assert!(ended.text.contains(r#""scope":"constrained""#) && !ended.text.contains(r#""scope":"every""#), "{}", ended.text);

    // The prover's stuck step says more than the search that was cut short.
    let false_claim = TICKET.replace("invariant exclusion", "invariant close: next <= serving + 1;\ninvariant exclusion").replace("N = 2;", "N = 1;");
    let stuck = p.run(&false_claim, &["check", "--json", "--prove", "--max-states", "2000"]);
    assert_eq!(stuck.claim("close"), "undecided unproved", "{}", stuck.text);
}

#[test]
fn a_run_at_other_params_keeps_a_searched_claim_open() {
    if !start::live_z3() {
        return;
    }
    let p = Project::new("elsewhere");
    let source = "param N: usize = 8;\nmodel { N = 1; }\nshared x: u8 = 0;\nproc w[i in 0..N] { fetch x += 1; }\ninvariant one: x <= 1;\n";
    assert_eq!(p.run(source, &["check", "--json"]).code, 0);
    let run = p.run(source, &["check", "--json", "--prove"]);
    assert_eq!((run.code, run.claim("one").as_str()), (2, "undecided unproved"), "{}", run.text);
    let model = run.text.split("add `").nth(1).unwrap().split('`').next().unwrap().to_owned();
    let found = p.run(&format!("{source}{model}\n"), &["check", "--json", "--model", "other"]);
    assert_eq!((found.code, found.claim("one").as_str()), (1, "broken broken"), "{model}\n{}", found.text);
}

#[test]
fn a_run_too_deep_for_the_search_is_repeated_by_its_own_steps() {
    if !start::live_z3() {
        return;
    }
    let p = Project::new("unreached");
    let words = ["a", "b", "c", "d", "e"];
    let deep: String = words.iter().map(|w| format!("shared {w}: u8 = 0;\nproc p{w} {{ loop {{ let v: u8 = load {w}; store {w} = v + 1; }} }}\n")).collect();
    let deep = p.run(&format!("{deep}invariant low: a < 40;\n"), &["check", "--json", "--prove", "--max-states", "30000"]);
    assert_eq!((deep.code, deep.claim("low").as_str()), (1, "broken broken"), "{}", deep.text);
    assert!(deep.text.contains("a run reaches a state that violates it"), "{}", deep.text);
    let large = p.run("param N: u64 = 8;\nmodel { N = 2; }\nshared x: u64 = N;\nproc p { store x = 0; }\ninvariant low: x < 1000;\n", &["check", "--json", "--prove"]);
    assert_eq!((large.code, large.claim("low").as_str()), (2, "undecided unproved"), "{}", large.text);
    assert!(large.text.contains("is too large to run"), "{}", large.text);
}

#[test]
fn a_proof_with_fine_steps_covers_the_moment_before_a_release_and_a_message() {
    if !start::live_z3() {
        return;
    }
    let p = Project::new("fine");
    let lock = "shared m: Mutex<u32> = 0;\nshared busy: u32 = 0;\nproc w[i in 0..2] { loop { lock g = m { store busy = 1; store busy = 0; } } }\ninvariant ok: busy <= 1;\n";
    let send = "#[derive(Clone, Copy)]\nenum Msg { Go }\nshared x: u32 = 0;\naux most: u32 = 0;\n\
                proc r mailbox<Msg> { receive { Msg::Go => { aux { most = 1; } } } }\n\
                proc s { store x = 1; send to r: Msg::Go; }\ninvariant ok: most <= x;\n";
    let array = "shared m: [Mutex<u32>; 2] = [0; 2];\nproc w[i in 0..2] { let k: usize = choose(0..2); lock g = m[k] { *g = 1; } }\ninvariant ok: m[0] <= 1;\n";
    for source in [lock, send, array] {
        for args in [&["check", "--json", "--prove"][..], &["check", "--json", "--prove", "--fine"], &["check", "--json", "--prove", "--fine", "--max-states", "2"]] {
            let out = p.run(source, args);
            assert_eq!(out.claim("ok"), "settled proved", "{args:?}\n{source}\n{}", out.text);
        }
    }
    for (source, was, is) in [(lock, "busy <= 1", "busy < 1"), (send, "most <= x", "x <= most")] {
        assert_eq!(p.run(&source.replace(was, is), &["check", "--json", "--prove", "--fine"]).claim("ok"), "broken broken");
    }
}

#[test]
fn the_other_explorers_prose_settles_no_more_than_it_says() {
    let p = Project::new("mir");
    let answer = |said: &str, code: i32, args: &[&str]| {
        let host = format!("cat > /dev/null; echo \"{COMPARED}\"; printf '{said}\\n'; exit {code}");
        let args: Vec<&str> = ["check", "--json", "--explorer", "mir"].iter().chain(args).copied().collect();
        p.with(PLAIN, &args, &[("DANGER_BUILD_HOST", &host)])
    };
    let pass = answer("RESULT: PASS, 6 states", 0, &[]);
    assert_eq!((pass.code, pass.claim("small").as_str()), (0, "settled checked"), "{}", pass.text);
    let named = answer("INVARIANT VIOLATED: `small`\\nRESULT: FAIL, 6 states", 1, &[]);
    assert_eq!((named.code, named.claim("small").as_str(), named.claim("leak").as_str()), (1, "broken broken", "undecided unchecked"));
    let unnamed = answer("DATA RACE\\nRESULT: FAIL, 6 states", 1, &[]);
    assert_eq!((unnamed.code, unnamed.claim("small").as_str()), (1, "undecided unchecked"), "{}", unnamed.text);
    let replay = answer("Replay:\\nRESULT: PASS, 0 states", 0, &["--", "--replay", "0"]);
    assert!(replay.code == 0 && !replay.text.contains("settled"), "{}", replay.text);
    for (said, code) in [("RESULT: PASS, 6 states", 1), ("RESULT: FAIL, 6 states", 0), ("no answer", 0), ("no answer", 1)] {
        let odd = answer(said, code, &[]);
        assert!(odd.code == 4 && !odd.text.contains(r#""outcome":"settled""#), "{said} {code}: {}", odd.text);
    }
    let killed = answer("RESULT: PASS, 6 states", 137, &[]);
    assert_eq!((killed.code, killed.claim("small").as_str()), (2, "undecided unchecked"), "{}", killed.text);
}

/// What a toolchain prints whose explorer passed the comparison.
const COMPARED: &str = "  - this explorer runs models by version 5 of Danger\u{27}s rules";

/// A build host that answers every check with these lines.
fn host(lines: &[&str], code: i32) -> String {
    format!("cat > /dev/null; printf '%s\\n' {}; exit {code}", lines.iter().map(|l| format!("'{}'", l.replace('\'', "'\\''"))).collect::<Vec<_>>().join(" "))
}

#[test]
fn a_pass_of_the_mir_explorer_stands_only_for_what_was_compared() {
    let p = Project::new("covered");
    let (pass, fail) = (host(&["RESULT: PASS, 6 states"], 0), host(&["INVARIANT VIOLATED: `c`", "RESULT: FAIL, 6 states"], 1));
    let compared = host(&[COMPARED, "RESULT: PASS, 6 states"], 0);
    let plain = "shared x: u8 = 0;\nproc p { store x = 1; }\ninvariant c: x < 2;\n";
    let pauses = "shared x: u8 = 0;\nproc p { pause; store x = 1; }\ninvariant c: x < 2;\n";
    for (source, said, why) in [(plain, &pass, "has not passed the comparison"), (pauses, &pass, "has not passed the comparison"), (pauses, &compared, "`pause` at line 2 is not among")] {
        for args in [&["check", "--explorer", "mir"][..], &["check", "--explorer", "mir", "--fine"]] {
            let run = p.with(source, args, &[("DANGER_BUILD_HOST", said)]);
            assert!(run.code == 3 && run.text.contains("RESULT: REFUSED") && !run.text.contains("RESULT: PASS") && run.text.contains(why), "{}", run.text);
            let run = p.with(source, &[args, &["--json"]].concat(), &[("DANGER_BUILD_HOST", said)]);
            assert_eq!((run.code, run.claim("c").as_str()), (3, "undecided unchecked"), "{}", run.text);
            assert!(run.text.contains(r#""outcome":"refused""#) && run.text.contains(why) && run.text.contains(r#""next":"check again with --explorer local""#), "{}", run.text);
            let broken = p.with(source, &[args, &["--json"]].concat(), &[("DANGER_BUILD_HOST", &fail)]);
            assert_eq!((broken.code, broken.claim("c").as_str()), (1, "broken broken"), "{}", broken.text);
        }
    }
    let run = p.with(plain, &["check", "--explorer", "mir", "--json"], &[("DANGER_BUILD_HOST", &compared)]);
    assert_eq!((run.code, run.claim("c").as_str()), (0, "settled checked"), "{}", run.text);
}

/// Two stores to `M` run in one step here, so no engine but the MIR explorer may judge the claim.
#[test]
fn state_that_only_rust_code_knows_is_never_passed_over() {
    let source = "use std::sync::atomic::{AtomicU8, Ordering::SeqCst};\nstatic M: AtomicU8 = AtomicU8::new(0);\nshared x: u8 = 0;\nproc p { M.store(1, SeqCst); M.store(2, SeqCst); }\nproc q { let n: u8 = M.load(SeqCst); store x = n; }\ninvariant c: x != 1;\nexpect [] => pass;\n";
    let p = Project::new("hidden");
    // An atomic counts as `shared` state, and the search finds the run in which `q` reads the 1.
    for args in [&["check", "--json"][..], &["check", "--json", "--fine"], &["check", "--json", "--prove"]] {
        let run = p.run(source, args);
        assert_eq!((run.code, run.claim("c").as_str()), (1, "broken broken"), "{args:?}: {}", run.text);
    }
    assert_eq!(p.run(source, &["test"]).code, 1);
    assert_ne!(p.run(source, &["prove"]).code, 0);
    let fixed = p.run(&source.replace("M.store(1, SeqCst); ", ""), &["check", "--json"]);
    assert_eq!((fixed.code, fixed.claim("c").as_str()), (0, "settled checked"), "{}", fixed.text);
    let helped = source.replace("proc q { let n: u8 = M.load(SeqCst);", "fn read() -> u8 { M.load(SeqCst) }\nproc q { let n: u8 = read();");
    assert_eq!(p.run(&helped, &["check"]).code, 1);
    // A sum wraps, which no operation on `shared` state does.
    let source = &source.replace("M.store(1, SeqCst); M.store(2, SeqCst);", "M.fetch_add(1, SeqCst); M.fetch_add(1, SeqCst);");
    for args in [&["check"][..], &["check", "--fine"], &["check", "--prove"], &["test"], &["prove"]] {
        let run = p.run(source, args);
        assert!(run.code != 0 && run.text.contains("m.dg:2") && run.text.contains("declare it `shared`") && !run.text.contains("PASS"), "{args:?}: {}", run.text);
    }
}

/// Only a model that needs its package goes to a configured MIR explorer without being asked.
#[test]
fn a_package_checks_each_model_where_it_can_be_judged() {
    const PLAIN: &str = "shared x: u8 = 0;\nproc p { store x = 1; }\ninvariant c: x < 2;\nexpect [] => pass;\n";
    const LATE: &str = "shared x: u8 = 0;\nproc p { let a: u8 = 3; store x = 1; }\ninvariant c: !(p[0].a == 3 && x == 0);\nexpect [] => pass;\n";
    const GATE: &str = "shared m: Mutex<u8> = 0;\npub fn put(n: u8) { lock v = m { *v = n; } }\n";
    const CALLS: &str = "aux last: u8 = 0;\nproc p { crate::gate::put(1); aux { last = 1; } }\ninvariant c: true;\nexpect [] => pass;\n";
    let framed = |line: &str| format!("cat > /dev/null; printf 'danger-mir-v1 0 0 5 23 0\\n%s\\n' '{line}'");
    let (pass, fail) = (host(&["RESULT: PASS, 6 states"], 0), host(&["INVARIANT VIOLATED: `c`", "RESULT: FAIL, 6 states"], 1));

    let p = Project::new("package-alone");
    p.package(&[("model", PLAIN)]);
    for said in [&pass, &fail] {
        let run = p.execute(&["check"], &[("DANGER_BUILD_HOST", said)]);
        assert!(run.code == 0 && run.text.contains("local checker, as this model calls nothing outside its file") && run.text.contains("RESULT: PASS, 3 states"), "{}", run.text);
        let run = p.execute(&["check", "--json"], &[("DANGER_BUILD_HOST", said)]);
        assert!(run.code == 0 && run.text.contains(r#""explorer":"local""#), "{}", run.text);
    }
    assert_eq!(p.execute(&["check", "--explorer", "mir"], &[("DANGER_BUILD_HOST", &pass)]).code, 3);
    assert_eq!(p.execute(&["check"], &[]).code, 0);

    let p = Project::new("package-far");
    p.package(&[("gate", GATE), ("model", CALLS)]);
    let run = p.execute(&["check"], &[("DANGER_BUILD_HOST", &pass)]);
    assert!(run.code == 3 && run.text.contains("RESULT: REFUSED") && run.text.contains("next: move what the claims are about into a model"), "{}", run.text);
    let run = p.execute(&["test"], &[("DANGER_BUILD_HOST", &framed("RESULT: PASS, 6 states"))]);
    assert!(run.code != 0 && run.text.contains("expected pass, got refused"), "{}", run.text);
    assert_eq!(p.execute(&["check"], &[("DANGER_BUILD_HOST", &fail)]).code, 1);

    let p = Project::new("package-many");
    p.package(&[("gate", GATE), ("far", CALLS), ("late", LATE), ("plain", PLAIN)]);
    let run = p.execute(&["check"], &[("DANGER_BUILD_HOST", &pass)]);
    assert!(run.code == 1 && run.text.contains("the MIR explorer runs far"), "{}", run.text);
    assert!(run.text.contains("PASS  plain") && run.text.contains("FAIL  late") && run.text.contains("REFUSED  far"), "{}", run.text);
    let run = p.execute(&["check", "--json"], &[("DANGER_BUILD_HOST", &pass)]);
    assert!(run.text.contains(r#""explorer":"mixed""#) && run.text.contains(r#""--explorer","mir","--module","far""#) && run.text.contains(r#""--explorer","local","--module","plain""#), "{}", run.text);
    let run = p.execute(&["test"], &[("DANGER_BUILD_HOST", &framed("RESULT: PASS, 6 states"))]);
    assert!(run.code != 0 && run.text.contains("2 matched, 3 failed"), "{}", run.text);
}

/// Each program is in a state for one moment that its claim excludes: before a `send` that follows
/// other work, or after one that the process does not survive.
const MOMENTS: &[(&str, &str)] = &[
    ("a store, then a send", "shared x: u64 = 0;
proc w { store x = 1; send to s: M::A; }
proc s mailbox<M> { receive { M::A => { } M::B => { } } }
invariant c: x == 0 || sent(M::A);"),
    ("two sends", "proc w { send to s: M::A; send to s: M::B; }
proc s mailbox<M> { receive { M::A => { } M::B => { } } receive { M::A => { } M::B => { } } }
invariant c: !sent(M::A) || sent(M::B);"),
    ("two sends, by what waits", "proc w { send to s: M::A; send to s: M::B; }
proc s mailbox<M> { receive { M::B => { } defer M::A; } receive { M::A => { } M::B => { } } }
invariant c: waiting(M::A) <= waiting(M::B);"),
    ("a receive, then a send in its arm", "proc w { send to s: M::A; }
proc s mailbox<M> { receive { M::A => { send to t: M::B; } M::B => { } } }
proc t mailbox<M> { receive { M::A => { } M::B => { } } }
invariant c: !received(M::A) || sent(M::B);"),
    ("sends in a loop", "proc w { for k in 0usize..2 { send to s[k]: M::A; } }
proc s[i in 0..2] mailbox<M> { receive { M::A => { } M::B => { } } }
invariant c: !sent(M::A to s[0]) || sent(M::A to s[1]);"),
    ("a send under a lock", "shared x: Mutex<u64> = 0;
proc w { lock g = x { *g = 1; send to s: M::A; } }
proc s mailbox<M> { receive { M::A => { } M::B => { } } }
invariant c: *x == 0 || sent(M::A);"),
    ("a send in one branch", "shared x: u64 = 0;
proc w { store x = 1; if true { send to s: M::A; } }
proc s mailbox<M> { receive { M::A => { } M::B => { } } }
invariant c: x == 0 || sent(M::A);"),
    ("a send in a function", "shared x: u64 = 0;
fn tell() { send to s: M::A; }
proc w { store x = 1; tell(); }
proc s mailbox<M> { receive { M::A => { } M::B => { } } }
invariant c: x == 0 || sent(M::A);"),
    ("`aux` code between two sends", "aux flag: bool = false;
proc w { send to s: M::A; aux { flag = true; } send to s: M::B; aux { flag = false; } }
proc s daemon mailbox<M> { loop { receive { M::A => { } M::B => { } } } }
invariant c: !flag;"),
    ("a local between two sends", "proc w { let mut k: u8 = 0; send to s: M::A; k = 1; send to s: M::B; k = 2; label mid; }
proc s daemon mailbox<M> { loop { receive { M::A => { } M::B => { } } } }
invariant c: w[0].k != 1;"),
    ("a guard's data between two sends", "shared x: Mutex<u64> = 0;
proc w { lock g = x { *g = 1; send to s: M::A; *g = 0; } }
proc s daemon mailbox<M> { loop { receive { M::A => { } M::B => { } } } }
invariant c: *x == 0;"),
    ("a send in a machine", "proc w { send to s: M::A; }
machine s mailbox<M> { start state Idle { on M::A => { send to t: M::B; } on M::B => { } } }
proc t mailbox<M> { receive { M::A => { } M::B => { } } }
invariant c: !received(M::A) || sent(M::B);"),
    ("a send, then a failing assertion", "proc w { send to s: M::A; assert!(false); }
proc s mailbox<M> { receive { M::A => { } M::B => { } } }
invariant c: !sent(M::A);"),
    ("a send in a loop that then divides by zero", "proc w {
    let mut n: u64 = 1;
    let mut told: bool = false;
    while n < 3 { if n == 2 && !told { send to s: M::A; told = true; } n = n * 2 / (2 - n); }
}
proc s mailbox<M> { receive { M::A => { } M::B => { } } }
invariant c: !sent(M::A);"),
    ("a send in a branch, then a panic", "shared x: u64 = 0;
proc w { let seen: u64 = load x; if seen == 0 { send to s: M::A; } panic!(\"stop\"); }
proc s mailbox<M> { receive { M::A => { } M::B => { } } }
invariant c: !sent(M::A);"),
];

#[test]
fn a_claim_about_messages_is_judged_before_and_after_each_send() {
    let project = Project::new("moments");
    for (what, body) in MOMENTS {
        let source = format!("enum M {{ A, B }}\n{body}\n");
        for args in [&["check", "--json"][..], &["check", "--fine", "--json"]] {
            let run = project.run(&source, args);
            assert!(run.claim("c").starts_with("broken"), "{what}, {args:?}: {}", run.text);
        }
        if start::live_z3() {
            let run = project.run(&source, &["prove", "--fresh"]);
            assert!(run.code != 0 && !run.text.contains("invariant `c`: proved"), "{what}: {}", run.text);
        }
    }
}

#[test]
fn a_receiver_that_acts_between_two_sends_is_found() {
    let project = Project::new("between");
    let source = "enum M { A, B }
aux flag: bool = false;
proc w { send to s: M::A; aux { flag = true; } send to s: M::B; aux { flag = false; } }
proc s daemon mailbox<M> { loop { receive { M::A => { aux { assert!(!flag, \"seen early\"); } } M::B => { } } } }
invariant c: true;
";
    for args in [&["check", "--json"][..], &["check", "--fine", "--json"]] {
        let run = project.run(source, args);
        assert!(run.claim("panic").starts_with("broken") && run.text.contains("seen early"), "{args:?}: {}", run.text);
    }
}

const STORES_THEN_SENDS: &str = "enum M { A, B }
shared x: u64 = 0;
proc w { store x = 1; send to s: M::A; send to s: M::B; }
proc s mailbox<M> { receive { M::A => { } M::B => { } } receive { M::A => { } M::B => { } } }
invariant small: x <= 1;
";

/// How many states a run says it visited.
fn states(run: &Run) -> u64 {
    let end = run.text.rfind(" states").unwrap_or_else(|| panic!("{}", run.text));
    let digits: String = run.text[..end].chars().rev().take_while(|c| c.is_ascii_digit() || *c == ',').filter(char::is_ascii_digit).collect();
    digits.chars().rev().collect::<String>().parse().unwrap()
}

#[test]
fn a_send_is_a_step_only_where_a_claim_speaks_of_messages() {
    let project = Project::new("apart");
    let plain = states(&project.run(STORES_THEN_SENDS, &["check"]));
    let quiet = STORES_THEN_SENDS.replace("send to s: M::B;", "let unread: u64 = 1; send to s: M::B; let other: u64 = unread;");
    assert_eq!(states(&project.run(&quiet, &["check"])), plain, "code of its own does not make a step");
    for claim in ["invariant c: waiting(M::A) <= 1;", "lemma c: waiting(M::A) <= 1;\ntransition t: old.x <= x;", "property c: always eventually waiting(M::A) <= 1;"] {
        let run = project.run(&format!("{STORES_THEN_SENDS}{claim}"), &["check"]);
        assert!(run.code == 0 && states(&run) > plain, "{claim}: {plain}: {}", run.text);
    }
    let property = "property c: eventually (sent(M::A) && !sent(M::B));";
    let run = project.run(&format!("{STORES_THEN_SENDS}{property}"), &["check"]);
    assert_eq!(run.code, 0, "{}", run.text);
    let step = "transition c: sent(M::A);";
    let run = project.run(&format!("{STORES_THEN_SENDS}{step}"), &["check"]);
    assert!(run.code != 0 && run.text.contains("m.dg:6: `sent(..)` belongs in an invariant, a lemma or a property"), "{}", run.text);
}

#[test]
fn an_audit_and_a_test_run_judge_a_claim_between_sends() {
    let project = Project::new("audited");
    let held = format!("{STORES_THEN_SENDS}invariant c: !sent(M::B) || sent(M::A);\nexpect [] => pass;\n");
    assert_eq!(project.run(&held, &["test"]).code, 0);
    let run = project.run(&held, &["audit"]);
    assert!(run.code != 4 && !run.text.contains("internal error"), "{}", run.text);
    let run = project.run(&held.replace("!sent(M::B) || sent(M::A)", "!sent(M::A) || sent(M::B)"), &["test"]);
    assert!(run.code != 0 && run.text.contains("`c`"), "{}", run.text);
}

#[test]
fn a_trace_from_before_a_claim_about_messages_says_why_it_no_longer_fits() {
    let project = Project::new("traced");
    let steps = |all: &[(&str, &str)]| {
        let all: Vec<String> = all.iter().map(|(p, f)| format!(r#"{{"proc":"{p}","from":"{f}"}}"#)).collect();
        fs::write(project.0.join("t.json"), format!(r#"{{"mode":"coarse","steps":[{}]}}"#, all.join(","))).unwrap();
    };
    let told = format!("{STORES_THEN_SENDS}invariant c: waiting(M::A) <= 1;\n");
    steps(&[("w", "line 3: start"), ("w", "line 3: store x = 1;"), ("s", "line 4: start"), ("s", "line 4: receive"), ("s", "line 4: receive")]);
    let run = project.run(&told, &["check", "--trace", "t.json"]);
    assert!(run.code != 0 && run.text.contains("record it again"), "{}", run.text);
    let locks = "use std::sync::Mutex;\nshared m: Mutex<u8> = 0;\naux n: u8 = 0;\nproc p { lock v = m { } aux { n = 1; } lock v = m { } }\ninvariant c: n <= 1;\n";
    steps(&[("p", "line 4: start"), ("p", "line 4: lock v = m { }"), ("p", "line 4: lock v = m { }")]);
    let run = project.run(locks, &["check", "--trace", "t.json"]);
    assert!(run.code != 0 && run.text.contains("record it again"), "{}", run.text);
}

/// Each program releases `m` while `flag` is set and clears it right after, so another process can
/// take the lock and see it.
const RELEASES: &[(&str, &str)] = &[
    ("the end of a region", "proc p { lock v = m { aux { flag = true; } } aux { flag = false; } }"),
    ("a region that waits", "proc p { lock v = m until *v == 0 { aux { flag = true; } } aux { flag = false; } }"),
    ("the inner of two regions", "proc p { lock w = k { lock v = m { aux { flag = true; } } aux { flag = false; } } }"),
    ("the end of two regions", "proc p { lock w = k { lock v = m { aux { flag = true; } } } aux { flag = false; } }"),
    ("a region with work in it", "proc p { lock v = m { store x = 1; aux { flag = true; } } aux { flag = false; } }"),
    ("a region in a loop", "proc p { for i in 0..2u8 { aux { flag = false; } lock v = m { aux { flag = true; } } } aux { flag = false; } }"),
    ("a region at the end of a branch", "proc p { if true { lock v = m { aux { flag = true; } } } aux { flag = false; } }"),
    ("a `break` out of a region", "proc p { loop { lock v = m { aux { flag = true; } break; } } aux { flag = false; } }"),
    ("a `break` out of two regions", "proc p { loop { lock w = k { lock v = m { aux { flag = true; } break; } } } aux { flag = false; } }"),
    ("a `continue` out of a region", "proc p { let mut n: u8 = 0; while n < 2 { aux { flag = false; } n = n + 1; lock v = m { aux { flag = true; } if n < 2 { continue; } } } aux { flag = false; } }"),
    ("a region in a function", "fn work(n: u8) -> Result<u8, u8> { lock v = m { aux { flag = true; } } Ok(n) }
proc p { let r: Result<u8, u8> = work(1); aux { flag = false; } }"),
    ("a `return` out of a region in a function", "fn work(n: u8) -> u8 { lock v = m { aux { flag = true; } if n == 1 { return 2; } } 3 }
proc p { let r: u8 = work(1); aux { flag = false; } }"),
    ("a `?` out of a region", "fn odd(n: u8) -> Result<u8, u8> { if n == 1 { return Err(n); } Ok(n) }
fn work(n: u8) -> Result<u8, u8> { lock v = m { aux { flag = true; } let a: u8 = odd(n)?; *v = a; } Ok(n) }
proc p { let r: Result<u8, u8> = work(1); aux { flag = false; } }"),
    ("a `return` that ends the process", "proc p { lock v = m { aux { flag = true; } return; } }"),
    ("a region, then a send", "proc p { lock v = m { aux { flag = true; } } send to s: 1; aux { flag = false; } }
proc s daemon mailbox<u8> { loop { receive { _ => { } } } }"),
];

#[test]
fn another_process_can_take_a_lock_as_soon_as_it_is_released() {
    let project = Project::new("released");
    for (what, body) in RELEASES {
        let shared = "use std::sync::Mutex;\nshared m: Mutex<u8> = 0;\nshared k: Mutex<u8> = 0;\nshared x: u8 = 0;\naux flag: bool = false;\n";
        let watched = format!("{shared}{body}\nproc q {{ lock v = m {{ aux {{ assert!(!flag, \"seen\"); }} }} }}\ninvariant c: true;\n");
        let claimed = format!("{shared}{body}\nproc q {{ }}\ninvariant c: !flag;\n");
        for args in [&["check", "--json"][..], &["check", "--fine", "--json"]] {
            let run = project.run(&watched, args);
            assert!(run.claim("panic").starts_with("broken") && run.text.contains("seen"), "{what}, {args:?}: {}", run.text);
            let run = project.run(&claimed, args);
            assert!(run.claim("c").starts_with("broken"), "{what}, {args:?}: {}", run.text);
        }
        if start::live_z3() {
            let run = project.run(&claimed, &["prove", "--fresh"]);
            assert!(run.code != 0 && !run.text.contains("invariant `c`: proved"), "{what}: {}", run.text);
            let run = project.run(&watched, &["check", "--prove", "--json"]);
            assert!(run.claim("panic").starts_with("broken"), "{what}: {}", run.text);
        }
    }
}

#[test]
fn a_release_ends_a_step_only_where_somebody_can_tell() {
    let project = Project::new("quiet");
    let of = |behind: &str, claim: &str| {
        let source = format!("use std::sync::Mutex;\nshared m: Mutex<u8> = 0;\nproc p[i in 0..2] {{ let mut a: u8 = 0; lock v = m {{ *v = 1; }} {behind} lock v = m {{ *v = a; }} }}\ninvariant c: {claim};\n");
        let run = project.run(&source, &["check"]);
        assert_eq!(run.code, 0, "{}", run.text);
        states(&run)
    };
    let plain = of("a = 1;", "*m <= 1");
    assert_eq!(of("a = 0 + 1; let b: u8 = a;", "*m <= 1"), plain, "nobody reads `a` or `b`");
    assert!(of("a = 1;", "p[0].a <= 1") > plain, "a claim reads `a`");
    assert!(of("a = 1; assert!(a == 1);", "*m <= 1") > plain, "the assertion can fail");
}

/// The checker, the audit and the native build have types of their own, and a model may use the names.
#[test]
fn a_model_may_name_its_types_like_those_of_the_generated_code() {
    let names = ["State", "Globals", "View", "Status", "Invariant", "LeadsTo", "Refinement", "RefinementOf", "Transition", "TheModel", "pLocals", "WatchState", "WatchMonitor", "CounterSpecModel"];
    let types: String = names.iter().map(|n| format!("#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]\nenum {n} {{ Idle, Busy }}\n")).collect();
    let uses: String = names.iter().map(|n| format!("    let l{n}: {n} = if a == 0 {{ {n}::Idle }} else {{ {n}::Busy }};\n")).collect();
    let after: String = names.iter().map(|n| format!("    assert!((l{n} == {n}::Idle) == (a == 0));\n")).collect();
    let source = format!(
        "{types}#[derive(Clone)]\nstruct Put {{ v: u64 }}\nshared x: Atomic<u64> = 0;\n\
         proc p[i in 0..2] {{\n    let a: u64 = load x;\n{uses}    store x = 1;\n{after}    aux {{ announce(Put {{ v: a }}); }}\n}}\n\
         monitor Watch observes Put {{ start state Low {{ on Put {{ v }} if v > 1 => {{ assert!(false); }} }} }}\n\
         spec Counter {{ var n: u64 = 0; action up() {{ n = 1; }} }}\nrefines Counter {{ n: x }}\n\
         invariant small: x <= 1;\ntransition grows: old.x <= x;\nproperty ends: eventually p[0].done();\nexpect [] => pass;\n"
    );
    let project = Project::new("names");
    for verb in [&["check"][..], &["audit"], &["run"]] {
        let run = project.with(&source, verb, &[]);
        assert!(!run.text.contains("error") && run.code != 4, "{verb:?}: {}", run.text);
    }
}

#[test]
fn aux_code_behind_a_lock_is_called_a_step_of_its_own() {
    let project = Project::new("apart-aux");
    let source = "shared m: Mutex<u8> = 0;\naux ghost: u8 = 0;\nproc p[i in 0..2] {\n    lock g = m { *g += 1; INSIDE }\n    BEHIND\n}\ninvariant counted: *m == ghost;\n";
    let behind = source.replace("INSIDE", "").replace("BEHIND", "aux { ghost += 1; }");
    let run = project.run(&behind, &["check"]);
    assert!(run.code == 1 && run.text.contains("warning: m.dg:5: this `aux` is not atomic with the `lock m` block of line 4"), "{}", run.text);
    let run = project.run(&behind, &["check", "--json"]);
    assert!(run.text.contains(r#""warnings":[{"line":5,"text":"this `aux` is not atomic"#), "{}", run.text);
    let run = project.run(&source.replace("INSIDE", "aux { ghost += 1; }").replace("BEHIND", ""), &["check"]);
    assert!(run.code == 0 && !run.text.contains("warning: m.dg"), "{}", run.text);
}

/// The checker cannot name a file that a step reads, but the step does not always end the same.
#[test]
fn a_step_that_reads_a_counter_in_a_file_gives_no_verdict() {
    let count = "fn count() -> u8 { std::fs::read_to_string(\"count\").ok().and_then(|t| t.parse().ok()).unwrap_or(0) }\nfn set(n: u8) { std::fs::write(\"count\", n.to_string()).unwrap(); }\n";
    let models = [
        "proc p[i in 0..2] { let n: u8 = count(); set((n + 1) % 7); store x = n; }",
        "proc q { let n: u8 = count(); store x = n; }\nproc p { set(3); store y = 1; }",
        "proc p { set(3); store y = 1; }\nproc q { let n: u8 = count(); store x = n; }",
    ];
    for body in models {
        let p = Project::new("file");
        let source = format!("{count}shared x: u8 = 0;\nshared y: u8 = 0;\n{body}\ninvariant small: x < 200;\nexpect [] => pass;\n");
        for args in [&["check"][..], &["check", "--fine"], &["check", "--json"], &["test"]] {
            let _ = fs::remove_file(p.0.join("count"));
            let run = p.run(&source, args);
            let refused_channel = run.code == 4 && run.text.contains("declare it `shared`");
            let refused_nondet = run.code == 3 && run.text.contains("always end the same");
            assert!((refused_channel || refused_nondet) && !run.text.contains("RESULT: PASS"), "{args:?}: {}", run.text);
        }
    }
    let p = Project::new("fixed-file");
    fs::write(p.0.join("count"), "4").unwrap();
    let run = p.run(&format!("{count}shared x: u8 = 0;\nproc p[i in 0..2] {{ let n: u8 = count(); store x = n; }}\ninvariant small: x < 5;\n"), &["check"]);
    assert_eq!(run.code, 0, "{}", run.text);
}

#[test]
fn a_check_does_not_wait_for_the_search_of_another() {
    use std::io::{BufRead, BufReader};
    let source = "shared x: u64 = 0;\nvariant two;\nmodel small { constraint x < 5; }\nproc p[i in 0..2] { loop { fetch x += if two { 2 } else { 1 }; } }\ninvariant c: x != 9 || !two;\n";
    let p = Project::new("beside");
    fs::write(p.0.join("m.dg"), source).unwrap();
    let mut first = start::prover()
        .current_dir(&p.0)
        .env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
        .env("DANGER_TARGET_DIR", p.0.join("cache"))
        .args(["check", "m.dg", "--allow-slow-storage"])
        .stdout(std::process::Stdio::piped())
        .spawn()
        .unwrap();
    let mut said = BufReader::new(first.stdout.take().unwrap()).lines().map_while(Result::ok);
    assert!(said.any(|line| line.starts_with("danger check m")), "the search begins");
    for (args, code) in [(&["check", "--model", "small"][..], 0), (&["check", "--variant", "two", "--model", "small"], 0), (&["check", "--max-states", "300000"], 2)] {
        let run = p.run(source, args);
        assert!(run.code == code && !run.text.contains("Waiting for"), "{args:?}: {}", run.text);
    }
    assert!(first.try_wait().unwrap().is_none(), "the first search is still on");
    first.kill().unwrap();
    first.wait().unwrap();
}

/// One round of the loop that AGENTS.md describes, on a model with a broken claim and on its repair.
#[test]
fn a_brief_round_is_a_few_lines_and_names_what_is_open() {
    let p = Project::new("brief");
    let source = |step: &str, more: &str| {
        format!(
            "shared n: u32 = 0;\nshared m: Mutex<u8> = 0;\nproc p[i in 0..2] {{ {step} lock g = m {{ *g += 1; }} }}\n\
             invariant few: *m <= 2;\ninvariant all: !(p[0].done() && p[1].done()) || n == 2 && *m == 2;\nexpect [] => pass;\n{more}"
        )
    };
    let lost = source("let t = load n; store n = t + 1;", "");
    let broken = p.run(&lost, &["check", "--brief"]);
    let report = broken.text.lines().next().unwrap();
    assert!(broken.code == 1 && report.contains(r#""open":[{"claim":"all","kind":"claim","line":5,"outcome":"broken""#) && report.contains(r#""full":"danger check m.dg --json""#), "{report}");
    assert!(!report.contains(r#""claim":"few""#) && report.len() < 900, "{report}");
    let test = p.run(&lost, &["test", "--brief"]);
    let report = test.text.lines().next().unwrap();
    assert!(test.code == 1 && report.contains(r#""open":[{"claim":"all","kind":"case""#) && report.contains(r#""mode":"coarse","expected":"pass""#), "{report}");
    let fixed = source("fetch n += 1;", "");
    let mut round = 0;
    for command in ["check", "test", "audit", "prove"] {
        let run = p.run(&fixed, &[command, "--brief"]);
        let report = run.text.lines().next().unwrap();
        assert!(report.starts_with(&format!(r#"{{"version":1,"command":"{command}""#)) && report.ends_with('}'), "{}", run.text);
        round += report.len();
    }
    assert!(round < 4000, "{round} bytes");
    let refused = p.run("proc {", &["prove", "--brief"]);
    assert!(refused.code == 4 && refused.text.starts_with('{'), "{}", refused.text);
}

/// `check`, `audit`, `prove`, `test`, `lint`, `coverage`, `digest` and `replay` answer `--brief` in one envelope, broken or not.
#[test]
fn every_brief_answer_has_the_same_envelope() {
    let p = Project::new("envelope");
    let check_envelope = |command: &str, run: &Run, expected_full: &str| {
        let report = run.text.lines().next().unwrap_or_default();
        assert!(report.starts_with(&format!(r#"{{"version":1,"command":"{command}""#)), "{command}: {}", run.text);
        assert!(report.ends_with(&format!(r#","full":"{expected_full}"}}"#)), "{command}: {report}");
        let at = |key: &str| report.find(key).unwrap_or_else(|| panic!("{command} has no `{key}`: {report}"));
        assert!(at(r#","outcome":"#) < at(r#","exit_code":"#) && at(r#","exit_code":"#) < at(r#","open":["#) && at(r#","open":["#) < report.rfind(r#","next":["#).unwrap_or(0), "{command}: {report}");
        assert!(report.contains(&format!(r#""exit_code":{}"#, run.code)), "{command}: {report}");
        assert!(report.contains(r#""open":["#) && report.contains(r#""next":["#), "{command}: {report}");
        report.to_owned()
    };
    let source = |step: &str| format!("shared n: u32 = 0;\nproc p[i in 0..2] {{ {step} }}\ninvariant all: !(p[0].done() && p[1].done()) || n == 2;\nexpect [] => pass;\n");
    for (step, broken) in [("let t = load n; store n = t + 1;", true), ("fetch n += 1;", false)] {
        for command in ["check", "audit", "prove", "test"] {
            let run = p.run(&source(step), &[command, "--brief"]);
            let report = check_envelope(command, &run, &format!("danger {command} m.dg --json"));
            if broken && command != "audit" {
                assert!(report.contains(r#""open":[{"claim":"all""#) && report.contains(r#""reason":"#), "{command}: {report}");
            }
            if !broken {
                assert!(run.code == 0 && report.contains(r#""open":[]"#), "{command}: {report}");
            }
        }
    }
    let lint_ok = p.run("shape N: u64 = 2 prod 8;\nfn f(x: u64) -> u64 { x + 1 }\n", &["lint", "--brief"]);
    let r = check_envelope("lint", &lint_ok, "danger lint m.dg --json");
    assert!(lint_ok.code == 0 && r.contains(r#""open":[]"#), "{r}");
    let lint_bad = p.run("shape N: u64 = 2 prod 8;\nfn f(x: u64) -> bool { x < 2 }\n", &["lint", "--brief"]);
    let r = check_envelope("lint", &lint_bad, "danger lint m.dg --json");
    assert!(lint_bad.code == 1 && r.contains(r#""kind":"lint""#), "{r}");

    let empty_dir = p.0.join("cov-empty");
    let full_dir = p.0.join("cov-full");
    fs::create_dir_all(&empty_dir).unwrap();
    fs::create_dir_all(&full_dir).unwrap();
    fs::write(full_dir.join("r.json"), r#"{"version":1,"command":"check","input":"m.dg","exit_code":0,"covered":["run[1]"]}"#).unwrap();
    let cov_src = "spec S {\n  var x: u64 = 0;\n  action go() { x = 1; }\n  cover run[p in 1..2]: x == 1;\n}\ncoverage c for p in 1..2 {\n  column \"0\": run[p];\n}\n";
    let cov_ok = p.run(cov_src, &["coverage", "--results", "cov-full", "--brief"]);
    let r = check_envelope("coverage", &cov_ok, "danger coverage m.dg --results cov-full --json");
    assert!(cov_ok.code == 0 && r.contains(r#""open":[]"#), "{r}");
    let cov_bad = p.run(cov_src, &["coverage", "--results", "cov-empty", "--brief"]);
    let r = check_envelope("coverage", &cov_bad, "danger coverage m.dg --results cov-empty --json");
    assert!(cov_bad.code == 1 && r.contains(r#""kind":"cell""#), "{r}");

    let dig = p.run("const A: u64 = 1;\nfn f() -> u64 { A }\n", &["digest", "--brief"]);
    let r = check_envelope("digest", &dig, "danger digest m.dg --json");
    assert!(dig.code == 0 && r.contains(r#""open":[]"#), "{r}");
    let dig_claims = p.run("spec S {\n  var x: u64 = 0;\n  action go() { x = 1; }\n  invariant ok: x <= 1;\n}\n", &["digest", "--spec", "S", "--claims", "--brief"]);
    let r = check_envelope("digest", &dig_claims, "danger digest m.dg --spec S --claims --json");
    assert!(dig_claims.code == 0 && r.contains(r#""open":[]"#), "{r}");

    let replay_src = "fn inc(x: u64) -> u64 { x + 1 }\n";
    let ok_trace = p.0.join("ok.jsonl");
    let bad_trace = p.0.join("bad.jsonl");
    fs::write(&ok_trace, "{\"call\": \"inc\", \"args\": [1], \"result\": 2}\n").unwrap();
    fs::write(&bad_trace, "{\"call\": \"inc\", \"args\": [1], \"result\": 9}\n").unwrap();
    let rep_ok = p.run(replay_src, &["replay", "--trace", "ok.jsonl", "--brief"]);
    let r = check_envelope("replay", &rep_ok, "danger replay m.dg --trace ok.jsonl --json");
    assert!(rep_ok.code == 0 && r.contains(r#""open":[]"#), "{r}");
    let rep_bad = p.run(replay_src, &["replay", "--trace", "bad.jsonl", "--brief"]);
    let r = check_envelope("replay", &rep_bad, "danger replay m.dg --trace bad.jsonl --json");
    assert!(rep_bad.code == 1 && r.contains(r#""kind":"replay""#), "{r}");
}

#[test]
fn test_gates_and_verdict_stamp_identical_semantic_digest_across_comments() {
    let p = Project::new("semantic-digest");
    let extract = |text: &str| -> String {
        let marker = r#""semantic_digest":""#;
        let start = text.find(marker).unwrap_or_else(|| panic!("missing semantic_digest in {text}")) + marker.len();
        let digest = &text[start..start + 64];
        assert!(digest.bytes().all(|b| b.is_ascii_hexdigit()), "bad digest {digest} in {text}");
        digest.to_owned()
    };
    let v1 = "shared x: u8 = 0;\nproc p { store x = 1; }\ninvariant ok: x <= 1;\nexpect [] => pass;\n";
    let v2 = format!("// comment only\n\n{v1}");
    let v3 = v1.replace("store x = 1;", "store x = 2;").replace("x <= 1", "x <= 2");

    let t1 = p.run(v1, &["test", "--json"]);
    let g1 = p.run(v1, &["check", "--gates", "--json"]);
    let d1 = p.run(v1, &["check", "--verdict"]);
    assert_eq!((t1.code, g1.code, d1.code), (0, 0, 0), "{}\n{}\n{}", t1.text, g1.text, d1.text);
    let (st1, sg1, sd1) = (extract(&t1.text), extract(&g1.text), extract(&d1.text));
    assert_eq!(st1, sg1);
    assert_eq!(st1, sd1);

    let t2 = p.run(&v2, &["test", "--brief"]);
    let g2 = p.run(&v2, &["check", "--gates", "--json"]);
    let d2 = p.run(&v2, &["check", "--verdict"]);
    assert_eq!((t2.code, g2.code, d2.code), (0, 0, 0), "{}\n{}\n{}", t2.text, g2.text, d2.text);
    assert_eq!(extract(&t2.text), st1);
    assert_eq!(extract(&g2.text), st1);
    assert_eq!(extract(&d2.text), st1);

    let d3 = p.run(&v3, &["check", "--verdict"]);
    assert_eq!(d3.code, 0, "{}", d3.text);
    assert_ne!(extract(&d3.text), st1);
}

#[test]
fn a_type_error_in_a_package_is_told_in_the_model_without_cargo() {
    let p = Project::new("mistyped");
    let good = "shared n: u32 = 0;\nproc p { store n = 1; }\ninvariant small: n <= 1;\nexpect [] => pass;\n";
    p.package(&[("good", good), ("bad", &good.replace("store n = 1;", "let was: u32 = \"x\"; store n = was;"))]);
    for args in [&["check"][..], &["test"]] {
        let run = p.execute(args, &[]);
        assert!(run.code != 0 && run.text.contains("src/bad.dg:2: mismatched types"), "{args:?}: {}", run.text);
        assert!(!run.text.contains("check.rs") && !p.0.join("cache/danger-build/release").exists(), "{args:?}: {}", run.text);
    }
}

/// The functions that ship stand in one file and the claims about them in another.
#[test]
fn claims_read_the_functions_of_another_file() {
    let p = Project::new("imports");
    let decisions = |more: &str| format!("const LIMIT: u32 = 4;\nenum Side {{ Left, Right }}\nimpl Side {{ fn step(&self) -> u32 {{ match self {{ Side::Left => 1, Side::Right => 2 }} }} }}\n\
        pub fn room(n: u32) -> bool {{ n < LIMIT{more} }}\npub fn next(n: u32) -> u32 {{ if room(n) {{ n + 1 }} else {{ n }} }}\npub fn side() -> u32 {{ Side::Right.step() }}\nfn hidden_helper() -> u32 {{ 1 }}\nfn unused() -> u32 {{ missing() }}\n");
    let claims = "use decisions::{next};\nshared x: u32 = 0;\nproc p { loop { let v = load x; store x = next(v); } }\ninvariant small: x <= 4;\nexpect [] => pass;\n";
    fs::write(p.0.join("decisions.dg"), decisions("")).unwrap();
    for command in ["check", "test", "prove"] {
        let run = p.run(claims, &[command]);
        assert_eq!(run.code, 0, "{command}: {}", run.text);
    }
    let kept = p.run(claims, &["prove", "--check"]);
    assert!(kept.code == 0, "{}", kept.text);
    let sided = p.run(&claims.replace("{next}", "{next, side}").replace("next(v)", "next(v) + side() - 2"), &["check"]);
    assert_eq!(sided.code, 0, "{}", sided.text);
    fs::write(p.0.join("decisions.dg"), decisions(" + 1")).unwrap();
    for args in [&["check"][..], &["prove", "--check"]] {
        assert_ne!(p.run(claims, args).code, 0, "{args:?} reads the functions as they are now");
    }
    fs::write(p.0.join("decisions.dg"), decisions("")).unwrap();
    let aliased = p.run(&claims.replace("{next}", "{next as f}").replace("next(v)", "f(v)"), &["check"]);
    assert_eq!(aliased.code, 0, "{}", aliased.text);
    for (source, why) in [
        (claims.replace("{next}", "{gone}"), "m.dg:1: ./decisions.dg declares no function, constant, type, param, variant, spec or record `gone`"),
        (claims.replace("{next}", "{hidden_helper}"), "is private"),
    ] {
        let run = p.run(&source, &["check"]);
        assert!(run.code == 4 && run.text.contains(why.trim_start_matches("m.dg:1: ./")), "{why}\n{}", run.text);
    }
    // A constant of this file with the name of one that the functions need: theirs is renamed, and
    // `decisions::LIMIT` names it here.
    let local = format!("{claims}const LIMIT: u32 = 9;\ninvariant ours: LIMIT == 9 && decisions::LIMIT == 4;\n");
    let run = p.run(&local, &["check"]);
    assert_eq!(run.code, 0, "{}", run.text);
    fs::write(p.0.join("other.dg"), "const LIMIT: u32 = 7;\nfn other(n: u32) -> bool { n < LIMIT }\n").unwrap();
    let both = p.run(&format!("use other::other;\n{claims}invariant sevens: other(6) && !other(7);\n"), &["check"]);
    assert_eq!(both.code, 0, "{}", both.text);
    fs::write(p.0.join("other.dg"), "use m::next;\nshared y: u8 = 0;\nfn other() -> u8 { load y }\n").unwrap();
    let around = p.run(&format!("use other::other;\n{claims}"), &["check"]);
    assert!(around.code == 4 && around.text.contains("uses this file in turn"), "{}", around.text);
}

#[test]
fn a_claim_that_a_panicking_process_cannot_change_is_settled() {
    let p = Project::new("apart-third");
    let source = "shared x: u8 = 0;\nshared y: u8 = 0;\nproc q { store x = 1; store x = 2; }\nproc p { let a = load x; store y = a; assert!(a > 5); store y = 9; }\ninvariant mine: x < 3;\ninvariant theirs: y < 9;\n";
    let run = p.run(source, &["check", "--json"]);
    assert_eq!(run.code, 1, "{}", run.text);
    assert_eq!([run.claim("mine"), run.claim("theirs"), run.claim("panic")], ["settled checked", "undecided unchecked", "broken broken"], "{}", run.text);
    assert!(run.text.contains("the processes that break `panic` cannot change what it reads"), "{}", run.text);
    // Here the process that panics would have let the other one go on.
    let waits = source.replace("store x = 2;", "load y until |v| v == 9; store x = 7;");
    let run = p.run(&waits, &["check", "--json"]);
    assert_eq!(run.claim("mine"), "undecided unchecked", "{}", run.text);
}

/// The oracle is the same program without the panic, in which the process goes on.
#[test]
fn what_is_settled_past_a_panic_holds_when_the_process_goes_on() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut below = |n: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 20) as usize % n
    };
    const WORDS: [&str; 5] = ["a", "b", "c", "d", "e"];
    let p = Project::new("goes-on");
    let (mut settled, mut open, mut would_break) = (0, 0, 0);
    for round in 0..40 {
        let mut source: String = WORDS.iter().map(|w| format!("shared {w}: u8 = 0;\n")).collect();
        source.push_str("shared m: Mutex<u8> = 0;\nvariant goes_on;\n");
        let crasher = below(3);
        for k in 0..3 {
            let mut names = 0;
            let mut some = |n: usize| -> String {
                (0..n)
                    .map(|_| {
                        let (to, from, v) = (WORDS[(below(3) + k) % 5], WORDS[below(5)], below(3) + 1);
                        names += 1;
                        match below(8) {
                            0 | 1 => format!("store {to} = {v}; "),
                            2 | 3 => format!("let t{names} = load {from}; store {to} = t{names}; "),
                            4 => format!("let t{names} = load {from}; if t{names} == {v} {{ store {to} = 4; }} "),
                            5 => format!("load {from} until |v| v >= {v}; "),
                            6 => format!("lock g{names} = m {{ *g{names} = {v}; let s{names}: u8 = *g{names}; store {to} = s{names}; }} "),
                            _ => format!("let t{names} = swap {to} = {v}; "),
                        }
                    })
                    .collect()
            };
            let first = some(2);
            let rest = some(2);
            let rest = if k == crasher { format!("if goes_on {{ {rest} }} else {{ assert!(false); }}") } else { rest };
            source.push_str(&format!("proc p{k} {{ {first}{rest} }}\n"));
        }
        for w in WORDS {
            source.push_str(&format!("invariant not_{w}: {w} != {};\n", below(4) + 1));
        }
        let stopped = p.run(&source, &["check", "--json"]);
        let whole = p.run(&source, &["check", "--json", "--variant", "goes_on"]);
        if stopped.claim("panic") != "broken broken" {
            continue;
        }
        for w in WORDS {
            let (claim, truth) = (stopped.claim(&format!("not_{w}")), whole.claim(&format!("not_{w}")));
            if claim == "settled checked" {
                assert_eq!(truth, "settled checked", "{round} {w}: {source}\n{}\n{}", stopped.text, whole.text);
                settled += 1;
            } else if claim == "undecided unchecked" {
                open += 1;
                would_break += usize::from(truth.starts_with("broken"));
            }
        }
    }
    assert!(settled >= 10 && open >= 10 && would_break >= 3, "{settled} {open} {would_break}");
}

#[test]
fn a_long_array_lives_across_steps() {
    let p = Project::new("long");
    let source = "const N: usize = 40;\nshared x: u8 = 0;\nproc p[i in 0..2] {\n    let mut s: [bool; 40] = [false; 40];\n    let mut t: [[u8; N]; 2] = [[0; N]; 2];\n    let mut u: ([u8; 33], u8) = ([0; 33], 0);\n    let v = fetch x += 1;\n    s[39] = true;\n    t[1][v as usize] = 7;\n    u.0[32] = v;\n    store x = 5;\n    assert!(s[39] && t[1][v as usize] == 7 && u.0[32] == v);\n}\ninvariant kept: forall k in 0..2 { !p[k].done() || p[k].s[39] };\ninvariant fresh: forall k in 0..2 { p[k].t[0][39] == 0 };\n";
    for args in [&["check"][..], &["check", "--fine"]] {
        let run = p.run(source, args);
        assert_eq!(run.code, 0, "{args:?}: {}", run.text);
    }
    let run = p.run(&source.replace("!p[k].done() || p[k].s[39]", "!p[k].s[39]"), &["check"]);
    assert_eq!(run.code, 1, "{}", run.text);
}

#[test]
fn a_claim_in_brackets_is_made_only_with_its_variants() {
    let p = Project::new("brackets");
    let source = "shared x: u8 = 0;\nvariant twice;\nproc p { store x = 1; if twice { store x = 2; } }\ninvariant [!twice] one: x < 2;\ninvariant [twice] two: x < 3;\ntransition [twice] up: old.x <= x;\ninvariant all: x < 9;\nexpect [] => pass;\nexpect [twice] => pass;\n";
    let has = |run: &Run, id: &str| run.text.contains(&format!(r#"{{"id":"{id}","#));
    let plain = p.run(source, &["check", "--json"]);
    assert_eq!((plain.code, has(&plain, "one"), has(&plain, "two"), has(&plain, "up"), has(&plain, "all")), (0, true, false, false, true), "{}", plain.text);
    let twice = p.run(source, &["check", "--json", "--variant", "twice"]);
    assert_eq!((twice.code, has(&twice, "one"), has(&twice, "two"), has(&twice, "up"), has(&twice, "all")), (0, false, true, true, true), "{}", twice.text);
    assert_eq!(p.run(source, &["test"]).code, 0);
    let broken = source.replace("two: x < 3", "two: x < 2");
    assert_eq!(p.run(&broken, &["check"]).code, 0);
    assert_eq!(p.run(&broken, &["check", "--variant", "twice"]).code, 1);
    let unknown = p.run(&source.replace("[twice] two", "[thrice] two"), &["check"]);
    assert!(unknown.code == 4 && unknown.text.contains("m.dg:5") && unknown.text.contains("`thrice`, which is no `variant`"), "{}", unknown.text);
    if start::live_z3() {
        let proved = p.run(source, &["check", "--json", "--prove", "--variant", "twice"]);
        assert_eq!((proved.code, proved.claim("two").as_str(), has(&proved, "one")), (0, "settled proved", false), "{}", proved.text);
        let refuted = p.run(&broken, &["check", "--json", "--prove", "--variant", "twice"]);
        assert_eq!((refuted.code, refuted.claim("two").as_str()), (1, "broken broken"), "{}", refuted.text);
    }
}

/// `--fine` makes a step of each operation, so it sees what a step taken too large would hide.
#[test]
fn a_send_before_a_loop_that_must_run_hides_nothing() {
    let p = Project::new("before-a-loop");
    let mut counts = [0, 0];
    for (first, bound, seen) in [("0", "most()", 1), ("0", "N", 1), ("1", "most()", 1), ("0", "most()", 2), ("0", "N", 2), ("1", "most()", 2)] {
        for claim in ["n.done() || !got[0].done() || flag", "!flag || got[0].done()", "!flag || got[0].n >= 1"] {
            let source = format!(
                "param N: usize = 1;\nshared flag: bool = false;\nfn most() -> usize {{ N / 2 + 1 }}\nenum Msg {{ Hi }}\nproc n {{\n    send to got[0]: Msg::Hi;\n    let mut k: usize = {first};\n    while k < {bound} {{ yield_now(); k += 1; }}\n    aux {{ told += 1; }}\n    store flag = true;\n}}\nproc got[i in 0..1] mailbox<Msg> {{ let mut n: u8 = 0; receive {{ Msg::Hi => {{ n = 1; }} }} store seen = {seen}; }}\nshared seen: u8 = 0;\naux told: u8 = 0;\ninvariant c: {claim};\ninvariant d: told == 0 || seen < {seen} || flag;\n"
            )
            .replace("n.done()", "n[0].done()")
            .replace("yield_now();", "let _x: u8 = load seen;");
            let (coarse, fine) = (p.run(&source, &["check", "--json"]), p.run(&source, &["check", "--json", "--fine"]));
            for id in ["c", "d", "panic", "deadlock"] {
                assert_eq!(coarse.claim(id), fine.claim(id), "{id}: {source}\n{}\n{}", coarse.text, fine.text);
                counts[usize::from(coarse.claim(id).starts_with("broken"))] += 1;
            }
        }
    }
    assert!(counts.iter().all(|n| *n > 5), "{counts:?}");
}

#[test]
fn a_lemma_makes_no_state_unless_a_claim_may_tell_one_step_from_two() {
    let p = Project::new("lemmas");
    let source = "enum Msg { Work, Stop }\nshared left: u8 = 3;\naux seen: u8 = 0;\nproc boss {\n    for k in 0usize..2 { send to hand[k]: Msg::Work; send to hand[k]: Msg::Stop; }\n    store left = 0;\n}\nproc hand[k in 0..2] mailbox<Msg> {\n    let mut end = false;\n    while !end { receive { Msg::Work => { aux { seen += 1; } } Msg::Stop => { end = true; } } }\n}\ninvariant few: seen <= 2;\nMORE\n";
    let states = |more: &str| {
        let run = p.run(&source.replace("MORE", more), &["check", "--json"]);
        assert_eq!(run.code, 0, "{}", run.text);
        run.text.split(r#""states":"#).nth(1).unwrap().split(',').next().unwrap().parse::<u64>().unwrap()
    };
    let lemma = "lemma waits: waiting(Msg::Work to hand) as u8 + seen <= 2;";
    let spec = "spec Count { var n: u8 = 0; var over: bool = false; action up() { n += 1; } action stop() when !over { over = true; } }";
    let refines = |over: &str| format!("{lemma}\n{spec}\nrefines Count {{ n: seen, over: {over} }}");
    let steps = format!("{lemma}\ntransition grows: old.seen <= seen;");
    let plain = states("");
    assert_eq!(states(lemma), plain);
    let audited = p.run(&source.replace("MORE", lemma), &["audit", "-v"]);
    assert!(audited.text.contains(&format!(" of {plain} states")), "an audit goes no further either: {}", audited.text);
    assert_eq!(states(&refines("false")), plain);
    // A local that only a lemma reads is forgotten with its block.
    assert_eq!(states("lemma few_sent: boss.k <= 2;"), plain);
    let every = states(&lemma.replace("lemma", "invariant"));
    assert!(every > plain);
    assert_eq!((states(&steps), states(&refines("hand[0].done()"))), (every, every));
    if start::live_z3() {
        // The proof covers more states than the search saw, and never fewer.
        let run = p.run(&source.replace("MORE", lemma), &["check", "--json", "--prove"]);
        assert_eq!((run.code, run.claim("few").starts_with("settled")), (0, true), "{}", run.text);
    }
}

#[test]
fn a_spec_that_never_ends_is_searched_up_to_what_the_program_reaches() {
    let project = Project::new("within");
    let source = "shared n: u64 = 0;
proc p { for i in 0u64..5 { fetch n += 1; } }
spec Count {
    var n: u64 = 0;
    fair action up() { n += 1; }
    invariant small: n < 2_000_000;
    property moves: n == 0 leads_to n == 1;
}
refines Count { n: n }
";
    let run = project.run(source, &["check", "--spec", "Count"]);
    assert!(run.code == 0 && run.text.contains("up to the 6 states that the program's states map to"), "{}", run.text);
    assert!(run.text.contains("constraint") && states(&run) == 7, "one state past them is checked: {}", run.text);
    let own = project.run(source, &["check", "--spec", "Count", "--", "--max-states", "90"]);
    assert!(own.code == 2 && !own.text.contains("the program's states map to"), "{}", own.text);
    // What the program does not reach is searched as well, as far as the search goes.
    assert_eq!(project.run(&source.replace("2_000_000", "50"), &["check", "--spec", "Count"]).code, 1);
}

#[test]
fn an_answer_that_comes_at_last_is_proved_and_shown() {
    if !start::live_z3() {
        return;
    }
    let project = Project::new("at-last");
    let source = "param N: u64 = 3;
shared turn: u64 = 0;
proc p { let mut i: u64 = 0; while i < N { store turn = 1; i += 1; } label out; store turn = 0; }
proc q { loop { if load turn == 1 { break; } } }
property ends: eventually p.at(out);
";
    let run = project.run(source, &["prove"]);
    assert!(run.code == 0 && run.text.contains("`ends`: proved for runs of every length") && run.text.contains("every claim is proved"), "{}", run.text);
    let run = project.run(source, &["check", "--json", "--prove"]);
    assert_eq!((run.code, run.claim("ends").as_str()), (0, "settled proved"), "{}", run.text);
    // `q` may look too late, and then waits for ever.
    let wrong = format!("{source}property seen: always eventually q.done();\n");
    let run = project.run(&wrong, &["prove"]);
    assert!(run.code == 2 && run.text.contains("`ends`: proved") && run.text.contains("`seen` is not proved: ") && run.text.contains("open: `seen`, "), "{}", run.text);
    let run = project.run(&format!("{wrong}invariant low: turn <= 1;\n"), &["prove"]);
    assert!(run.code == 0 && run.text.contains("not settled here: `seen`"), "{}", run.text);
}

#[test]
fn a_bound_on_steps_is_the_most_that_a_run_needs() {
    let project = Project::new("bound");
    let source = "shared flag: u32 = 0;
shared got: u32 = 0;
const LONG: u32 = 4;
proc a { store flag = 1; store got = 1; }
proc b { store got = 2; load flag until |v| v == 1; }
property quick: flag == 1 leads_to a.done() within LONG;
property ends: eventually (a.done() && b.done()) within 6;
";
    let run = project.run(source, &["check", "--json"]);
    assert_eq!((run.code, run.claim("quick").as_str(), run.claim("ends").as_str()), (0, "settled checked", "settled checked"), "{}", run.text);
    // One step less, and a run is late. Another claim does not change the count.
    for (short, broken) in [(source.replace("= 4", "= 3"), "quick"), (source.replace("within 6", "within 5"), "ends")] {
        for claim in ["", "invariant told: got <= 2;\ntransition stays: old.flag <= flag;\n"] {
            let run = project.run(&format!("{short}{claim}"), &["check", "--json"]);
            assert!(run.code == 1 && run.claim(broken) == "broken broken", "{broken}: {}", run.text);
        }
    }
    // Fairness ends the wait of a process, and counts nothing.
    let spins = source.replace("proc b {", "proc c daemon { loop { load got; } }\nproc b {");
    let run = project.run(&spins, &["check", "--json"]);
    assert_eq!((run.code, run.claim("quick").as_str()), (1, "broken broken"), "{}", run.text);
    assert_eq!(project.run(&spins.replace(" within LONG", "").replace(" within 6", ""), &["check"]).code, 0);
    let wrong = project.run(&source.replace("within LONG", "within flag"), &["check"]);
    assert!(wrong.code == 4 && wrong.text.contains("`flag` is none of these"), "{}", wrong.text);
    // A name of its own stays one.
    let named = source.replace("got", "within");
    assert_eq!(project.run(&named.replace("a.done() within LONG", "within >= 1"), &["check"]).code, 0);
    // The proof counts the same steps, also of a program that claims nothing else.
    for claim in ["", "invariant told: got <= 2;\n"] {
        let proved = project.run(&format!("{source}{claim}"), &["prove"]);
        assert!(proved.code == 0 && proved.text.contains("`quick`: proved") && proved.text.contains("`ends`: proved"), "{}", proved.text);
        assert!(proved.text.contains("every claim is proved"), "{}", proved.text);
        let short = project.run(&format!("{}{claim}", source.replace("= 4", "= 3").replace("within 6", "within 5")), &["prove"]);
        assert!(short.code == 2 && short.text.contains("open: `quick`, no invariant found shows that the count of steps") && short.text.contains("open: `ends`, no invariant found shows"), "{}", short.text);
    }
}

/// A process is done once its last step is over, and with small steps a release is one.
#[test]
fn a_release_is_the_last_step_of_a_process() {
    let project = Project::new("last-release");
    let source = "shared m: Mutex<u32> = 0;\nproc q { lock g = m { *g = 1; } }\nproperty ends: eventually q.done() within 3;\n";
    for command in ["check", "prove"] {
        assert_eq!(project.run(source, &[command]).code, 0, "{command}");
        assert_ne!(project.run(&source.replace("within 3", "within 2"), &[command]).code, 0, "{command}");
    }
}

#[test]
fn aux_code_that_moves_a_real_local_into_aux_state_compiles_and_leaves_the_local() {
    let p = Project::new("auxmove");
    let source = "aux names: Vec<u64> = Vec::new();
proc p {
    let mut ns: Vec<u64> = Vec::new();
    ns.push(1);
    aux { names = ns; }
    ns.push(2);
    aux { names = ns; }
}
invariant kept: names.len() <= 2;
invariant last: !p.done() || names.len() == 2;
";
    let run = p.run(source, &["check", "--json"]);
    assert_eq!((run.code, run.claim("kept").as_str(), run.claim("last").as_str()), (0, "settled checked", "settled checked"));
}

#[test]
fn a_spec_action_that_no_effect_is_bound_to_is_the_environments_step() {
    let p = Project::new("env-action");
    let source = "spec K {
    var live: u64 = 0;
    var n: u64 = 0;
    action expire(r: u64 in 0..2u64) when live == 0 { live = 1; }
    action ping(s: u64, z: u64 in 0..3u64) when z == n + 1 { n = z; }
    action spare(s: u64 in 0..1u64) when n > 5 { n = 0; }
}
effect k_ping(s: u64) -> u64 by K.ping;
proc cb { let x: u64 = k_ping(0); }
invariant never: K.live == 0;
invariant bound: K.n <= 1;
";
    // `expire` is free, so the environment takes it; `ping` is bound and only `cb` takes it.
    let run = p.run(source, &["check", "--json"]);
    assert_eq!((run.code, run.claim("never").as_str()), (1, "broken broken"), "{}", run.text);
    // With every action bound, nothing else moves the spec.
    let bound = source.replace("proc cb", "effect k_expire() -> u64 by K.expire;\neffect k_spare(s: u64) by K.spare;\nproc cb");
    let run = p.run(&bound, &["check", "--json"]);
    assert_eq!((run.code, run.claim("never").as_str(), run.claim("bound").as_str()), (0, "settled checked", "settled checked"), "{}", run.text);
    // The environment may stop, but never with the spec's lock held: a fair proc's liveness holds
    // beside enabled free actions, with every step whole or split.
    let live = "spec K {
    var n: u64 = 0;
    var noise: u64 = 0;
    action tick(x: u64 in 0..1u64) when noise < 3 { noise = noise + 1; }
    action ping(z: u64 in 0..3u64) when z == n + 1 { n = z; }
}
effect k_ping() -> u64 by K.ping;
proc cb { let a: u64 = k_ping(); let b: u64 = k_ping(); }
property pinged: eventually K.n == 2;
";
    for flags in [&["check", "--json"][..], &["check", "--json", "--fine"]] {
        let run = p.run(live, flags);
        assert_eq!((run.code, run.claim("pinged").as_str()), (0, "settled checked"), "{flags:?}: {}", run.text);
    }
}

#[test]
fn an_effect_that_waits_is_a_step_only_when_its_action_allows_an_answer() {
    let p = Project::new("waits");
    let source = include_str!("fixtures/hosted/waits.dg");
    // The sync waits for the pump to take the queued event, and is fair once it may answer.
    let run = p.run(source, &["check", "--json"]);
    assert_eq!((run.code, run.claim("panic").as_str(), run.claim("replied").as_str()), (0, "settled checked", "settled checked"), "{}", run.text);
    // Without `waits` a sync made while the event is queued has no answer, which is the bug it is.
    let run = p.run(&source.replace("by Watch.sync waits;", "by Watch.sync;"), &["check", "--json"]);
    assert_eq!((run.code, run.claim("panic").as_str()), (1, "broken broken"), "{}", run.text);
    assert!(run.text.contains("`Watch.sync` allows no answer here"), "{}", run.text);
    // With no pump the sync waits for ever: every proc is blocked, so it is a deadlock.
    let run = p.run(&source.replace("proc pump", "proc pump unfair dormant"), &["check", "--json"]);
    assert_eq!((run.code, run.claim("deadlock").as_str()), (1, "broken broken"), "{}", run.text);
    // A call that an answer enables again and again is taken: the waiting proc is strongly fair.
    let flip = "spec F {
    var q: u64 = 0;
    action up(x: u64 in 0..1u64) when q == 0 { q = 1; }
    action down(x: u64 in 0..1u64) when q == 1 { q = 0; }
    action sync(r: u64 in 0..1u64) when q == 0 { }
}
effect f_up() -> u64 by F.up waits;
effect f_down() -> u64 by F.down waits;
effect f_sync() -> u64 by F.sync waits;
proc flip daemon { loop { let a: u64 = f_up(); let b: u64 = f_down(); } }
proc client { let r: u64 = f_sync(); }
property replied: eventually client.done();
";
    let run = p.run(flip, &["check", "--json"]);
    assert_eq!((run.code, run.claim("replied").as_str()), (0, "settled checked"), "{}", run.text);
}

#[test]
fn a_restart_loses_what_the_replica_only_held_in_memory() {
    let p = Project::new("restarts");
    let source = include_str!("fixtures/hosted/restart_ack.dg");
    let claim = |text: &str| {
        let run = p.run(text, &["check", "--json"]);
        (run.code, run.claim("acked_is_kept"))
    };
    // Acked while only in memory: the restart resets the memory, and the spec and the ack outlive it.
    assert_eq!(claim(source), (1, "broken broken".to_string()));
    // Without restarts the ack is always kept, in memory or in the store.
    assert_eq!(claim(&source.replace("restarts 1;\n", "")), (0, "settled checked".to_string()));
    // Flushed before the ack, it survives every restart.
    let fixed = source.replace(
        "    aux { acked = true; }            // ack\n    let x: u64 = st_put();           // flush\n",
        "    let x: u64 = st_put();           // flush\n    aux { acked = true; }            // ack\n",
    );
    assert_ne!(fixed, source);
    assert_eq!(claim(&fixed), (0, "settled checked".to_string()));
    // Memory that a restart keeps (a disk) keeps the ack too.
    assert_eq!(claim(&source.replace("restarts 1;", "restarts 2 keeps mem;")), (0, "settled checked".to_string()));
    // A kept name is a shared item, and no proof answers for a restart yet.
    assert!(p.run(&source.replace("restarts 1;", "restarts 1 keeps nothing;"), &["check"]).text.contains("no `shared` item is named `nothing`"));
    let prove = p.run(source, &["prove"]);
    assert!(prove.code != 0 && prove.text.contains("no proof models a restart yet"), "{}", prove.text);
}

#[test]
fn a_spec_may_refine_another_spec() {
    let p = Project::new("spec-refines");
    let source = include_str!("fixtures/spec_refines.dg");
    let claim = |text: &str, args: &[&str]| {
        let run = p.run(text, &[&["check", "--spec", "Engine", "--json"], args].concat());
        (run.code, run.claim("Table"))
    };
    // Staging is a stutter of Table and a commit is one of its steps.
    assert_eq!(claim(source, &[]), (0, "settled checked".to_string()));
    // A commit that adds its part twice is no Table step.
    assert_eq!(claim(source, &["--variant", "commits_twice"]), (1, "broken broken".to_string()));
    // Nor is a step past Table's bound, and a start that Table never has is caught too.
    assert_eq!(claim(&source.replace("done.len() < 2", "done.len() < 3"), &[]), (1, "broken broken".to_string()));
    assert_eq!(claim(&source.replace("var done: Vec<u64> = vec![];", "var done: Vec<u64> = vec![1];"), &[]), (1, "broken broken".to_string()));
    let tested = p.run(source, &["test"]);
    assert_eq!(tested.code, 0, "{}", tested.text);
    // Every field of the target is mapped, from a spec that exists, and no proof answers yet.
    assert!(p.run(&source.replace("{ parts: done }", "{ }"), &["check", "--spec", "Engine"]).text.contains("must map `parts`"));
    assert!(p.run(&source.replace("from Engine", "from Nope").replace("violates Table", "pass"), &["check", "--spec", "Engine"]).text.contains("no spec `Nope`"));
    let prove = p.run(source, &["prove", "--spec", "Engine", "--json"]);
    assert!(prove.code == 3 && prove.text.contains("no proof covers a spec that refines another spec"), "{}", prove.text);
}

#[test]
fn a_spec_that_another_spec_refines_is_bounded_by_what_that_spec_maps_to() {
    let p = Project::new("spec-refined-bound");
    // Big has three million states; Small maps onto one of them. `danger test` checks Big's
    // invariant on its own, and past a million states searches it again within what Small maps to.
    let source = "spec Big {
    var x: u64 = 0;
    invariant small: x <= 3000000;
    action inc() when x < 3000000 { x += 1; }
}
spec Small {
    var y: u64 = 0;
    action flip() when y < 1 { y += 1; }
}
refines Big from Small { x: 0 }
expect [] spec Small => pass;
";
    let big = p.run(source, &["check", "--spec", "Big"]);
    assert!(big.code == 0 && big.text.contains("searched again up to the 1 states"), "{}", big.text);
    let tested = p.run(source, &["test"]);
    assert_eq!(tested.code, 0, "{}", tested.text);
}

#[test]
fn a_leads_to_gated_by_a_param_alone_is_off_where_the_param_turns_it_off() {
    let p = Project::new("gated-leads-to");
    let source = "param P: u64 = 0;
spec S {
    var x: u64 = 0;
    fair action step() when x < 2 { x += 1; }
    invariant gated_inv: P != 1 || x <= 2;
    property gated_live: (P == 1 && x == 0) leads_to x == 2;
}
expect [] spec S => pass;
";
    let claim = |text: &str, args: &[&str]| {
        let run = p.run(text, &[&["check", "--spec", "S", "--json"], args].concat());
        (run.code, run.claim("gated_live"))
    };
    // With P = 0 the property is off on purpose, as the invariant is: not vacuous.
    assert_eq!(claim(source, &[]), (0, "settled checked".to_string()));
    assert_eq!(claim(source, &["-D", "P=1"]), (0, "settled checked".to_string()));
    // Where the gate is on, the property is put to the test.
    assert_eq!(claim(&source.replace("leads_to x == 2", "leads_to x == 5"), &["-D", "P=1"]).0, 1);
    // A left side that reads the state and never holds is still never triggered.
    let never = source.replace("(P == 1 && x == 0)", "(P == 0 && x == 7)");
    assert_eq!(claim(&never, &[]), (2, "undecided unchecked".to_string()));
    let tested = p.run(source, &["test"]);
    assert_eq!(tested.code, 0, "{}", tested.text);
}

#[test]
fn a_for_loop_over_a_sequence_may_hold_a_lock() {
    let p = Project::new("for-iter");
    // Each form steps through the elements by index, which the model keeps between steps.
    let source = "shared m: Mutex<u64> = 0;
proc p {
    let v: Vec<u64> = vec![1, 2];
    for x in v.iter() { lock g = m { *g += *x; } }
    let a: [u64; 3] = [1, 2, 3];
    for x in &a { lock g = m { *g += *x; } }
    let w: Vec<u64> = vec![5];
    for y in w { lock g = m { *g += y; } }
}
invariant ok: *m <= 14;
property total: eventually *m == 14;
";
    let run = p.run(source, &["check", "--json"]);
    assert_eq!((run.code, run.claim("ok").as_str(), run.claim("total").as_str()), (0, "settled checked", "settled checked"), "{}", run.text);
    let run = p.run(&source.replace("*m <= 14", "*m <= 13"), &["check", "--json"]);
    assert_eq!((run.code, run.claim("ok").as_str()), (1, "broken broken"), "{}", run.text);
    // A body that binds the name again is refused, not misread.
    let run = p.run(&source.replace("lock g = m { *g += *x; } }\n    let a", "let x: u64 = 2; lock g = m { *g += x; } }\n    let a"), &["check"]);
    assert!(run.text.contains("its body binds `x` again"), "{}", run.text);
}

#[test]
fn a_spec_with_an_array_over_32_words_is_checked_through_its_effect() {
    let p = Project::new("wide-effect");
    let source = "spec Big {
    var a: [u64; 40] = [0; 40];
    var n: u64 = 0;
    action put(i: usize, r: u64 in 0..2u64) when i < 40 && n < 2 && r == a[i] { a[i] = a[i] + 1; n += 1; }
}
effect big_put(i: usize) -> u64 by Big.put;
struct Wide { w: [[u8; 3]; 33], k: u64 }
aux got: u64 = 9;
aux wide_k: u64 = 1;
proc p { let r: u64 = big_put(3); let s: u64 = big_put(3); let w: Wide = Wide::default(); aux { got = r + s; wide_k = w.k + w.w[32][2] as u64; } }
invariant ok: got == 9 || got == 1;
invariant blank: wide_k <= 1;
";
    let run = p.run(source, &["check", "--json"]);
    assert_eq!((run.code, run.claim("ok").as_str(), run.claim("blank").as_str()), (0, "settled checked", "settled checked"), "{}", run.text);
}

#[test]
fn hidden_file_channel_is_refused_in_both_orders_and_log_only_passes() {
    let p = Project::new("hidden-fs");
    let writer_first = r#"
fn set(v: u8) { let _ = std::fs::write("/tmp/dg-ch", [v]); }
fn count() -> u8 { std::fs::read("/tmp/dg-ch").map(|b| b.len() as u8).unwrap_or(0) }
shared x: u8 = 0;
proc p { set(3); store x = 1; }
proc q { let n: u8 = count(); store x = n; }
invariant ok: x <= 3;
"#;
    let run = p.run(writer_first, &["check"]);
    assert_eq!(run.code, 4, "{}", run.text);
    assert!(run.text.contains("hidden state"), "{}", run.text);

    let reader_first = r#"
fn set(v: u8) { let _ = std::fs::write("/tmp/dg-ch", [v]); }
fn count() -> u8 { std::fs::read("/tmp/dg-ch").map(|b| b.len() as u8).unwrap_or(0) }
shared x: u8 = 0;
proc q { let n: u8 = count(); store x = n; }
proc p { set(3); store x = 1; }
invariant ok: x <= 3;
"#;
    let run = p.run(reader_first, &["check"]);
    assert_eq!(run.code, 4, "{}", run.text);
    assert!(run.text.contains("hidden state"), "{}", run.text);

    let log_only = r#"
fn log_step(v: u8) { let _ = std::fs::write("/tmp/dg-log", [v]); }
shared x: u8 = 0;
proc p { log_step(1); store x = 1; }
invariant ok: x <= 1;
"#;
    let run = p.run(log_only, &["check"]);
    assert_eq!(run.code, 0, "{}", run.text);
}
