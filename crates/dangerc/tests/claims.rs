//! Every claim gets its own answer, and nothing undecided is shown as settled.
#![cfg(unix)]
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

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
        let out = Command::new(env!("CARGO_BIN_EXE_danger"))
            .current_dir(&self.0)
            .env("DANGER_HOME", Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."))
            .env("DANGER_TARGET_DIR", self.0.join("cache"))
            .env("CARGO_TARGET_DIR", self.0.join("target"))
            .env("CARGO_NET_OFFLINE", "true")
            .envs(env.iter().copied())
            .args([args[0], "m.dg"])
            .args(&args[1..])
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

/// CI installs Z3, so its absence there is a failure.
fn live_z3() -> bool {
    let live = Command::new("z3").arg("--version").output().is_ok_and(|out| out.status.success());
    assert!(live || std::env::var_os("CI").is_none(), "CI runs the solver cases: put z3 on PATH");
    live
}

const COUNTER: &str = "shared x: u8 = 0;
proc w[i in 0..2] { fetch x += 1; }
invariant small: x <= 2;
";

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
    if !live_z3() {
        return;
    }
    let p = Project::new("ticket");
    let args = ["check", "--json", "--prove", "--max-states", "2000"];
    let run = p.run(TICKET, &args);
    assert_eq!(run.code, 2, "{}", run.text);
    assert_eq!((run.claim("exclusion").as_str(), run.claim("overflow").as_str()), ("undecided proved", "undecided unchecked"), "{}", run.text);
    assert!(run.text.contains(r#""given":["overflow"]"#) && run.text.contains(r#""next":"settle `overflow`""#), "{}", run.text);

    let text = p.run(TICKET, &["check", "--prove", "--max-states", "2000"]);
    assert!(text.text.contains("0 of 5 claims settled; `exclusion` proved given `overflow`"), "{}", text.text);

    // An accepted overflow settles nothing that rests on it.
    let accepted = p.run(&format!("{TICKET}accept overflow: \"2^32 tickets\";"), &args);
    assert_eq!((accepted.code, accepted.claim("exclusion").as_str()), (2, "undecided proved"), "{}", accepted.text);

    let test = |line: &str| p.run(&format!("{TICKET}{line}"), &["test", "--max-states", "2000"]);
    let exact = test("expect [] => proved exclusion given overflow;");
    assert_eq!(exact.code, 0, "{}", exact.text);
    for wrong in ["proved exclusion", "proved exclusion given overflow, panic", "proved overflow"] {
        let run = test(&format!("expect [] => {wrong};"));
        assert_eq!(run.code, 2, "{wrong}: {}", run.text);
    }
}

#[test]
fn an_endless_search_names_the_word_that_grows_and_a_step_that_ends_it() {
    let p = Project::new("endless");
    let cut = p.run(TICKET, &["check", "--json", "--max-states", "2000"]);
    assert_eq!(cut.code, 2, "{}", cut.text);
    assert!(cut.text.contains("`next` kept growing, to ") && cut.text.contains(r#""next":"check again with --prove, "#), "{}", cut.text);
    assert!(!cut.text.contains(r#""next":"check again with --max-states"#), "{}", cut.text);
    if !live_z3() {
        return;
    }
    let proved = p.run(TICKET, &["check", "--json", "--prove", "--max-states", "2000"]);
    let constraint = proved.text.split(r#""next":"add `"#).nth(1).unwrap_or_else(|| panic!("{}", proved.text)).split('`').next().unwrap();
    let bounded = TICKET.replace("N = 2;", &format!("N = 2; {constraint}"));
    let ended = p.run(&bounded, &["check", "--json", "--prove"]);
    assert_eq!((ended.code, ended.claim("exclusion").as_str()), (0, "settled proved"), "{constraint}: {}", ended.text);
    assert!(ended.text.contains(r#""scope":"constrained""#) && !ended.text.contains(r#""scope":"every""#), "{}", ended.text);

    // The prover's stuck step says more than the search that was cut short.
    let false_claim = TICKET.replace("invariant exclusion", "invariant close: next <= serving + 1;\ninvariant exclusion").replace("N = 2;", "N = 1;");
    let stuck = p.run(&false_claim, &["check", "--json", "--prove", "--max-states", "2000"]);
    assert_eq!(stuck.claim("close"), "undecided unproved", "{}", stuck.text);
}

#[test]
fn a_run_at_other_params_keeps_a_searched_claim_open() {
    if !live_z3() {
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
fn a_proof_of_coarse_steps_does_not_count_for_fine_ones() {
    if !live_z3() {
        return;
    }
    let p = Project::new("fine");
    let source = "shared m: Mutex<u32> = 0;\nshared busy: u32 = 0;\nproc w[i in 0..2] { loop { lock g = m { store busy = 1; store busy = 0; } } }\ninvariant ok: busy <= 1;\n";
    assert_eq!(p.run(source, &["check", "--json", "--prove"]).claim("ok"), "settled proved");
    assert_eq!(p.run(source, &["check", "--json", "--prove", "--fine"]).claim("ok"), "settled checked");
    let cut = p.run(source, &["check", "--json", "--prove", "--fine", "--max-states", "2"]);
    assert_eq!(cut.claim("ok"), "undecided unchecked");
    assert!(cut.text.contains("--fine tests that joining") && cut.text.contains(r#""next":"check again with --prove but without --fine, "#), "{}", cut.text);
}

#[test]
fn the_other_explorers_prose_settles_no_more_than_it_says() {
    let p = Project::new("mir");
    let answer = |said: &str, code: i32, args: &[&str]| {
        let host = format!("cat > /dev/null; printf '{said}\\n'; exit {code}");
        let args: Vec<&str> = ["check", "--json", "--explorer", "mir"].iter().chain(args).copied().collect();
        p.with(COUNTER, &args, &[("DANGER_BUILD_HOST", &host)])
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
