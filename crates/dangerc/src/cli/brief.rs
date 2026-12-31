//! `--brief`: the JSON of `check`, `test`, `audit` and `prove` cut to what is left to do. It names
//! each claim, case or break that is open with its reason and its next step, counts the rest, and
//! says which command prints it all.

use super::quoted;
use crate::cargo::json::Json;

/// How many characters of a reason are kept.
const MOST: usize = 200;

/// Whether `arg` asks for JSON (or SARIF rendered from it).
pub(crate) fn asks_for_json(arg: &str) -> bool {
    matches!(arg, "--json" | "--brief" | "--sarif")
}

fn own_args() -> impl Iterator<Item = String> {
    std::env::args_os().map(|a| a.to_string_lossy().into_owned()).take_while(|a| a != "--")
}

/// Prints the report of a command, whole, in brief, or as SARIF 2.1.0.
pub(crate) fn emit(report: &str) {
    let report = crate::discipline::inject_json(&crate::deprecations::inject_json(report));
    if own_args().any(|a| a == "--sarif") {
        println!("{}", super::sarif::render(&report));
    } else if own_args().any(|a| a == "--brief") {
        let full: Vec<String> = own_args().skip(1).map(|a| if a == "--brief" { "--json".to_owned() } else { a }).collect();
        println!("{}", reduced(&report, &crate::cli::report::command_text(&[vec!["danger".to_owned()], full].concat())));
    } else {
        println!("{report}");
    }
}

/// `report` in the envelope every brief answer shares, without the parts that are settled. A
/// report that cannot be read stays whole.
fn reduced(report: &str, full: &str) -> String {
    let Ok(all) = Json::parse(report) else { return report.to_owned() };
    let mut left = Left::default();
    left.gather(&all, &Json::Null);
    let exit_code = if !all.get("exit_code").is_null() {
        whole(all.get("exit_code"))
    } else if all.get("command").str() == Some("digest") {
        if matches!(all.get("carry"), Json::Bool(false)) { "1".into() } else { "0".into() }
    } else {
        "null".into()
    };
    let mut out = Fields::default();
    out.put("version", if all.get("version").is_null() { "1".into() } else { whole(all.get("version")) });
    out.copy(&all, &["command", "input", "semantic_digest", "file", "variants", "spec"]);
    out.put("outcome", quoted(&outcome(&all, &exit_code)));
    out.copy(&all, &["verdict"]);
    out.put("exit_code", exit_code);
    out.copy(&all, &["passed", "failed"]);
    for name in ["skipped", "deferred"] {
        if !matches!(all.get(name), Json::Number(0.0)) {
            out.copy(&all, &[name]);
        }
    }
    if let Some(settled) = left.settled {
        out.put("settled", settled.to_string());
    }
    if let Some(closed) = left.closed {
        out.put("closed", closed.to_string());
    }
    out.copy(&all, &["error", "message", "wrote", "limits", "vacuous", "untriggered", "unreachable_covers", "suggested_by", "contradicted_lemmas", "covered", "uncovered", "compatible", "mismatches", "not_checked", "notes", "stale_acceptances", "protect_specs", "score", "totals", "suggested", "audit", "coverage", "checks", "suppressed", "warnings", "deprecations", "files", "carry", "sidecar", "moved", "mode", "binary", "trace", "detail", "core", "cause"]);
    out.some("models", all.get("models").array().iter().map(|m| pick(m, &["input", "file", "outcome", "exit_code"])).collect());
    out.some("tries", all.get("tries").array().iter().map(whole).collect());
    out.some("accepted", left.accepted);
    out.put("open", format!("[{}]", left.open.join(",")));
    let mut next = match all.get("next") {
        Json::Str(one) => vec![quoted(one)],
        Json::Array(all) => all.iter().map(whole).collect(),
        _ => Vec::new(),
    };
    if next.is_empty() && all.get("audit").get("outcome").str() == Some("weak") {
        if let Some(advice) = all.get("audit").get("next").str() {
            next.push(quoted(advice));
        }
    }
    out.put("next", format!("[{}]", next.join(",")));
    out.put("full", quoted(full));
    out.object()
}

/// The report's own outcome, else its status, else what its exit code means.
fn outcome(all: &Json, exit_code: &str) -> String {
    if let Some(said) = all.get("outcome").str().or_else(|| all.get("status").str()) {
        return said.to_owned();
    }
    match exit_code {
        "0" => "pass",
        "1" => "fail",
        "2" => "incomplete",
        "3" => "refused",
        _ => "error",
    }
    .into()
}

/// What is left to do, in one list, with how many claims and breaks need nothing more.
#[derive(Default)]
struct Left {
    open: Vec<String>,
    accepted: Vec<String>,
    settled: Option<usize>,
    closed: Option<usize>,
}

impl Left {
    fn note_accepted(&mut self, id: &Json, item: &Json) {
        let reason = item.get("accepted");
        if !reason.is_null() {
            let mut one = Fields::default();
            one.put("id", whole(id));
            one.put("reason", cut(reason));
            self.accepted.push(one.object());
        }
    }

    fn gather(&mut self, all: &Json, file: &Json) {
        match all.get("command").str() {
            Some("digest") => {
                let claims = all.get("claims").array();
                if matches!(all.get("carry"), Json::Bool(_)) {
                    let kept = claims.iter().filter(|c| matches!(c.get("carry"), Json::Bool(true))).count();
                    *self.settled.get_or_insert(0) += kept;
                    let reason = Json::Str("claim slice changed since the recorded check".into());
                    for c in claims.iter().filter(|c| matches!(c.get("carry"), Json::Bool(false))) {
                        self.open.push(entry("claim", c.get("claim"), c, "rerun", &reason, &Json::Null, file, &[]).object());
                    }
                } else if !claims.is_empty() {
                    *self.settled.get_or_insert(0) += claims.len();
                }
                return;
            }
            Some("lint") => {
                for f in all.get("findings").array() {
                    self.open.push(entry("lint", f.get("rule"), f, "finding", f.get("message"), &Json::Null, file, &["function"]).object());
                }
                return;
            }
            Some("coverage") => {
                let empty_reason = Json::Str("required cell has no evidence".into());
                for e in all.get("empty").array() {
                    self.open.push(entry("cell", e, &Json::Null, "empty", &empty_reason, &Json::Null, file, &[]).object());
                }
                for p in all.get("problems").array() {
                    self.open.push(entry("check", p, &Json::Null, "error", p, &Json::Null, file, &[]).object());
                }
                return;
            }
            Some("replay") => {
                if !matches!(all.get("exit_code"), Json::Number(0.0)) {
                    let code = whole(all.get("exit_code"));
                    self.open.push(entry("replay", all.get("trace"), all, &outcome(all, &code), all.get("detail"), &Json::Null, file, &[]).object());
                }
                return;
            }
            _ => {}
        }
        let claims = all.get("claims").array();
        if !claims.is_empty() {
            *self.settled.get_or_insert(0) += claims.iter().filter(|c| done(c)).count();
            for c in claims {
                self.note_accepted(c.get("id"), c);
            }
            for c in claims.iter().filter(|c| !done(c)) {
                self.open.push(entry("claim", c.get("id"), c, &said(c, "weak"), c.get("reason"), c.get("next"), file, &[]).object());
            }
        }
        let original = all.get("original");
        if !original.is_null() {
            self.open.push(entry("claim", original.get("claim"), original, original.get("status").text(), original.get("reason"), original.get("next"), file, &[]).object());
        }
        let unproved = all.get("unproved").array();
        let proofs = if unproved.is_empty() { all.get("open").array() } else { unproved };
        for u in proofs {
            let claim = if u.get("claim").is_null() { u.get("id") } else { u.get("claim") };
            let finding = all.get("findings").array().iter().find(|f| f.get("claim") == claim && !f.get("next").is_null());
            let broken = all.get("findings").array().iter().any(|f| f.get("claim") == claim && !f.get("counterexample").is_null());
            let next = [u.get("next"), finding.map_or(&Json::Null, |f| f.get("next")), all.get("next")].into_iter().find(|n| n.str().is_some()).unwrap_or(&Json::Null);
            self.open.push(entry("claim", claim, u, &said(u, if broken { "broken" } else { "undecided" }), u.get("reason"), next, file, &[]).object());
        }
        for case in all.get("results").array().iter().filter(|c| matches!(c.get("matched"), Json::Bool(false)) || unmatched(c)) {
            self.case(case, file);
        }
        let breaks = all.get("breaks").array();
        if !breaks.is_empty() {
            *self.closed.get_or_insert(0) += breaks.iter().filter(|b| !todo(b)).count();
            for b in breaks {
                self.note_accepted(b.get("id"), b);
            }
        }
        for b in breaks.iter().filter(|b| todo(b)) {
            self.open.push(entry("break", b.get("id"), b, b.get("status").text(), b.get("break"), b.get("next"), file, &[]).object());
        }
        for l in all.get("lemmas").array() {
            self.note_accepted(l.get("name"), l);
        }
        for l in all.get("lemmas").array().iter().filter(|l| todo(l)) {
            self.open.push(entry("lemma", l.get("name"), l, l.get("status").text(), l.get("reason"), l.get("next"), file, &[]).object());
        }
        for c in all.get("contracts").array().iter().filter(|c| todo(c)) {
            self.open.push(entry("contract", c.get("function"), c, c.get("status").text(), c.get("reason"), c.get("next"), file, &["clause", "expr"]).object());
        }
        for c in all.get("cheats").array() {
            self.note_accepted(c.get("function"), c);
        }
        for c in all.get("cheats").array().iter().filter(|c| todo(c)) {
            self.open.push(entry("cheat", c.get("function"), c, c.get("status").text(), c.get("reason"), c.get("next"), file, &["cheats", "suggestions", "refused_regressed"]).object());
        }
        for m in all.get("mutants").array().iter().filter(|m| !matches!(m.get("outcome").text(), "killed" | "equivalent" | "invalid")) {
            self.open.push(entry("mutant", m.get("site"), m, m.get("outcome").text(), m.get("reason"), m.get("next"), file, &["claims"]).object());
        }
        for v in all.get("protect_specs").get("violations").array() {
            self.open.push(entry("spec", v.get("id"), v, v.get("kind").text(), v.get("reason"), v.get("next"), file, &[]).object());
        }
        for model in all.get("models").array() {
            let file = if model.get("input").is_null() { model.get("file") } else { model.get("input") };
            self.gather(model, file);
        }
    }

    /// A case whose verdict is not the one expected: each claim it leaves open, or the case.
    fn case(&mut self, case: &Json, file: &Json) {
        const CASE: &[&str] = &["module", "mode", "variants", "model", "spec", "expected", "replay"];
        let replay = Json::Str(super::report::command_text(&case.get("replay").strings()));
        let next = if case.get("replay").array().is_empty() { &Json::Null } else { &replay };
        let open: Vec<&Json> = case.get("claims").array().iter().filter(|c| !done(c)).collect();
        for c in &open {
            let then = if c.get("next").is_null() { next } else { c.get("next") };
            let mut one = entry("case", c.get("id"), c, &said(c, "broken"), c.get("reason"), then, file, &[]);
            one.copy(case, CASE);
            self.open.push(one.object());
        }
        if open.is_empty() {
            let got = [case.get("verdict"), case.get("outcome")].into_iter().find_map(Json::str).unwrap_or("nothing");
            let expected = case.get("expected").text();
            let claim = expected.strip_prefix("violates ").map_or(Json::Null, |c| Json::Str(c.to_owned()));
            let reason = Json::Str(if expected.is_empty() { format!("got {got}") } else { format!("expected {expected}, got {got}") });
            let mut from = case.clone();
            if let Json::Object(fields) = &mut from {
                fields.retain(|(name, _)| name != "line");
            }
            let outcome = if matches!(case.get("matched"), Json::Bool(false)) { "mismatch".to_owned() } else { said(case, "fail") };
            self.open.push(entry("case", &claim, &from, &outcome, &reason, next, file, &[CASE, &["error"]].concat()).object());
        }
    }
}

fn done(claim: &Json) -> bool {
    matches!(claim.get("outcome").text(), "settled" | "accepted") || !claim.get("accepted").is_null()
}

fn said(from: &Json, otherwise: &str) -> String {
    from.get("outcome").str().or_else(|| from.get("status").str()).unwrap_or(otherwise).to_owned()
}

/// One open item: the claim it is about, its outcome, why, and what to do next.
#[allow(clippy::too_many_arguments)]
fn entry(kind: &str, claim: &Json, from: &Json, outcome: &str, reason: &Json, next: &Json, file: &Json, more: &[&str]) -> Fields {
    let mut out = Fields::default();
    out.put("claim", whole(claim));
    out.put("kind", quoted(kind));
    out.copy(from, &["line"]);
    if !file.is_null() {
        out.put("file", whole(file));
    }
    out.put("outcome", quoted(outcome));
    out.put("reason", if reason.is_null() { "null".into() } else { cut(reason) });
    out.copy(from, &["cause"]);
    out.put("next", whole(next));
    out.copy(from, more);
    out
}

/// A case without an `expect` line counts by its exit code.
fn unmatched(case: &Json) -> bool {
    case.get("matched").is_null() && !matches!(case.get("exit_code"), Json::Number(0.0))
}

fn todo(entry: &Json) -> bool {
    !entry.get("next").is_null() && entry.get("accepted").is_null()
}

fn pick(from: &Json, names: &[&str]) -> String {
    let mut out = Fields::default();
    out.copy(from, names);
    out.object()
}

#[derive(Default)]
struct Fields(Vec<String>);

impl Fields {
    fn put(&mut self, name: &str, value: String) {
        self.0.push(format!("{}:{value}", quoted(name)));
    }

    fn some(&mut self, name: &str, all: Vec<String>) {
        if !all.is_empty() {
            self.put(name, format!("[{}]", all.join(",")));
        }
    }

    /// The fields of `from` that say something.
    fn copy(&mut self, from: &Json, names: &[&str]) {
        for name in names {
            let value = from.get(name);
            let empty = value.is_null() || value.str() == Some("") || matches!(value, Json::Array(all) if all.is_empty());
            if !empty {
                let short = matches!(*name, "reason" | "message" | "detail");
                self.put(name, if short { cut(value) } else { whole(value) });
            }
        }
    }

    fn object(self) -> String {
        format!("{{{}}}", self.0.join(","))
    }
}

/// The first line of a text, and no more than `MOST` characters of it.
fn cut(value: &Json) -> String {
    let text = value.text();
    let short: String = text.lines().next().unwrap_or_default().chars().take(MOST).collect();
    quoted(&if short.len() < text.len() { format!("{short}…") } else { short })
}

fn whole(value: &Json) -> String {
    match value {
        Json::Null => "null".into(),
        Json::Bool(yes) => yes.to_string(),
        Json::Number(n) => n.to_string(),
        Json::Str(text) => quoted(text),
        Json::Array(all) => format!("[{}]", all.iter().map(whole).collect::<Vec<_>>().join(",")),
        Json::Object(fields) => format!("{{{}}}", fields.iter().map(|(name, v)| format!("{}:{}", quoted(name), whole(v))).collect::<Vec<_>>().join(",")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn envelope(brief: &Json) {
        for name in ["version", "command", "outcome", "exit_code", "full"] {
            assert!(!brief.get(name).is_null(), "{name}: {brief:?}");
        }
        assert!(matches!(brief.get("open"), Json::Array(_)) && matches!(brief.get("next"), Json::Array(_)), "{brief:?}");
        for open in brief.get("open").array() {
            for name in ["claim", "outcome", "reason", "next"] {
                assert!(matches!(open, Json::Object(fields) if fields.iter().any(|(n, _)| n == name)), "{name}: {open:?}");
            }
        }
    }

    #[test]
    fn a_brief_report_keeps_what_is_open_and_counts_the_rest() {
        let claim = |id: &str, outcome: &str, more: &str| format!(r#"{{"id":"{id}","line":3,"outcome":"{outcome}","status":"s","reason":"{}\nmore","next":{more},"accepted":null,"trace":"long"}}"#, "r".repeat(300));
        let report = format!(r#"{{"version":1,"command":"check","outcome":"fail","exit_code":1,"claims":[{},{}],"stdout":"long","next":[]}}"#, claim("a", "settled", "null"), claim("b", "broken", "\"fix it\""));
        let brief = Json::parse(&reduced(&report, "danger check m.dg --json")).unwrap();
        envelope(&brief);
        assert_eq!((brief.get("settled"), brief.get("exit_code")), (&Json::Number(1.0), &Json::Number(1.0)));
        let [open] = brief.get("open").array() else { panic!("{brief:?}") };
        assert_eq!((open.get("claim").text(), open.get("outcome").text(), open.get("next").text()), ("b", "broken", "fix it"));
        assert!(open.get("reason").text().chars().count() == MOST + 1 && open.get("trace").is_null());
        assert!(brief.get("stdout").is_null() && brief.get("next").array().is_empty());
        assert_eq!(brief.get("full").text(), "danger check m.dg --json");
        assert_eq!(reduced("not JSON", ""), "not JSON");
    }

    #[test]
    fn a_brief_test_run_names_only_the_cases_that_do_not_match() {
        let case = |mode: &str, matched: bool| format!(r#"{{"module":null,"mode":"{mode}","expected":"violates c","verdict":"pass","replay":["danger","check","m.dg"],"matched":{matched},"claims":[]}}"#);
        let report = format!(r#"{{"command":"test","outcome":"fail","exit_code":1,"passed":1,"failed":1,"skipped":0,"results":[{},{}]}}"#, case("coarse", true), case("fine", false));
        let brief = Json::parse(&reduced(&report, "")).unwrap();
        envelope(&brief);
        let [open] = brief.get("open").array() else { panic!("{brief:?}") };
        assert_eq!((open.get("claim").text(), open.get("mode").text(), open.get("outcome").text(), open.get("reason").text()), ("c", "fine", "mismatch", "expected violates c, got pass"));
        assert_eq!(open.get("next").text(), "danger check m.dg");
        assert!(brief.get("skipped").is_null() && !open.get("replay").array().is_empty());
    }

    #[test]
    fn brief_surfaces_weak_audit_next_and_accepted_items() {
        let test_report = r#"{"version":1,"command":"test","input":"m.dg","outcome":"pass","exit_code":0,"passed":2,"failed":0,"audit":{"outcome":"weak","breaks":4,"unnoticed":["b1"],"undecided":[],"claims":[],"next":"danger audit m.dg"},"results":[]}"#;
        let brief = Json::parse(&reduced(test_report, "")).unwrap();
        envelope(&brief);
        assert_eq!(brief.get("next").strings(), ["danger audit m.dg"]);

        let audit_report = r#"{"version":1,"command":"audit","file":"m.dg","outcome":"strong","exit_code":0,"breaks":[{"id":"break_nowait","status":"unnoticed","break":"dropped","accepted":"cas handles it","next":null}],"lemmas":[],"cheats":[]}"#;
        let brief2 = Json::parse(&reduced(audit_report, "")).unwrap();
        envelope(&brief2);
        let [acc] = brief2.get("accepted").array() else { panic!("{brief2:?}") };
        assert_eq!((acc.get("id").text(), acc.get("reason").text()), ("break_nowait", "cas handles it"));
    }

    #[test]
    fn a_proof_says_its_status_as_an_outcome_and_its_next_step_as_a_list() {
        let report = r#"{"version":1,"command":"prove","status":"undecided","exit_code":2,"open":[],"findings":[{"claim":"overflow","counterexample":null,"next":"bound line 15"}],"next":"danger check m.dg --prove","unproved":[{"claim":"overflow","reason":"may overflow"}]}"#;
        let brief = Json::parse(&reduced(report, "")).unwrap();
        envelope(&brief);
        assert_eq!(brief.get("outcome").text(), "undecided");
        assert_eq!(brief.get("next").strings(), ["danger check m.dg --prove"]);
        let [open] = brief.get("open").array() else { panic!("{brief:?}") };
        assert_eq!((open.get("claim").text(), open.get("outcome").text(), open.get("next").text()), ("overflow", "undecided", "bound line 15"));
    }

    #[test]
    fn brief_keeps_redundant_lemmas_and_protect_specs() {
        let report = r#"{"version":1,"command":"audit","file":"m.dg","outcome":"weak","exit_code":2,"lemmas":[{"name":"ok","line":3,"status":"load_bearing","reason":"needed","accepted":null,"next":null},{"name":"extra","line":4,"status":"redundant","reason":"unused","accepted":null,"next":"remove"}]}"#;
        let brief = Json::parse(&reduced(report, "")).unwrap();
        envelope(&brief);
        let [open] = brief.get("open").array() else { panic!("{brief:?}") };
        assert_eq!((open.get("claim").text(), open.get("kind").text(), open.get("outcome").text()), ("extra", "lemma", "redundant"));

        let drift = r#"{"version":1,"command":"check","file":"m.dg","outcome":"spec_drift","exit_code":1,"protect_specs":{"ref":"HEAD","ok":false,"violations":[{"kind":"removed_invariant","id":"safe","file":"m.dg","line":null,"reason":"removed","next":"restore"}]}}"#;
        let brief2 = Json::parse(&reduced(drift, "")).unwrap();
        assert_eq!(brief2.get("protect_specs").get("ref").text(), "HEAD");
        assert_eq!(brief2.get("protect_specs").get("violations").array().len(), 1);
    }

    #[test]
    fn lint_coverage_digest_and_replay_share_the_brief_envelope() {
        let lint_ok = Json::parse(&reduced(r#"{"version":1,"command":"lint","input":"m.dg","exit_code":0,"shapes":[],"findings":[],"suppressed":0,"warnings":[]}"#, "danger lint m.dg --json")).unwrap();
        envelope(&lint_ok);
        assert_eq!((lint_ok.get("outcome").text(), lint_ok.get("exit_code"), lint_ok.get("open").array().len()), ("pass", &Json::Number(0.0), 0));

        let lint_bad = Json::parse(&reduced(r#"{"version":1,"command":"lint","input":"m.dg","exit_code":1,"shapes":[],"findings":[{"line":4,"function":"f","rule":"bound","message":"bound equals shape"}],"suppressed":0,"warnings":[]}"#, "danger lint m.dg --json")).unwrap();
        envelope(&lint_bad);
        assert_eq!((lint_bad.get("outcome").text(), lint_bad.get("exit_code")), ("fail", &Json::Number(1.0)));
        assert_eq!(lint_bad.get("open").array()[0].get("claim").text(), "bound");
        assert_eq!(lint_bad.get("open").array()[0].get("function").text(), "f");

        let cov_ok = Json::parse(&reduced(r#"{"version":1,"command":"coverage","input":"m.dg","coverage":"c","exit_code":0,"checks":2,"empty":[],"problems":[],"rows":[]}"#, "danger coverage m.dg --json")).unwrap();
        envelope(&cov_ok);
        assert_eq!((cov_ok.get("outcome").text(), cov_ok.get("open").array().len()), ("pass", 0));

        let cov_bad = Json::parse(&reduced(r#"{"version":1,"command":"coverage","input":"m.dg","coverage":"c","exit_code":1,"checks":1,"empty":["1 (0)"],"problems":["m: boom"],"rows":[]}"#, "danger coverage m.dg --json")).unwrap();
        envelope(&cov_bad);
        assert_eq!((cov_bad.get("outcome").text(), cov_bad.get("open").array().len()), ("fail", 2));

        let dig_files = Json::parse(&reduced(r#"{"version":1,"command":"digest","files":[{"file":"m.dg","semantic":"abc","bytes":"def"}]}"#, "danger digest m.dg --json")).unwrap();
        envelope(&dig_files);
        assert_eq!((dig_files.get("outcome").text(), dig_files.get("exit_code"), dig_files.get("open").array().len()), ("pass", &Json::Number(0.0), 0));
        assert_eq!(dig_files.get("files").array().len(), 1);

        let dig_claims = Json::parse(&reduced(r#"{"version":1,"command":"digest","file":"m.dg","spec":null,"model":null,"variants":[],"mode":"check","binary":"b","claims":[{"claim":"safe","kind":"invariant","digest":"aaa","units":1}]}"#, "danger digest m.dg --claims --json")).unwrap();
        envelope(&dig_claims);
        assert_eq!((dig_claims.get("outcome").text(), dig_claims.get("settled"), dig_claims.get("open").array().len()), ("pass", &Json::Number(1.0), 0));

        let dig_carry_fail = Json::parse(&reduced(r#"{"version":1,"command":"digest","carry":false,"file":"m.dg","sidecar":"s","called":1,"moved":["f"],"claims":[{"claim":"a","carry":true},{"claim":"b","carry":false}]}"#, "danger digest --carry s --json")).unwrap();
        envelope(&dig_carry_fail);
        assert_eq!((dig_carry_fail.get("outcome").text(), dig_carry_fail.get("exit_code"), dig_carry_fail.get("settled")), ("fail", &Json::Number(1.0), &Json::Number(1.0)));
        assert_eq!(dig_carry_fail.get("open").array()[0].get("claim").text(), "b");

        let replay_ok = Json::parse(&reduced(r#"{"version":1,"command":"replay","input":"m.dg","trace":"t.jsonl","traces":["t.jsonl"],"outcome":"replayed","exit_code":0,"line":null,"detail":"1 steps","verdict":"VERDICT PASS","core":null}"#, "danger replay m.dg --trace t.jsonl --json")).unwrap();
        envelope(&replay_ok);
        assert_eq!((replay_ok.get("outcome").text(), replay_ok.get("open").array().len()), ("replayed", 0));

        let replay_bad = Json::parse(&reduced(r#"{"version":1,"command":"replay","input":"m.dg","trace":"t.jsonl","traces":["t.jsonl"],"outcome":"diverged","exit_code":1,"line":2,"detail":"mismatch","verdict":"VERDICT FAIL","core":null}"#, "danger replay m.dg --trace t.jsonl --json")).unwrap();
        envelope(&replay_bad);
        assert_eq!((replay_bad.get("outcome").text(), replay_bad.get("open").array()[0].get("outcome").text()), ("diverged", "diverged"));
    }
}
