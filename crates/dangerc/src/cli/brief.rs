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
    if own_args().any(|a| a == "--sarif") {
        println!("{}", super::sarif::render(report));
    } else if own_args().any(|a| a == "--brief") {
        let full: Vec<String> = own_args().skip(1).map(|a| if a == "--brief" { "--json".to_owned() } else { a }).collect();
        println!("{}", reduced(report, &crate::cli::report::command_text(&[vec!["danger".to_owned()], full].concat())));
    } else {
        println!("{report}");
    }
}

/// `report` without the parts that are settled. A report that cannot be read stays whole.
fn reduced(report: &str, full: &str) -> String {
    let Ok(all) = Json::parse(report) else { return report.to_owned() };
    let mut out = open(&all);
    out.put("full", quoted(full));
    out.object()
}

fn open(all: &Json) -> Fields {
    let mut out = Fields::default();
    out.copy(all, &["version", "command", "input", "file", "variants", "spec", "status", "outcome", "verdict", "exit_code", "passed", "failed"]);
    for name in ["skipped", "deferred"] {
        if !matches!(all.get(name), Json::Number(0.0)) {
            out.copy(all, &[name]);
        }
    }
    out.copy(all, &["error", "message", "wrote", "limits", "vacuous", "untriggered", "not_checked", "notes", "stale_acceptances", "original", "protect_specs"]);
    out.some("models", all.get("models").array().iter().map(|model| open(model).object()).collect());
    out.claims(all);
    let cases = all.get("results").array();
    out.some("cases", cases.iter().filter(|c| matches!(c.get("matched"), Json::Bool(false)) || unmatched(c)).map(case).collect());
    let breaks = all.get("breaks").array();
    if !breaks.is_empty() {
        out.put("closed", (breaks.len() - breaks.iter().filter(|b| todo(b)).count()).to_string());
        out.some("breaks", breaks.iter().filter(|b| todo(b)).map(|b| pick(b, &["id", "line", "break", "status", "next"])).collect());
    }
    let lemmas = all.get("lemmas").array();
    if !lemmas.is_empty() {
        out.some("lemmas", lemmas.iter().filter(|l| todo(l)).map(|l| pick(l, &["name", "line", "status", "reason", "next"])).collect());
    }
    let contracts = all.get("contracts").array();
    if !contracts.is_empty() {
        out.some("contracts", contracts.iter().filter(|c| todo(c)).map(|c| pick(c, &["function", "clause", "expr", "line", "status", "reason", "next"])).collect());
    }
    let cheats = all.get("cheats").array();
    if !cheats.is_empty() {
        out.some("cheats", cheats.iter().filter(|c| todo(c)).map(|c| pick(c, &["function", "line", "status", "cheats", "suggestions", "refused_regressed", "reason", "next"])).collect());
    }
    let left = |m: &&Json| !matches!(m.get("outcome").text(), "killed" | "equivalent" | "invalid");
    out.copy(all, &["score", "totals"]);
    out.some("mutants", all.get("mutants").array().iter().filter(left).map(|m| pick(m, &["site", "line", "outcome", "claims", "reason"])).collect());
    out.some("tries", all.get("tries").array().iter().map(whole).collect());
    let unproved = all.get("unproved").array();
    out.some("unproved", unproved.iter().map(|u| pick(u, &["claim", "reason"])).collect());
    out.copy(all, &["suggested", "audit", "next"]);
    out
}

/// A case without an `expect` line counts by its exit code.
fn unmatched(case: &Json) -> bool {
    case.get("matched").is_null() && !matches!(case.get("exit_code"), Json::Number(0.0))
}

fn todo(entry: &Json) -> bool {
    !entry.get("next").is_null() && entry.get("accepted").is_null()
}

fn case(case: &Json) -> String {
    let mut out = Fields::default();
    out.copy(case, &["module", "mode", "variants", "model", "spec", "expected", "outcome", "verdict", "error"]);
    out.claims(case);
    out.copy(case, &["replay"]);
    out.object()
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

    /// How many claims need nothing more, and what each other one needs.
    fn claims(&mut self, from: &Json) {
        let claims = from.get("claims").array();
        let done = |c: &&Json| matches!(c.get("outcome").text(), "settled" | "accepted") || !c.get("accepted").is_null();
        if claims.is_empty() {
            return;
        }
        self.put("settled", claims.iter().filter(done).count().to_string());
        self.some("open", claims.iter().filter(|c| !done(c)).map(|c| pick(c, &["id", "line", "outcome", "status", "reason", "next"])).collect());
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

    #[test]
    fn a_brief_report_keeps_what_is_open_and_counts_the_rest() {
        let claim = |id: &str, outcome: &str, more: &str| format!(r#"{{"id":"{id}","line":3,"outcome":"{outcome}","status":"s","reason":"{}\nmore","next":{more},"accepted":null,"trace":"long"}}"#, "r".repeat(300));
        let report = format!(r#"{{"version":1,"command":"check","outcome":"fail","exit_code":1,"claims":[{},{}],"stdout":"long","next":[]}}"#, claim("a", "settled", "null"), claim("b", "broken", "\"fix it\""));
        let brief = Json::parse(&reduced(&report, "danger check m.dg --json")).unwrap();
        assert_eq!((brief.get("settled"), brief.get("exit_code")), (&Json::Number(1.0), &Json::Number(1.0)));
        let [open] = brief.get("open").array() else { panic!("{brief:?}") };
        assert_eq!((open.get("id").text(), open.get("next").text()), ("b", "fix it"));
        assert!(open.get("reason").text().chars().count() == MOST + 1 && open.get("trace").is_null());
        assert!(brief.get("stdout").is_null() && brief.get("next").is_null());
        assert_eq!(brief.get("full").text(), "danger check m.dg --json");
        assert_eq!(reduced("not JSON", ""), "not JSON");
    }

    #[test]
    fn a_brief_test_run_names_only_the_cases_that_do_not_match() {
        let case = |mode: &str, matched: bool| format!(r#"{{"module":null,"mode":"{mode}","expected":"pass","replay":["danger","check"],"matched":{matched},"claims":[]}}"#);
        let report = format!(r#"{{"command":"test","passed":1,"failed":1,"skipped":0,"results":[{},{}]}}"#, case("coarse", true), case("fine", false));
        let brief = Json::parse(&reduced(&report, "")).unwrap();
        let [open] = brief.get("cases").array() else { panic!("{brief:?}") };
        assert_eq!(open.get("mode").text(), "fine");
        assert!(brief.get("skipped").is_null() && !open.get("replay").array().is_empty());
    }

    #[test]
    fn brief_keeps_redundant_lemmas_and_protect_specs() {
        let report = r#"{"version":1,"command":"audit","file":"m.dg","outcome":"weak","exit_code":2,"lemmas":[{"name":"ok","line":3,"status":"load_bearing","reason":"needed","accepted":null,"next":null},{"name":"extra","line":4,"status":"redundant","reason":"unused","accepted":null,"next":"remove"}]}"#;
        let brief = Json::parse(&reduced(report, "")).unwrap();
        let [open] = brief.get("lemmas").array() else { panic!("{brief:?}") };
        assert_eq!(open.get("name").text(), "extra");

        let drift = r#"{"version":1,"command":"check","file":"m.dg","outcome":"spec_drift","exit_code":1,"protect_specs":{"ref":"HEAD","ok":false,"violations":[{"kind":"removed_invariant","id":"safe","file":"m.dg","line":null,"reason":"removed","next":"restore"}]}}"#;
        let brief2 = Json::parse(&reduced(drift, "")).unwrap();
        assert_eq!(brief2.get("protect_specs").get("ref").text(), "HEAD");
        assert_eq!(brief2.get("protect_specs").get("violations").array().len(), 1);
    }
}
