//! SARIF 2.1.0 output (`--sarif`) for `check`, `test`, `audit` and `prove`.
//!
//! Converts Danger's structured JSON claim and audit reports into SARIF 2.1.0 for
//! GitHub Code Scanning and CI pipelines (inspired by `apenugon/maraca` and
//! `Krshs90/rattle-guard`, Apache-2.0).

use super::quoted;
use crate::cargo::json::Json;

struct ResultItem {
    rule: &'static str,
    level: &'static str,
    message: String,
    file: Option<String>,
    line: Option<u64>,
}

#[derive(Default)]
struct Summary {
    settled: usize,
    broken: usize,
    undecided: usize,
    accepted: usize,
    results: Vec<ResultItem>,
}

/// Renders a Danger `--json` report as a SARIF 2.1.0 JSON document.
pub(crate) fn render(report: &str) -> String {
    let Ok(all) = Json::parse(report) else {
        return report.to_owned();
    };
    let mut summary = Summary::default();
    collect(&all, None, &mut summary);
    let command = all.get("command").str().unwrap_or("danger");
    let outcome = all
        .get("overall")
        .str()
        .or_else(|| all.get("status").str())
        .or_else(|| all.get("outcome").str())
        .unwrap_or("unknown");

    let rules = [
        ("danger/claim-broken", "Broken claim", "A real execution trace violates a declared or built-in claim."),
        ("danger/claim-undecided", "Undecided claim", "A claim was neither proved nor exhaustively checked."),
        ("danger/claim-accepted", "Accepted gap", "An undecided claim is explicitly accepted in source."),
        ("danger/audit-break", "Uncovered audit break", "An intentional program break was not caught by any claim."),
        ("danger/audit-mutant", "Surviving mutation", "A mutated program still satisfied all claims."),
        ("danger/redundant-lemma", "Redundant lemma", "A declared lemma is not load-bearing for any proved claim."),
        ("danger/redundant-precondition", "Redundant precondition", "A function #[requires] precondition is not load-bearing for its contract proof."),
        ("danger/weak-postcondition", "Weak postcondition", "A function #[ensures] postcondition is tautological regardless of the function body."),
        ("danger/cheat-accepted", "Weak contract accepts trivial cheat body", "A trivial constant or identity return body satisfies the function's #[requires] => #[ensures] contract."),
        ("danger/spec-drift", "Protected specification weakened", "A protected claim, lemma, expect, or accept was weakened or removed relative to the git baseline."),
        ("danger/model-warning", "Model warning", "A model-level soundness or vacuity warning."),
        ("danger/deprecated-syntax", "Deprecated syntax", "Deprecated Danger syntax or flag; update to the replacement."),
        ("danger/proof-error", "Proof or audit error", "A proof obligation or static AnTT proof audit failed."),
    ];
    let rules_json: Vec<String> = rules
        .iter()
        .map(|(id, name, desc)| {
            format!(
                "{{\"id\":{},\"name\":{},\"shortDescription\":{{\"text\":{}}}}}",
                quoted(id),
                quoted(name),
                quoted(desc)
            )
        })
        .collect();

    let results_json: Vec<String> = summary
        .results
        .iter()
        .map(|item| {
            let mut fields = vec![
                format!("\"ruleId\":{}", quoted(item.rule)),
                format!("\"level\":{}", quoted(item.level)),
                format!("\"message\":{{\"text\":{}}}", quoted(&item.message)),
            ];
            if let Some(file) = &item.file {
                let mut phys = vec![format!("\"artifactLocation\":{{\"uri\":{}}}", quoted(file))];
                if let Some(line) = item.line.filter(|l| *l > 0) {
                    phys.push(format!("\"region\":{{\"startLine\":{line}}}"));
                }
                fields.push(format!("\"locations\":[{{\"physicalLocation\":{{{}}}}}]", phys.join(",")));
            }
            format!("{{{}}}", fields.join(","))
        })
        .collect();

    format!(
        "{{\"$schema\":\"https://json.schemastore.org/sarif-2.1.0.json\",\"version\":\"2.1.0\",\"runs\":[{{\"tool\":{{\"driver\":{{\"name\":\"Danger\",\"version\":{},\"informationUri\":\"https://github.com/JackDanger/danger\",\"rules\":[{}]}}}},\"results\":[{}],\"properties\":{{\"command\":{},\"outcome\":{},\"settled\":{},\"broken\":{},\"undecided\":{},\"accepted\":{}}}}}]}}",
        quoted(env!("CARGO_PKG_VERSION")),
        rules_json.join(","),
        results_json.join(","),
        quoted(command),
        quoted(outcome),
        summary.settled,
        summary.broken,
        summary.undecided,
        summary.accepted,
    )
}

fn line_of(value: &Json) -> Option<u64> {
    match value {
        Json::Number(n) if *n >= 1.0 => Some(*n as u64),
        _ => None,
    }
}

fn collect(node: &Json, fallback_file: Option<&str>, out: &mut Summary) {
    let file = node
        .get("file")
        .str()
        .or_else(|| node.get("input").str())
        .or(fallback_file);

    for claim in node.get("claims").array() {
        let id = claim.get("id").str().unwrap_or("claim");
        let outcome = claim.get("outcome").str().unwrap_or("undecided");
        let reason = claim.get("reason").str().unwrap_or("");
        let claim_file = claim.get("file").str().or(file).map(str::to_owned);
        let line = line_of(claim.get("line"));
        match outcome {
            "settled" => out.settled += 1,
            "broken" => {
                out.broken += 1;
                let mut msg = format!("claim `{id}` broken: {reason}");
                if let Some(trace) = claim.get("trace").str().filter(|t| !t.is_empty()) {
                    msg.push('\n');
                    msg.push_str(trace);
                }
                out.results.push(ResultItem { rule: "danger/claim-broken", level: "error", message: msg, file: claim_file, line });
            }
            "accepted" => {
                out.accepted += 1;
                let why = claim.get("accepted").str().unwrap_or(reason);
                out.results.push(ResultItem {
                    rule: "danger/claim-accepted",
                    level: "note",
                    message: format!("claim `{id}` accepted: {why}"),
                    file: claim_file,
                    line,
                });
            }
            _ => {
                out.undecided += 1;
                let mut msg = format!("claim `{id}` undecided: {reason}");
                if let Some(next) = claim.get("next").str().filter(|n| !n.is_empty()) {
                    msg.push_str(&format!(" (next: {next})"));
                }
                out.results.push(ResultItem { rule: "danger/claim-undecided", level: "warning", message: msg, file: claim_file, line });
            }
        }
    }

    for warning in node.get("warnings").array() {
        if let Some(text) = warning.get("text").str() {
            out.results.push(ResultItem {
                rule: "danger/model-warning",
                level: "warning",
                message: text.to_owned(),
                file: file.map(str::to_owned),
                line: line_of(warning.get("line")),
            });
        }
    }

    for dep in node.get("deprecations").array() {
        if let Some(message) = dep.get("message").str() {
            let dep_file = dep.get("file").str().filter(|f| !f.is_empty()).or(file).map(str::to_owned);
            out.results.push(ResultItem {
                rule: "danger/deprecated-syntax",
                level: "warning",
                message: message.to_owned(),
                file: dep_file,
                line: line_of(dep.get("line")),
            });
        }
    }

    for brk in node.get("breaks").array() {
        if !brk.get("next").is_null() && brk.get("accepted").is_null() {
            let id = brk.get("id").str().unwrap_or("break");
            let what = brk.get("break").str().unwrap_or("");
            let next = brk.get("next").str().unwrap_or("");
            out.results.push(ResultItem {
                rule: "danger/audit-break",
                level: "warning",
                message: format!("uncovered break `{id}`: {what} (next: {next})"),
                file: file.map(str::to_owned),
                line: line_of(brk.get("line")),
            });
        }
    }

    for lemma in node.get("lemmas").array() {
        if lemma.get("status").str() == Some("redundant") && lemma.get("accepted").is_null() {
            let name = lemma.get("name").str().unwrap_or("lemma");
            let reason = lemma.get("reason").str().unwrap_or("not load-bearing");
            out.results.push(ResultItem {
                rule: "danger/redundant-lemma",
                level: "warning",
                message: format!("redundant lemma `{name}`: {reason}"),
                file: file.map(str::to_owned),
                line: line_of(lemma.get("line")),
            });
        }
    }

    for contract in node.get("contracts").array() {
        let status = contract.get("status").str().unwrap_or("");
        if matches!(status, "redundant" | "tautological") {
            let fn_name = contract.get("function").str().unwrap_or("fn");
            let expr = contract.get("expr").str().unwrap_or("");
            let reason = contract.get("reason").str().unwrap_or("weak contract clause");
            let rule = if status == "redundant" {
                "danger/redundant-precondition"
            } else {
                "danger/weak-postcondition"
            };
            out.results.push(ResultItem {
                rule,
                level: "warning",
                message: format!("contract `{fn_name}` ({expr}): {reason}"),
                file: file.map(str::to_owned),
                line: line_of(contract.get("line")),
            });
        }
    }

    for ch in node.get("cheats").array() {
        if ch.get("status").str() == Some("cheat_accepted") && ch.get("accepted").is_null() {
            let fn_name = ch.get("function").str().unwrap_or("fn");
            let reason = ch.get("reason").str().unwrap_or("trivial cheat body satisfies contract");
            out.results.push(ResultItem {
                rule: "danger/cheat-accepted",
                level: "warning",
                message: format!("weak contract `{fn_name}` (cheat_accepted): {reason}"),
                file: file.map(str::to_owned),
                line: line_of(ch.get("line")),
            });
        }
    }

    for drift in node.get("protect_specs").get("violations").array() {
        let kind = drift.get("kind").str().unwrap_or("spec_drift");
        let reason = drift.get("reason").str().unwrap_or("protected specification changed");
        let drift_file = drift.get("file").str().or(file).map(str::to_owned);
        out.broken += 1;
        out.results.push(ResultItem {
            rule: "danger/spec-drift",
            level: "error",
            message: format!("[{kind}] {reason}"),
            file: drift_file,
            line: line_of(drift.get("line")),
        });
    }

    for mutant in node.get("mutants").array() {
        let m_out = mutant.get("outcome").str().unwrap_or("");
        if !matches!(m_out, "killed" | "equivalent" | "invalid" | "") {
            let site = mutant.get("site").str().unwrap_or("mutant");
            let reason = mutant.get("reason").str().unwrap_or(m_out);
            out.results.push(ResultItem {
                rule: "danger/audit-mutant",
                level: "warning",
                message: format!("surviving mutant at `{site}` ({m_out}): {reason}"),
                file: file.map(str::to_owned),
                line: line_of(mutant.get("line")),
            });
        }
    }

    for unproved in node.get("unproved").array() {
        let claim = unproved.get("claim").str().unwrap_or("claim");
        let reason = unproved.get("reason").str().unwrap_or("unproved");
        out.undecided += 1;
        out.results.push(ResultItem {
            rule: "danger/claim-undecided",
            level: "warning",
            message: format!("claim `{claim}` unproved: {reason}"),
            file: file.map(str::to_owned),
            line: None,
        });
    }

    for finding in node.get("findings").array() {
        if finding.get("severity").str() == Some("error") && matches!(finding.get("analysis").str(), Some("antt-audit" | "contract")) {
            let msg = finding.get("message").str().unwrap_or("proof error");
            let rule = if finding.get("analysis").str() == Some("contract") {
                out.broken += 1;
                "danger/claim-broken"
            } else {
                "danger/proof-error"
            };
            out.results.push(ResultItem {
                rule,
                level: "error",
                message: msg.to_owned(),
                file: file.map(str::to_owned),
                line: line_of(finding.get("line")),
            });
        }
    }

    for sub in node.get("results").array() {
        collect(sub, file, out);
    }
    for sub in node.get("models").array() {
        collect(sub, file, out);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn renders_valid_sarif_for_claims_and_warnings() {
        let report = r#"{"version":1,"command":"check","input":"m.dg","overall":"broken","claims":[{"id":"safe","kind":"invariant","file":"m.dg","line":12,"outcome":"broken","status":"broken","scope":null,"given":[],"reason":"violated","next":"fix","accepted":null,"trace":"step 1"},{"id":"overflow","kind":"overflow","file":"m.dg","line":null,"outcome":"accepted","status":"unchecked","scope":null,"given":[],"reason":"not checked","next":null,"accepted":"bounded"},{"id":"deadlock","kind":"deadlock","file":"m.dg","line":null,"outcome":"settled","status":"proved","scope":"every","given":[],"reason":"proved","next":null,"accepted":null}],"warnings":[{"line":7,"text":"`always_ok` is vacuously true"}]}"#;
        let sarif = render(report);
        let parsed = Json::parse(&sarif).expect("SARIF must be valid JSON");
        assert_eq!(parsed.get("version").str(), Some("2.1.0"));
        let run = &parsed.get("runs").array()[0];
        assert_eq!(run.get("tool").get("driver").get("name").str(), Some("Danger"));
        let results = run.get("results").array();
        assert_eq!(results.len(), 3, "{sarif}");
        assert_eq!(results[0].get("ruleId").str(), Some("danger/claim-broken"));
        assert_eq!(results[0].get("level").str(), Some("error"));
        assert_eq!(results[1].get("ruleId").str(), Some("danger/claim-accepted"));
        assert_eq!(results[1].get("level").str(), Some("note"));
        assert_eq!(results[2].get("ruleId").str(), Some("danger/model-warning"));
        assert_eq!(run.get("properties").get("settled"), &Json::Number(1.0));
        assert_eq!(run.get("properties").get("broken"), &Json::Number(1.0));
    }

    #[test]
    fn renders_sarif_for_redundant_lemmas_and_spec_drift() {
        let audit_report = r#"{"version":1,"command":"audit","file":"m.dg","outcome":"weak","exit_code":2,"lemmas":[{"name":"l_extra","line":5,"status":"redundant","dependents":[],"reason":"still proves","accepted":null,"next":"remove"},{"name":"l_used","line":4,"status":"load_bearing","dependents":["safe"],"reason":"required","accepted":null,"next":null}]}"#;
        let sarif = render(audit_report);
        let parsed = Json::parse(&sarif).expect("valid SARIF");
        let results = parsed.get("runs").array()[0].get("results").array();
        assert_eq!(results.len(), 1, "{sarif}");
        assert_eq!(results[0].get("ruleId").str(), Some("danger/redundant-lemma"));
        assert_eq!(results[0].get("level").str(), Some("warning"));

        let drift_report = r#"{"version":1,"command":"check","file":"m.dg","outcome":"spec_drift","exit_code":1,"protect_specs":{"ref":"HEAD","ok":false,"violations":[{"kind":"removed_invariant","id":"safe","file":"m.dg","line":null,"reason":"invariant `safe` was removed relative to `HEAD`","next":"restore"}]}}"#;
        let sarif2 = render(drift_report);
        let parsed2 = Json::parse(&sarif2).expect("valid SARIF");
        let results2 = parsed2.get("runs").array()[0].get("results").array();
        assert_eq!(results2.len(), 1, "{sarif2}");
        assert_eq!(results2[0].get("ruleId").str(), Some("danger/spec-drift"));
        assert_eq!(results2[0].get("level").str(), Some("error"));
    }
}
