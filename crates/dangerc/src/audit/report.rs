//! What an audit says, as text and as JSON. Both carry the same facts.

use std::path::Path;
use std::process::ExitCode;

use super::cheat::CheatStatus;
use super::lemmas::LemmaStatus;
use super::{Audit, Audited, Finding, Request, Status, Suggestion, Taken};
use crate::cli::quoted;
use crate::formal::control::contracts::ContractAuditStatus;

/// What the checker says of a break that is undecided only because the original is.
const TOO_MANY: &str = "the original program has more states than the audit explores";

/// Whether no claim notices a break that something could notice, and nobody accepted it.
fn is_gap(finding: &Finding) -> bool {
    finding.status.is_gap() && finding.accepted.is_none()
}

/// The exit codes of docs/claims.md: a gap is something left to do, as an undecided claim is.
fn verdict(audit: &Audit) -> (&'static str, u8) {
    match audit.stopped.as_ref().map(|(how, _, _)| how.as_str()) {
        Some("broken") => return ("broken", 1),
        Some("refused") => return ("refused", 3),
        Some(_) => return ("undecided", 2),
        None => {}
    }
    let open = |status: Status| audit.findings.iter().any(|f| f.status == status && f.accepted.is_none());
    if !audit.stale.is_empty() {
        ("stale_acceptance", 4)
    } else if audit.findings.iter().any(is_gap)
        || audit.remarks.iter().any(|r| r.accepted.is_none())
        || audit.lemmas.iter().any(|l| l.status == LemmaStatus::Redundant && l.accepted.is_none())
        || audit.contracts.iter().any(|c| matches!(c.status, ContractAuditStatus::Redundant | ContractAuditStatus::Tautological))
        || audit.cheats.iter().any(|c| (c.status == CheatStatus::CheatAccepted && c.accepted.is_none()) || !c.refused_regressed.is_empty())
    {
        ("weak", 2)
    } else if open(Status::Undecided) {
        ("undecided", 2)
    } else if audit.nothing.is_some() && audit.findings.is_empty() {
        ("nothing_to_break", 2)
    } else {
        ("strong", 0)
    }
}

fn failure(file: Option<&Path>, why: &str) -> String {
    let file = file.map_or(String::new(), |file| format!("\"file\":{},", quoted(&file.to_string_lossy())));
    format!("{{\"version\":1,\"command\":\"audit\",{file}\"outcome\":\"error\",\"exit_code\":4,\"error\":{}}}", quoted(why))
}

pub fn error(json: bool, message: &str) {
    if json {
        crate::cli::brief::emit(&failure(None, message));
    } else {
        eprintln!("error: {message}");
    }
}

fn step(taken: &Taken) -> String {
    let changes = if taken.changes.is_empty() { String::new() } else { format!("  [{}]", taken.changes) };
    format!("{} {}{changes}", taken.who, taken.from)
}

fn command(request: &Request, audit: &Audit, verb: &str) -> String {
    let mut text = format!("danger {verb} {}", request.file.display());
    for v in &audit.variants {
        text.push_str(&format!(" --variant {v}"));
    }
    if let Some(m) = &audit.model {
        text.push_str(&format!(" --model {m}"));
    }
    text
}

fn place(suggestion: &Suggestion) -> String {
    let labels: Vec<String> = suggestion.labels.iter().map(|mark| mark.told()).collect();
    if labels.is_empty() {
        return suggestion.before.map_or(String::new(), |line| format!(" before line {line}"));
    }
    format!(" with {}", labels.join(" and "))
}

/// The states the original may keep, and what sets that number, in words.
pub fn budget(request: &Request, audit: &Audit) -> Option<String> {
    let (states, by) = audit.budget.as_ref()?;
    let size = audit.bound.map(|(bytes, all)| {
        let room = if all >= 1 << 20 { format!("{} MB", all >> 20) } else { format!("{} KB", all >> 10) };
        format!("states of {bytes} bytes fill {room}")
    });
    let size = size.unwrap_or_default();
    let why = match by.as_str() {
        "max-states" => "set by --max-states".to_string(),
        "memory-mb" => match request.states {
            Some(asked) => format!("set by --memory-mb, below the {asked} that --max-states asks for: {size}"),
            None => format!("set by --memory-mb: {size}"),
        },
        "memory" => match request.states {
            Some(asked) => format!("set by the audit's memory bound, below the {asked} that --max-states asks for: {size}; --memory-mb raises it"),
            None => format!("set by the audit's memory bound: {size}; --memory-mb raises it"),
        },
        "quick" => "the quick audit's bound".to_string(),
        _ => "the default bound; --max-states sets it".to_string(),
    };
    Some(format!("state budget: {states} states, {why}"))
}

/// The one thing to do about a finding.
fn next(request: &Request, audit: &Audit, k: usize) -> String {
    let finding = &audit.findings[k];
    if finding.status == Status::Undecided && audit.cut.as_deref() == Some("memory") {
        // The original takes three quarters of what --memory-mb gives.
        let mb = ((audit.bound.map_or(0, |(_, all)| all) / 3 * 4) >> 20).max(1).saturating_mul(4);
        return format!("give its states more memory with `{} --memory-mb {mb}`, or add a `model audit {{ .. }}` block with smaller values, which audits then use", command(request, audit, "audit"));
    }
    if finding.status == Status::Undecided && request.states.is_some() {
        return "add a `model audit { .. }` block with smaller values, which audits then use".into();
    }
    if finding.status == Status::Undecided {
        let bound = audit.states.max(400_000).saturating_mul(4);
        return format!("add a `model audit {{ .. }}` block with smaller values, which audits then use, or run `{} --max-states {bound}`", command(request, audit, "audit"));
    }
    if matches!(finding.status, Status::Fewer | Status::Unreceived) {
        return format!("no claim about every run can notice this: make what is lost certain and state it as a `property`, or write `accept {}: \"REASON\";`", finding.made.id);
    }
    if finding.status == Status::Untested {
        return format!("give the model values or a process that put the comparison to the test, or leave it out of the claim, or write `accept {}: \"REASON\";`", finding.made.id);
    }
    match audit.suggestions.iter().find(|s| s.breaks.contains(&k)) {
        Some(suggestion) => format!("add `{}`{}, which holds here and fails with this break", suggestion.line, place(suggestion)),
        None if !finding.hint.is_empty() => finding.hint.clone(),
        None => "add an `assert!` or an `invariant` that is false in the last state of this run".into(),
    }
}

fn count(audit: &Audit, status: Status) -> usize {
    audit.findings.iter().filter(|f| f.status == status && f.accepted.is_none()).count()
}

/// The models of a package. The package gets the verdict of the model that needs attention first.
pub fn print_all(package: &Path, models: &[Audited]) -> ExitCode {
    const FIRST: [u8; 5] = [1, 4, 2, 3, 0];
    let told = |audited: &Result<Audit, String>| audited.as_ref().map_or(("error", 4), verdict);
    let verdicts = models.iter().map(|(_, audited)| told(audited));
    let (outcome, code) = verdicts.min_by_key(|(_, code)| FIRST.iter().position(|c| c == code)).unwrap_or(("error", 4));
    if let Some(receipt_path) = models.first().and_then(|(req, _)| req.receipt.as_ref()) {
        let passed = models.iter().filter(|(_, audited)| told(audited).1 == 0).count();
        let failed = models.len().saturating_sub(passed);
        let r_input = crate::cli::receipt::ReceiptInput {
            command: "audit".into(),
            input_path: package.to_path_buf(),
            second_solver: None,
            antt_audit: crate::cli::receipt::AnttAudit { axioms: 0, proof_holes: 0, unproved: failed },
            claims: Vec::new(),
            settled: passed,
            open: failed,
            broken: 0,
            scope: "package audit".into(),
            exit_code: code,
            arm64_validate_digest: None,
            relink_deterministic: None,
            limits: Vec::new(),
        };
        if let Err(why) = crate::cli::receipt::write(receipt_path, &r_input) {
            error(models.first().is_some_and(|(r, _)| r.json), &why);
            return ExitCode::from(4);
        }
    }
    if models.first().is_some_and(|(request, _)| request.json) {
        let each = models.iter().map(|(request, audited)| match audited {
            Ok(audit) => json(request, audit, verdict(audit).0, verdict(audit).1),
            Err(why) => failure(Some(&request.file), why),
        });
        let each: Vec<String> = each.collect();
        crate::cli::brief::emit(&format!(
            "{{\"version\":1,\"command\":\"audit\",\"input\":{},\"outcome\":\"{outcome}\",\"exit_code\":{code},\"models\":[{}]}}",
            quoted(&package.to_string_lossy()),
            each.join(",")
        ));
        return ExitCode::from(code);
    }
    for (request, audited) in models {
        match audited {
            Ok(audit) => text(request, audit, verdict(audit).0),
            Err(why) => println!("danger audit {}\nerror: {why}", request.file.display()),
        }
        println!();
    }
    let passed = models.iter().filter(|(_, audited)| told(audited).1 == 0).count();
    println!("PACKAGE: {}, {passed} of {} models have strong claims", outcome.to_uppercase(), models.len());
    ExitCode::from(code)
}

pub fn print(request: &Request, audit: &Audit) -> ExitCode {
    let (outcome, code) = verdict(audit);
    if let Some(receipt_path) = &request.receipt {
        let settled = audit.findings.iter().filter(|f| !is_gap(f) && f.status != Status::Undecided).count()
            + audit.lemmas.iter().filter(|l| l.status == LemmaStatus::LoadBearing).count()
            + audit.cheats.iter().filter(|c| c.status == CheatStatus::Rejected).count();
        let open = audit.findings.iter().filter(|f| is_gap(f) || (f.status == Status::Undecided && f.accepted.is_none())).count()
            + audit.remarks.iter().filter(|r| r.accepted.is_none()).count()
            + audit.lemmas.iter().filter(|l| l.status == LemmaStatus::Redundant && l.accepted.is_none()).count()
            + audit.cheats.iter().filter(|c| c.status == CheatStatus::CheatAccepted && c.accepted.is_none()).count();
        let broken = usize::from(matches!(audit.stopped.as_ref().map(|(h, _, _)| h.as_str()), Some("broken")));
        let claims = audit
            .lemmas
            .iter()
            .map(|l| crate::cli::receipt::ClaimSummary {
                id: l.name.clone(),
                kind: "lemma".into(),
                status: l.status.as_str().into(),
                scope: "ablation".into(),
            })
            .collect();
        let r_input = crate::cli::receipt::ReceiptInput {
            command: "audit".into(),
            input_path: request.file.clone(),
            second_solver: None,
            antt_audit: crate::cli::receipt::AnttAudit { axioms: 0, proof_holes: 0, unproved: open + broken },
            claims,
            settled,
            open,
            broken,
            scope: if audit.cut.is_none() { "complete audit".into() } else { "bounded audit".into() },
            exit_code: code,
            arm64_validate_digest: None,
            relink_deterministic: None,
            limits: Vec::new(),
        };
        if let Err(why) = crate::cli::receipt::write(receipt_path, &r_input) {
            error(request.json, &why);
            return ExitCode::from(4);
        }
    }
    if request.json {
        crate::cli::brief::emit(&json(request, audit, outcome, code));
    } else {
        text(request, audit, outcome);
    }
    ExitCode::from(code)
}

/// What `danger test` adds to its report.
pub struct Short {
    pub text: String,
    pub json: String,
}

pub fn short(request: &Request, audited: Result<Audit, String>) -> Short {
    let next = format!("danger audit {}", request.file.display());
    let said = |outcome: &str, text: String, counts: String| Short {
        json: format!("{{\"outcome\":{}{counts},\"next\":{}}}", quoted(outcome), if text.is_empty() { "null".into() } else { quoted(&next) }),
        text,
    };
    let audit = match audited {
        Ok(audit) => audit,
        Err(why) => {
            let why = why.lines().next().unwrap_or_default().to_string();
            return said("error", format!("claims not audited: {why}\n  next: run `{next}`"), String::new());
        }
    };
    let (outcome, _) = verdict(&audit);
    if audit.cut.is_some() {
        return said("not_audited", format!("claims not audited here: the model has more states than the quick audit of `danger test` explores\n  next: run `{next}`, unless it has already passed"), String::new());
    }
    if let Some((_, _, why)) = &audit.stopped {
        return said("not_audited", format!("claims not audited: {why}\n  next: run `{next}`"), String::new());
    }
    let ids = |status: Status| -> Vec<&Finding> { audit.findings.iter().filter(|f| f.status == status && f.accepted.is_none()).collect() };
    let gaps: Vec<&Finding> = audit.findings.iter().filter(|f| is_gap(f)).collect();
    let undecided = ids(Status::Undecided);
    let remarks: Vec<_> = audit.remarks.iter().filter(|r| r.accepted.is_none()).collect();
    let mut lines = Vec::new();
    if !gaps.is_empty() {
        let shown: Vec<String> = gaps.iter().take(NAMED_IN_TEST).map(|f| format!("line {}: {}", f.made.line, f.made.what)).collect();
        let more = gaps.len().saturating_sub(NAMED_IN_TEST);
        let more = if more > 0 { format!("\n  and {more} more") } else { String::new() };
        lines.push(format!("weak claims: {} of {} ways to break this program go unnoticed\n  {}{more}", gaps.len(), audit.findings.len(), shown.join("\n  ")));
    }
    lines.extend(remarks.iter().map(|r| format!("weak claims: line {}: `{}`: {}", r.line, r.id, r.reason)));
    lines.extend(audit.stale.iter().map(|(id, line, why)| format!("line {line}: `accept {id}` accepts a gap that is not there: {why}")));
    if lines.is_empty() && outcome == "nothing_to_break" {
        lines.push(format!("claims not audited: {}", audit.nothing.as_deref().unwrap_or_default()));
    }
    if lines.is_empty() && !undecided.is_empty() {
        lines.push(format!("claims partly audited: {} of {} breaks are undecided", undecided.len(), audit.findings.len()));
    }
    let text = if lines.is_empty() { String::new() } else { format!("{}\n  next: run `{next}`", lines.join("\n")) };
    let listed = |all: &[&Finding]| all.iter().map(|f| quoted(&f.made.id)).collect::<Vec<_>>().join(",");
    let counts = format!(
        ",\"breaks\":{},\"unnoticed\":[{}],\"undecided\":[{}],\"claims\":[{}]",
        audit.findings.len(),
        listed(&gaps),
        listed(&undecided),
        remarks.iter().map(|r| quoted(&r.id)).collect::<Vec<_>>().join(","),
    );
    said(outcome, text, counts)
}

/// Breaks that `danger test` names.
const NAMED_IN_TEST: usize = 3;
/// Steps of one run, and characters of one step, that the text report shows. JSON has them all.
const LONGEST_RUN: usize = 8;
const LONGEST_STEP: usize = 200;

fn text(request: &Request, audit: &Audit, outcome: &str) {
    let file = request.file.display();
    let mut with: Vec<String> = audit.variants.iter().map(|v| format!("+{v}")).collect();
    with.extend(audit.model.iter().map(|m| format!("model {m}")));
    let with = if with.is_empty() { String::new() } else { format!(" ({})", with.join(" ")) };
    println!("danger audit {file}{with}");
    if let Some(budget) = budget(request, audit) {
        println!("  {budget}");
    }
    if let Some((how, claim, why)) = &audit.stopped {
        let what = match how.as_str() {
            "broken" => format!("the program itself breaks `{claim}`: {why}"),
            "vacuous" => format!("the program itself gets no pass: {why}"),
            "refused" => format!("the checker refuses the program: {why}"),
            _ => format!("the program itself could not be explored: {why}"),
        };
        println!("{what}\n  next: run `{}` and fix that first", command(request, audit, "check"));
    }
    let gaps: Vec<usize> = (0..audit.findings.len()).filter(|&k| is_gap(&audit.findings[k])).collect();
    let mut told = Vec::new();
    for suggestion in &audit.suggestions {
        let its: Vec<usize> = gaps.iter().copied().filter(|k| suggestion.breaks.contains(k) && !told.contains(k)).collect();
        if its.is_empty() {
            continue;
        }
        println!("\nNo claim notices {}:", if its.len() == 1 { "this break" } else { "these breaks" });
        its.iter().for_each(|&k| gap(request, &audit.findings[k]));
        run(&audit.findings[its[0]], its.len() > 1);
        println!("  next: add `{}`{}\n        It holds here and fails with {}.", suggestion.line, place(suggestion), if its.len() == 1 { "this break" } else { "each of them" });
        told.extend(its);
    }
    for (status, how) in [
        (Status::Fewer, "Some of what the program can do is lost with these, and nothing new happens. No claim about every run can notice that:"),
        (Status::Unreceived, "Only messages that nobody receives differ with these. No claim can name them:"),
    ] {
        let its: Vec<usize> = gaps.iter().copied().filter(|&k| audit.findings[k].status == status).collect();
        if !its.is_empty() {
            println!("\n{how}");
            its.iter().for_each(|&k| gap(request, &audit.findings[k]));
            println!("  next: make what is lost certain and state it as a `property`, or accept each with a line like\n        `accept {}: \"REASON\";`", audit.findings[its[0]].made.id);
            told.extend(its);
        }
    }
    let its: Vec<usize> = gaps.iter().copied().filter(|&k| audit.findings[k].status == Status::Untested).collect();
    if !its.is_empty() {
        println!("\nA claim still holds with one of its comparisons turned around, so no run tests that comparison:");
        its.iter().for_each(|&k| println!("  {}  {file}:{}: {}", audit.findings[k].made.id, audit.findings[k].made.line, audit.findings[k].made.what));
        println!("  next: {}", next(request, audit, its[0]));
        told.extend(its);
    }
    for &k in gaps.iter().filter(|k| !told.contains(k)) {
        println!("\nNo claim notices this break:");
        gap(request, &audit.findings[k]);
        run(&audit.findings[k], false);
        println!("  next: {}", next(request, audit, k));
    }
    let undecided: Vec<usize> = (0..audit.findings.len()).filter(|&k| audit.findings[k].status == Status::Undecided && audit.findings[k].accepted.is_none()).collect();
    if let Some(&first) = undecided.first() {
        // A break whose own new states ran out is named, since it is that break that makes the model larger.
        let (own, cut): (Vec<usize>, Vec<usize>) = undecided.iter().partition(|&&k| audit.cut.is_none() || audit.findings[k].detail != TOO_MANY);
        if let (Some(cut_by), false) = (&audit.cut, cut.is_empty()) {
            let states = audit.states;
            let lines: std::collections::BTreeSet<u32> = cut.iter().map(|&k| audit.findings[k].made.line).collect();
            let lines: Vec<String> = lines.iter().map(u32::to_string).collect();
            let limit = match (cut_by.as_str(), audit.bound) {
                ("memory", Some((bytes, all))) => {
                    let room = if all >= 1 << 20 { format!("{} MB", all >> 20) } else { format!("{} KB", all >> 10) };
                    format!("the audit's memory bound allows ({states} states of {bytes} bytes fill its {room}; --memory-mb sets it)")
                }
                ("memory", None) => format!("the audit's memory bound allows ({states})"),
                _ => format!("the audit's bound allows ({states})"),
            };
            println!("\nUndecided: {} breaks, because the model itself has more states than {limit}", cut.len());
            println!("  at lines {}. Each one is in --json.", lines.join(", "));
        }
        if !own.is_empty() {
            println!("\nUndecided, so neither noticed nor known to be harmless{}:", if audit.cut.is_some() { ", each because of what the break adds to the model" } else { "" });
            for &k in &own {
                let f = &audit.findings[k];
                println!("  {}  {file}:{}: {}\n    {}", f.made.id, f.made.line, f.made.what, f.detail);
            }
        }
        println!("  next: {}", next(request, audit, first));
    }
    for remark in audit.remarks.iter().filter(|r| r.accepted.is_none()) {
        println!("\n{file}:{}: `{}`: {}\n  next: {}", remark.line, remark.id, remark.reason, remark.next);
    }
    for lemma in audit.lemmas.iter().filter(|l| l.status == LemmaStatus::Redundant && l.accepted.is_none()) {
        println!(
            "\nRedundant lemma (not load-bearing for any proved claim):\n  {file}:{}: lemma `{}`: {}\n  next: remove `lemma {}` or write `accept {}: \"REASON\";`",
            lemma.line, lemma.name, lemma.reason, lemma.name, lemma.name
        );
    }
    let load_bearing: Vec<_> = audit.lemmas.iter().filter(|l| l.status == LemmaStatus::LoadBearing).collect();
    if !load_bearing.is_empty() {
        println!("\nLoad-bearing lemmas:");
        for lemma in &load_bearing {
            println!("  {file}:{}: lemma `{}` (required by: {})", lemma.line, lemma.name, lemma.dependents.join(", "));
        }
    }
    for lemma in audit.lemmas.iter().filter(|l| l.status == LemmaStatus::Redundant && l.accepted.is_some()) {
        println!(
            "\naccepted  lemma `{}`  {file}:{}: {}\n  because {}",
            lemma.name,
            lemma.line,
            lemma.reason,
            lemma.accepted.as_deref().unwrap_or_default()
        );
    }
    for c in audit.contracts.iter().filter(|c| c.status == ContractAuditStatus::Redundant) {
        println!(
            "\nRedundant precondition (not load-bearing for `{}`):\n  {file}:{}: #[requires({})]: {}\n  next: remove `#[requires({})]` or strengthen `{}`'s `#[ensures]` postcondition",
            c.fn_name, c.line, c.expr, c.reason, c.expr, c.fn_name
        );
    }
    for c in audit.contracts.iter().filter(|c| c.status == ContractAuditStatus::Tautological) {
        println!(
            "\nWeak postcondition (tautological for `{}`):\n  {file}:{}: #[ensures({})]: {}\n  next: strengthen `#[ensures]` so it depends on `{}`'s return value",
            c.fn_name, c.line, c.expr, c.reason, c.fn_name
        );
    }
    for ch in audit.cheats.iter().filter(|c| (c.status == CheatStatus::CheatAccepted && c.accepted.is_none()) || !c.refused_regressed.is_empty()) {
        if !ch.refused_regressed.is_empty() {
            println!(
                "\nRefused cheat regression (`{}`):\n  {file}:{}: previously refused cheat {} is still accepted by `{}`",
                ch.fn_name,
                ch.line,
                ch.refused_regressed.iter().map(|s| format!("`{s}`")).collect::<Vec<_>>().join(", "),
                ch.fn_name,
            );
        } else {
            println!(
                "\nWeak contract (cheat_accepted for `{}`):\n  {file}:{}: {}",
                ch.fn_name,
                ch.line,
                ch.reason,
            );
        }
        if request.suggest && !ch.suggestions.is_empty() {
            println!("  suggested contract strengthening:");
            for s in &ch.suggestions {
                println!("    {s}");
            }
        }
        println!(
            "  next: strengthen `#[ensures]` on `{}` to rule out {} (or write `accept cheat_{}: \"REASON\";`)",
            ch.fn_name,
            ch.cheats.iter().map(|s| format!("`{s}`")).collect::<Vec<_>>().join(", "),
            ch.fn_name,
        );
    }
    for ch in audit.cheats.iter().filter(|c| c.status == CheatStatus::CheatAccepted && c.accepted.is_some()) {
        println!(
            "\naccepted  cheat_{}  {file}:{}: {}\n  because {}",
            ch.fn_name,
            ch.line,
            ch.reason,
            ch.accepted.as_deref().unwrap_or_default()
        );
    }
    for f in audit.findings.iter().filter(|f| f.accepted.is_some()) {
        println!("\naccepted  {}  {file}:{}: {}\n  because {}", f.made.id, f.made.line, f.made.what, f.accepted.as_deref().unwrap_or_default());
    }
    for r in audit.remarks.iter().filter(|r| r.accepted.is_some()) {
        println!("\naccepted  {}  {file}:{}: {}\n  because {}", r.id, r.line, r.reason, r.accepted.as_deref().unwrap_or_default());
    }
    for (id, line, instead) in &audit.stale {
        println!("\n{file}:{line}: `accept {id}` accepts a gap that is not there: {instead}\n  next: delete the line");
    }
    let mut lines: Vec<u32> = audit.findings.iter().filter(|f| f.status == Status::Unreached).map(|f| f.made.line).collect();
    lines.dedup();
    if !lines.is_empty() {
        let lines: Vec<String> = lines.iter().map(u32::to_string).collect();
        println!("\nThe model never runs these lines, so no claim is tested on them: {}", lines.join(", "));
    }
    if audit.stopped.is_none() {
        let accepted = audit.findings.iter().filter(|f| f.accepted.is_some()).count();
        println!(
            "\n{} breaks of {} states: {} noticed, {} unnoticed, {} unnoticed that no process reads, {} that only lose behavior or messages, {} in claims that no run tests, {} undecided, {}{} refused by the checker, {} make no difference, {} never run",
            audit.findings.len(),
            audit.states,
            count(audit, Status::Noticed),
            count(audit, Status::Unnoticed),
            count(audit, Status::Unread),
            count(audit, Status::Fewer) + count(audit, Status::Unreceived),
            count(audit, Status::Untested),
            count(audit, Status::Undecided),
            if accepted > 0 { format!("{accepted} accepted, ") } else { String::new() },
            count(audit, Status::Refused),
            count(audit, Status::Same),
            count(audit, Status::Unreached),
        );
        let free: std::collections::BTreeSet<u32> = audit.findings.iter().filter(|f| f.status == Status::Same && f.made.id.contains("_relaxed_")).map(|f| f.made.line).collect();
        if !free.is_empty() {
            let lines: Vec<String> = free.iter().map(u32::to_string).collect();
            println!("No access races with the one at these lines, so its ordering could be `relaxed`: {}", lines.join(", "));
        }
        if !audit.lemmas.is_empty() {
            let lb = audit.lemmas.iter().filter(|l| l.status == LemmaStatus::LoadBearing).count();
            let red = audit.lemmas.iter().filter(|l| l.status == LemmaStatus::Redundant && l.accepted.is_none()).count();
            let acc = audit.lemmas.iter().filter(|l| l.status == LemmaStatus::Redundant && l.accepted.is_some()).count();
            let und = audit.lemmas.iter().filter(|l| l.status == LemmaStatus::Undecided).count();
            println!(
                "Lemmas: {lb} load-bearing, {red} redundant{}{}",
                if acc > 0 { format!(", {acc} accepted") } else { String::new() },
                if und > 0 { format!(", {und} undecided") } else { String::new() },
            );
        }
    }
    if request.verbose {
        eprintln!("danger: audit checker build {:.2} s, run {:.2} s", audit.build_seconds, audit.run_seconds);
    }
    if !audit.covered.is_empty() || !audit.uncovered.is_empty() {
        for name in &audit.covered {
            println!("COVERED: {name}");
        }
        for name in &audit.uncovered {
            println!("UNCOVERED: {name}");
        }
    }
    if outcome == "nothing_to_break" {
        println!("\nNothing to break: {}.", audit.nothing.as_deref().unwrap_or_default());
        println!("  next: check the spec with a variant for each mistake that matters, and `expect [VARIANT] spec NAME => violates CLAIM;`");
    }
    println!("RESULT: {} ({:.2}s)", outcome.to_uppercase().replace('_', " "), audit.build_seconds + audit.run_seconds);
}

fn gap(request: &Request, f: &Finding) {
    println!("  {}  {}:{}: {}", f.made.id, request.file.display(), f.made.line, f.made.what);
    if !f.detail.is_empty() {
        println!("    {}", f.detail);
    }
}

fn run(f: &Finding, first: bool) {
    if f.run.is_empty() {
        return;
    }
    println!("  the run{}:", if first { " with the first" } else { "" });
    let telling: Vec<&Taken> = f.run.iter().enumerate().filter(|(k, t)| !t.changes.is_empty() || k + 1 == f.run.len()).map(|(_, t)| t).collect();
    let shown = &telling[telling.len().saturating_sub(LONGEST_RUN)..];
    for taken in shown {
        let line = step(taken);
        let short: String = line.chars().take(LONGEST_STEP).collect();
        println!("    {short}{}", if short.len() < line.len() { " …" } else { "" });
    }
    if shown.len() < f.run.len() {
        println!("    ({} more steps, most of which change nothing, are in --json)", f.run.len() - shown.len());
    }
}

fn json(request: &Request, audit: &Audit, outcome: &str, code: u8) -> String {
    let text = |t: &Option<String>| t.as_deref().map_or("null".to_string(), quoted);
    let list = |all: Vec<String>| format!("[{}]", all.join(","));
    let findings = (0..audit.findings.len())
        .map(|k| {
            let f = &audit.findings[k];
            let open = is_gap(f) || f.status == Status::Undecided && f.accepted.is_none();
            let status = match f.status {
                Status::Noticed => "noticed",
                Status::Refused => "refused",
                Status::Same => "same",
                Status::Fewer => "fewer",
                Status::Unreceived => "unreceived",
                Status::Unread => "unread",
                Status::Unnoticed => "unnoticed",
                Status::Untested => "untested",
                Status::Undecided => "undecided",
                Status::Unreached => "unreached",
            };
            let claim = audit.suggestions.iter().find(|s| s.breaks.contains(&k)).map(|s| format!("{}{}", s.line, place(s)));
            let run = if f.status.is_gap() { f.run.iter().map(|t| quoted(&step(t))).collect() } else { Vec::new() };
            format!(
                "{{\"id\":{},\"file\":{},\"line\":{},\"break\":{},\"status\":\"{status}\",\"detail\":{},\"run\":{},\"claim\":{},\"accepted\":{},\"next\":{}}}",
                quoted(&f.made.id),
                quoted(&request.file.to_string_lossy()),
                f.made.line,
                quoted(&f.made.what),
                quoted(&f.detail),
                list(run),
                text(&claim),
                text(&f.accepted),
                text(&open.then(|| next(request, audit, k))),
            )
        })
        .collect();
    let remarks = audit
        .remarks
        .iter()
        .map(|r| format!("{{\"id\":{},\"line\":{},\"reason\":{},\"accepted\":{},\"next\":{}}}", quoted(&r.id), r.line, quoted(&r.reason), text(&r.accepted), text(&r.accepted.is_none().then(|| r.next.clone()))))
        .collect();
    let lemmas = audit
        .lemmas
        .iter()
        .map(|l| {
            let next = (l.status == LemmaStatus::Redundant && l.accepted.is_none())
                .then(|| format!("remove `lemma {}` or write `accept {}: \"REASON\";`", l.name, l.name));
            format!(
                "{{\"name\":{},\"line\":{},\"status\":\"{}\",\"dependents\":{},\"reason\":{},\"accepted\":{},\"next\":{}}}",
                quoted(&l.name),
                l.line,
                l.status.as_str(),
                list(l.dependents.iter().map(|d| quoted(d)).collect()),
                quoted(&l.reason),
                text(&l.accepted),
                text(&next),
            )
        })
        .collect();
    let contracts = audit
        .contracts
        .iter()
        .map(|c| {
            let next = match c.status {
                ContractAuditStatus::Redundant => Some(format!("remove `#[requires({})]` or strengthen `{}`'s `#[ensures]`", c.expr, c.fn_name)),
                ContractAuditStatus::Tautological => Some(format!("strengthen `#[ensures]` on `{}`", c.fn_name)),
                _ => None,
            };
            format!(
                "{{\"function\":{},\"clause\":{},\"expr\":{},\"line\":{},\"status\":\"{}\",\"reason\":{},\"next\":{}}}",
                quoted(&c.fn_name),
                quoted(c.clause_kind),
                quoted(&c.expr),
                c.line,
                c.status.as_str(),
                quoted(&c.reason),
                text(&next),
            )
        })
        .collect();
    let cheats = audit
        .cheats
        .iter()
        .map(|ch| {
            let next = ((ch.status == CheatStatus::CheatAccepted && ch.accepted.is_none()) || !ch.refused_regressed.is_empty()).then(|| {
                if request.suggest && !ch.suggestions.is_empty() {
                    format!(
                        "add {} on `{}` to rule out {}",
                        ch.suggestions.join(" and "),
                        ch.fn_name,
                        ch.cheats.iter().map(|s| format!("`{s}`")).collect::<Vec<_>>().join(", ")
                    )
                } else {
                    format!(
                        "strengthen `#[ensures]` on `{}` to rule out {}",
                        ch.fn_name,
                        ch.cheats.iter().map(|s| format!("`{s}`")).collect::<Vec<_>>().join(", ")
                    )
                }
            });
            format!(
                "{{\"function\":{},\"line\":{},\"status\":\"{}\",\"cheats\":{},\"suggestions\":{},\"refused_regressed\":{},\"ensures\":{},\"tested\":{},\"reason\":{},\"accepted\":{},\"next\":{}}}",
                quoted(&ch.fn_name),
                ch.line,
                ch.status.as_str(),
                list(ch.cheats.iter().map(|s| quoted(s)).collect()),
                list(ch.suggestions.iter().map(|s| quoted(s)).collect()),
                list(ch.refused_regressed.iter().map(|s| quoted(s)).collect()),
                list(ch.ensures.iter().map(|s| quoted(s)).collect()),
                ch.tested,
                quoted(&ch.reason),
                text(&ch.accepted),
                text(&next),
            )
        })
        .collect();
    let stopped = audit.stopped.as_ref().map_or("null".to_string(), |(how, claim, why)| {
        format!("{{\"status\":{},\"claim\":{},\"reason\":{},\"next\":{}}}", quoted(how), quoted(claim), quoted(why), quoted(&format!("run `{}` and fix that first", command(request, audit, "check"))))
    });
    let covers_field = if audit.covered.is_empty() && audit.uncovered.is_empty() {
        String::new()
    } else {
        format!(
            ",\"covered\":{},\"uncovered\":{}",
            list(audit.covered.iter().map(|s| quoted(s)).collect()),
            list(audit.uncovered.iter().map(|s| quoted(s)).collect()),
        )
    };
    format!(
        "{{\"version\":1,\"command\":\"audit\",\"file\":{},\"variants\":{},\"model\":{},\"outcome\":\"{outcome}\",\"exit_code\":{code},\"states\":{},\"complete\":{},\"budget\":{},\"original\":{stopped},\"breaks\":{},\"claims\":{},\"lemmas\":{},\"contracts\":{},\"cheats\":{},\"stale_acceptances\":{}{covers_field},\"seconds\":{:.2}}}",
        quoted(&request.file.to_string_lossy()),
        list(audit.variants.iter().map(|v| quoted(v)).collect()),
        text(&audit.model),
        audit.states,
        audit.cut.is_none() && audit.stopped.is_none(),
        audit.budget.as_ref().map_or("null".into(), |(states, by)| format!("{{\"states\":{states},\"set_by\":{},\"text\":{}}}", quoted(by), quoted(&budget(request, audit).unwrap_or_default()))),
        list(findings),
        list(remarks),
        list(lemmas),
        list(contracts),
        list(cheats),
        list(audit.stale.iter().map(|(id, line, why)| format!("{{\"id\":{},\"line\":{line},\"reason\":{}}}", quoted(id), quoted(why))).collect()),
        audit.build_seconds + audit.run_seconds,
    )
}
