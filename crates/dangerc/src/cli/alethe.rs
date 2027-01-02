//! Boolean Alethe and RUP certificate replay.
//!
//! For Boolean Alethe, each bit represents one valuation of the declared
//! constants and each sequent is proved by inclusion without calling the
//! producing solver. For `(danger-rup-v1 ...)`, the SMT-LIB2 query is
//! deterministically bit-blasted with zero SAT search and checked strictly by
//! Reverse Unit Propagation (RUP).
mod rust;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::io::Write;
use std::path::Path;
use std::process::{Command, ExitCode, Stdio};

use super::receipt::{self, AnttAudit, ClaimSummary, ReceiptInput};
use crate::formal::control::contracts;
use crate::formal::control::solver::{own, z3_dg};

const MAX_CERT_BYTES: usize = 8 * 1_048_576;
pub(super) const ALETHE_CHECKER: &str = "danger Boolean Alethe checker";
pub(super) const RUP_CHECKER: &str = "danger RUP certificate checker";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum Format {
    Alethe,
    Rup,
}

pub(crate) struct Verified {
    pub obligations: Vec<Obligation>,
    pub format: Format,
    pub scope: &'static str,
    pub checker: &'static str,
}

#[derive(Debug, PartialEq, Eq)]
enum Expr<'a> {
    Atom(&'a str),
    List(Vec<Self>),
}

impl<'a> Expr<'a> {
    fn atom(&self) -> Result<&'a str, String> {
        match self {
            Self::Atom(a) => Ok(a),
            _ => Err("expected an atom".into()),
        }
    }

    fn list(&self) -> Result<&[Self], String> {
        match self {
            Self::List(items) => Ok(items),
            _ => Err("expected a list".into()),
        }
    }
}

fn parse(text: &str) -> Result<Vec<Expr<'_>>, String> {
    if !text.is_ascii() || text.len() > MAX_CERT_BYTES {
        return Err("expected at most 8 MiB of ASCII".into());
    }
    let mut stack = vec![Vec::new()];
    for line in text.lines() {
        let mut rest = line.split(';').next().unwrap();
        while !rest.trim_start().is_empty() {
            rest = rest.trim_start();
            let value = match rest.as_bytes()[0] {
                b'(' if stack.len() < 64 => {
                    stack.push(Vec::new());
                    rest = &rest[1..];
                    continue;
                }
                b')' if stack.len() > 1 => {
                    rest = &rest[1..];
                    Expr::List(stack.pop().unwrap())
                }
                b'(' | b')' => return Err("unbalanced or deeply nested expression".into()),
                _ => {
                    let len = rest
                        .find(|c: char| c.is_ascii_whitespace() || matches!(c, '(' | ')'))
                        .unwrap_or(rest.len());
                    let (word, tail) = rest.split_at(len);
                    rest = tail;
                    Expr::Atom(word)
                }
            };
            stack.last_mut().unwrap().push(value);
        }
    }
    if stack.len() != 1 {
        return Err("unclosed expression".into());
    }
    Ok(stack.pop().unwrap())
}

#[derive(Default)]
struct Query<'a> {
    vars: BTreeMap<&'a str, u64>,
    asserted: BTreeSet<u64>,
}

impl<'a> Query<'a> {
    fn formula(&self, expr: &Expr<'_>) -> Result<u64, String> {
        use Expr::*;
        match expr {
            Atom("true") => Ok(u64::MAX),
            Atom("false") => Ok(0),
            Atom(word) => self
                .vars
                .get(word)
                .copied()
                .ok_or_else(|| format!("unknown Boolean {word}")),
            List(items) => match items.as_slice() {
                [Atom("not"), a] => Ok(!self.formula(a)?),
                [Atom("=>"), a, b] => Ok(!self.formula(a)? | self.formula(b)?),
                [Atom("="), a, b] => Ok(!(self.formula(a)? ^ self.formula(b)?)),
                [Atom("or"), args @ ..] if args.len() >= 2 => {
                    args.iter().try_fold(0, |m, t| Ok(m | self.formula(t)?))
                }
                [Atom("and"), args @ ..] if args.len() >= 2 => args
                    .iter()
                    .try_fold(u64::MAX, |m, t| Ok(m & self.formula(t)?)),
                _ => Err("unsupported Boolean expression".into()),
            },
        }
    }

    fn read(text: &'a str) -> Result<Self, String> {
        use Expr::*;
        let mut q = Self::default();
        let commands = parse(text)?;
        let Some((last, body)) = commands.split_last() else {
            return Err("empty query".into());
        };
        if last.list()? != [Atom("check-sat")] {
            return Err("expected final (check-sat)".into());
        }
        for (i, command) in body.iter().enumerate() {
            match command.list()? {
                [Atom("set-logic"), Atom("QF_UF")] if i == 0 => {}
                [Atom("declare-const"), Atom(name), Atom("Bool")] => {
                    if q.vars.len() == 6
                        || !name.starts_with(|c: char| c.is_ascii_alphabetic())
                        || !name.chars().all(|c| c.is_ascii_alphanumeric() || c == '_')
                        || matches!(
                            *name,
                            "true"
                                | "false"
                                | "or"
                                | "and"
                                | "not"
                                | "Bool"
                                | "let"
                                | "as"
                                | "exists"
                                | "forall"
                                | "match"
                                | "par"
                        )
                        || q.vars.contains_key(name)
                    {
                        return Err("expected up to six distinct Boolean identifiers".into());
                    }
                    let mask = (0..64)
                        .filter(|v| v & (1 << q.vars.len()) != 0)
                        .fold(0, |m, v| m | (1u64 << v));
                    q.vars.insert(name, mask);
                }
                [Atom("assert"), term] => {
                    q.asserted.insert(q.formula(term)?);
                }
                _ => {
                    return Err(
                        "only Boolean QF_UF declarations and assertions are supported".into(),
                    )
                }
            }
        }
        Ok(q)
    }

    fn check(&self, lines: &[Expr<'_>], expected: Option<&Expr<'_>>) -> Result<(), String> {
        use Expr::*;
        let mut known = BTreeMap::new();
        let mut empty = false;
        for line in lines {
            if empty {
                return Err("extra material after the empty clause".into());
            }
            let (name, mask) = match line.list()? {
                [Atom("assume"), Atom(id), formula] => {
                    if expected.is_some_and(|term| term != formula) {
                        return Err(format!(
                            "assumption {id} does not match this Rust postcondition"
                        ));
                    }
                    let mask = self.formula(formula)?;
                    if !self.asserted.contains(&mask) {
                        return Err(format!("unjustified assumption {id}"));
                    }
                    (*id, mask)
                }
                [Atom("step"), Atom(id), List(clause), Atom(":rule"), Atom(rule), tail @ ..] => {
                    let [Atom("cl"), terms @ ..] = clause.as_slice() else {
                        return Err("expected a clause".into());
                    };
                    let premises = match (*rule, tail) {
                        (
                            "resolution" | "implies" | "and" | "or" | "reordering" | "contraction"
                            | "not_equiv1" | "not_equiv2" | "not_implies1" | "not_implies2",
                            [Atom(":premises"), List(ps)],
                        ) if !ps.is_empty() => ps.as_slice(),
                        (
                            "false" | "true" | "or_pos" | "and_neg" | "implies_pos" | "not_not",
                            [],
                        ) => &[],
                        ("and_pos" | "or_neg", [Atom(":args"), List(args)]) if matches!(args.as_slice(), [Atom(i)] if i.parse::<usize>().is_ok()) => {
                            &[]
                        }
                        ("and", [Atom(":premises"), List(ps), Atom(":args"), List(args)])
                            if ps.len() == 1
                                && matches!(args.as_slice(), [Atom(i)] if i.parse::<usize>().is_ok()) =>
                        {
                            ps.as_slice()
                        }
                        _ => return Err(format!("unsupported Alethe inference {rule}")),
                    };
                    let mut hypothesis = u64::MAX;
                    for p in premises {
                        hypothesis &= *known
                            .get(p.atom()?)
                            .ok_or_else(|| format!("unknown premise at {id}"))?;
                    }
                    let mut conclusion = 0;
                    for t in terms {
                        conclusion |= self.formula(t)?;
                    }
                    if hypothesis & !conclusion != 0 {
                        return Err(format!("invalid inference at {id}"));
                    }
                    empty = terms.is_empty();
                    (*id, conclusion)
                }
                _ => return Err("unsupported Alethe proof line".into()),
            };
            if known.insert(name, mask).is_some() {
                return Err(format!("duplicate proof identifier {name}"));
            }
        }
        if !empty {
            return Err("missing final empty clause".into());
        }
        Ok(())
    }
}

pub(crate) struct Obligation {
    name: Option<String>,
    query: String,
}

fn is_rup_entry(expr: &Expr<'_>) -> bool {
    matches!(
        expr,
        Expr::List(items) if matches!(items.first(), Some(Expr::Atom("danger-rup-v1" | "danger-rup-z3dg-v1")))
    )
}

fn detect_format(parsed: &[Expr<'_>]) -> Result<Format, String> {
    if parsed.is_empty() {
        return Err("empty certificate".into());
    }
    let rup_count = parsed.iter().filter(|e| is_rup_entry(e)).count();
    if rup_count == parsed.len() {
        Ok(Format::Rup)
    } else if rup_count == 0 {
        Ok(Format::Alethe)
    } else {
        Err("certificate mixes Boolean Alethe and RUP entries".into())
    }
}

pub(super) fn checker_name(proof: &str) -> &'static str {
    match parse(proof).and_then(|p| detect_format(&p)) {
        Ok(Format::Rup) => RUP_CHECKER,
        _ => ALETHE_CHECKER,
    }
}

fn is_sha256_hex(s: &str) -> bool {
    s.len() == 64 && s.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

fn sha256_u32_slice(words: &[u32]) -> String {
    let mut bytes = Vec::with_capacity(words.len() * 4);
    for &w in words {
        bytes.extend_from_slice(&w.to_le_bytes());
    }
    super::toolchain::sha256_bytes(&bytes)
}

fn replay_rup_entry(obligation: &Obligation, expr: &Expr<'_>) -> Result<(), String> {
    use Expr::*;
    let items = expr.list()?;
    let (is_z3dg, rest) = match items {
        [Atom("danger-rup-v1"), rest @ ..] => (false, rest),
        [Atom("danger-rup-z3dg-v1"), rest @ ..] => (true, rest),
        _ => return Err("expected danger-rup-v1 or danger-rup-z3dg-v1 certificate entry".into()),
    };
    let (ob_label, rest) = match rest {
        [Atom(":obligation"), Atom(label), tail @ ..] => (Some(*label), tail),
        _ => (None, rest),
    };
    let [
        Atom(":query-sha256"), Atom(qsha),
        Atom(":vars"), Atom(vars_str),
        Atom(":orig-sha256"), Atom(osha),
        Atom(":proof"), List(clause_exprs),
    ] = rest else {
        return Err("malformed or unsupported danger-rup-v1 fields".into());
    };
    if !is_sha256_hex(qsha) || !is_sha256_hex(osha) {
        return Err("RUP certificate digest must be lowercase SHA-256 hex".into());
    }
    let vars = vars_str
        .parse::<usize>()
        .map_err(|_| format!("invalid RUP variable count `{vars_str}`"))?;
    let mut clauses = Vec::with_capacity(clause_exprs.len());
    for clause in clause_exprs {
        let mut lits = Vec::new();
        for lit in clause.list()? {
            let s = lit.atom()?;
            if s.is_empty() || !s.bytes().all(|b| b.is_ascii_digit()) {
                return Err(format!("invalid RUP literal `{s}`"));
            }
            let l = s
                .parse::<u32>()
                .map_err(|_| format!("RUP literal `{s}` out of u32 range"))?;
            lits.push(l);
        }
        clauses.push(lits);
    }
    if is_z3dg {
        if ob_label != obligation.name.as_deref() {
            return Err(format!(
                "RUP obligation mismatch: expected {:?}, got {ob_label:?}",
                obligation.name.as_deref()
            ));
        }
        let expected_qsha = super::toolchain::sha256_bytes(obligation.query.as_bytes());
        if *qsha != expected_qsha {
            return Err("RUP query SHA-256 mismatch".into());
        }
        let orig = z3_dg::solver::replay_rup_z3dg(&obligation.query, vars, &clauses).map_err(|e| {
            match &obligation.name {
                Some(name) => format!("{name}: {e}"),
                None => e,
            }
        })?;
        let expected_osha = sha256_u32_slice(&orig);
        if *osha != expected_osha {
            return Err("RUP CNF orig SHA-256 mismatch".into());
        }
        return Ok(());
    }
    own::replay_rup_parts(
        obligation.name.as_deref(),
        &obligation.query,
        ob_label,
        qsha,
        vars,
        osha,
        &clauses,
    )
    .map_err(|e| match &obligation.name {
        Some(name) => format!("{name}: {e}"),
        None => e,
    })
}

fn rup_obligations(path: &Path, text: &str) -> Result<Vec<Obligation>, String> {
    match path.extension().and_then(|e| e.to_str()) {
        Some("rs") => Ok(contracts::obligations(text)?
            .into_iter()
            .map(|o| Obligation {
                name: Some(o.name),
                query: o.smt2,
            })
            .collect()),
        Some("smt2") => Ok(vec![Obligation {
            name: None,
            query: text.to_owned(),
        }]),
        _ => Err("expected a .rs or .smt2 certificate input".into()),
    }
}

pub(super) fn obligations(path: &Path, text: &str) -> Result<Vec<Obligation>, String> {
    match path.extension().and_then(|e| e.to_str()) {
        Some("rs") => rust::queries(text),
        Some("smt2") => Ok(vec![Obligation {
            name: None,
            query: text.to_owned(),
        }]),
        _ => Err("expected a .rs or .smt2 certificate input".into()),
    }
}

fn replay_parsed(queries: &[Obligation], parsed: &[Expr<'_>], format: Format) -> Result<(), String> {
    if queries.is_empty() || parsed.len() != queries.len() {
        return Err(format!(
            "expected {} {} proofs, got {}",
            queries.len(),
            if format == Format::Rup { "RUP" } else { "Alethe" },
            parsed.len()
        ));
    }
    match format {
        Format::Rup => {
            for (obligation, entry) in queries.iter().zip(parsed) {
                replay_rup_entry(obligation, entry)?;
            }
        }
        Format::Alethe => {
            for (obligation, lines) in queries.iter().zip(parsed) {
                let query = Query::read(&obligation.query)?;
                if let Some(name) = &obligation.name {
                    // Match the regenerated assertion structurally as well as semantically.
                    // Otherwise every proved postcondition has the same truth table.
                    let commands = parse(&obligation.query)?;
                    let [.., Expr::List(assertion), _] = commands.as_slice() else {
                        return Err("missing generated assertion".into());
                    };
                    let [Expr::Atom("assert"), term] = assertion.as_slice() else {
                        return Err("expected generated assertion".into());
                    };
                    query
                        .check(lines.list()?, Some(term))
                        .map_err(|e| format!("{name}: {e}"))?;
                } else {
                    query.check(lines.list()?, None)?;
                }
            }
        }
    }
    Ok(())
}

// Each top-level list is an independent refutation. Never share
// premises or valuations between functions or obligations, even for identical signatures.
pub(super) fn replay(queries: &[Obligation], proof: &str) -> Result<(), String> {
    let parsed = parse(proof)?;
    let format = detect_format(&parsed)?;
    replay_parsed(queries, &parsed, format)
}

pub(crate) fn verify_source(path: &Path, text: &str, proof: &str) -> Result<Verified, String> {
    let parsed = parse(proof)?;
    let format = detect_format(&parsed)?;
    let is_rs = path.extension().and_then(|e| e.to_str()) == Some("rs");
    let (obligations, scope, checker) = match (is_rs, format) {
        (true, Format::Alethe) => (rust::queries(text)?, "Boolean Rust postcondition", ALETHE_CHECKER),
        (false, Format::Alethe) => (obligations(path, text)?, "Boolean QF_UF", ALETHE_CHECKER),
        (true, Format::Rup) => (rup_obligations(path, text)?, "QF_ABV Rust contract", RUP_CHECKER),
        (false, Format::Rup) => (rup_obligations(path, text)?, "QF_ABV SMT", RUP_CHECKER),
    };
    replay_parsed(&obligations, &parsed, format)?;
    Ok(Verified {
        obligations,
        format,
        scope,
        checker,
    })
}

pub(crate) fn export_rup_bundle(path: &Path, text: &str) -> Result<(Vec<Obligation>, String), String> {
    let queries = rup_obligations(path, text)?;
    let mut bundle = String::new();
    for obligation in &queries {
        let part = own::export_rup(obligation.name.as_deref(), &obligation.query)
            .map_err(|e| match &obligation.name {
                Some(name) => format!("{name}: {e}"),
                None => e,
            })?;
        replay(std::slice::from_ref(obligation), &part)?;
        bundle.push_str(&part);
        bundle.push('\n');
        if bundle.len() > MAX_CERT_BYTES {
            return Err("certificate exceeds 8 MiB".into());
        }
    }
    replay(&queries, &bundle)?;
    Ok((queries, bundle))
}

pub(crate) fn export_rup_z3dg_bundle(path: &Path, text: &str) -> Result<(Vec<Obligation>, String), String> {
    let queries = rup_obligations(path, text)?;
    let mut bundle = String::new();
    for obligation in &queries {
        let (vars, orig, proof) = z3_dg::solver::export_rup_raw(&obligation.query).map_err(|e| {
            match &obligation.name {
                Some(name) => format!("{name}: {e}"),
                None => e,
            }
        })?;
        let qsha = super::toolchain::sha256_bytes(obligation.query.as_bytes());
        let osha = sha256_u32_slice(&orig);
        let part = z3_dg::solver::format_rup_z3dg_v1(obligation.name.as_deref(), &qsha, vars, &osha, &proof);
        replay(std::slice::from_ref(obligation), &part)?;
        bundle.push_str(&part);
        bundle.push('\n');
        if bundle.len() > MAX_CERT_BYTES {
            return Err("certificate exceeds 8 MiB".into());
        }
    }
    replay(&queries, &bundle)?;
    Ok((queries, bundle))
}

pub(super) fn claims(queries: &[Obligation], scope: &str) -> Vec<ClaimSummary> {
    queries
        .iter()
        .map(|o| ClaimSummary {
            id: if queries.len() == 1 {
                "unsat".into()
            } else {
                o.name.clone().unwrap_or_default()
            },
            kind: "alethe".into(),
            status: "proved".into(),
            scope: scope.into(),
        })
        .collect()
}

fn export(cvc5: &OsString, text: &str) -> Result<String, String> {
    Query::read(text)?;
    let mut child = Command::new(cvc5)
        .args([
            "--lang=smt2",
            "--produce-proofs",
            "--proof-format-mode=alethe",
            "--dag-thresh=0",
            "--tlimit=10000",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .map_err(|e| format!("--export {}: cannot run it: {e}", cvc5.display()))?;
    let mut stdin = child.stdin.take().unwrap();
    let result = writeln!(stdin, "{text}\n(get-proof)");
    drop(stdin);
    let out = child.wait_with_output().map_err(|e| e.to_string())?;
    result.map_err(|e| e.to_string())?;
    let proof = String::from_utf8(out.stdout).map_err(|e| e.to_string())?;
    if !out.status.success() {
        return Err(format!("cvc5 could not certify this query: {proof}"));
    }
    proof
        .strip_prefix("unsat\n")
        .map(str::to_owned)
        .ok_or_else(|| "expected unsat and an Alethe proof".into())
}

pub(super) fn run(args: &[OsString]) -> Result<ExitCode, String> {
    const USAGE: &str =
        "usage: danger certificate FILE.smt2|FILE.rs [--export own|z3-dg|CVC5] [--receipt FILE]";
    let (file, mut args) = args.split_first().ok_or(USAGE)?;
    let input = Path::new(file);
    let path = input.with_added_extension("alethe");
    let (mut solver, mut receipt) = (None, None);
    while let [key, value, rest @ ..] = args {
        match key.to_str() {
            Some("--export") if solver.is_none() => solver = Some(value),
            Some("--receipt") if receipt.is_none() => receipt = Some(Path::new(value)),
            _ => return Err(USAGE.into()),
        }
        args = rest;
    }
    if !args.is_empty() || receipt.is_some_and(|r| r == input || r == path) {
        return Err(USAGE.into());
    }
    let text = std::fs::read_to_string(input).map_err(|e| format!("{}: {e}", input.display()))?;
    let (proof, checked) = match solver {
        Some(exe) if exe == "own" => {
            let (_obligations, bundle) = export_rup_bundle(input, &text)?;
            let checked = verify_source(input, &text, &bundle)?;
            (bundle, checked)
        }
        Some(exe) if exe == "z3-dg" => {
            let (_obligations, bundle) = export_rup_z3dg_bundle(input, &text)?;
            let checked = verify_source(input, &text, &bundle)?;
            (bundle, checked)
        }
        Some(exe) => {
            let queries = obligations(input, &text)?;
            let mut bundle = String::new();
            for obligation in &queries {
                let part = export(exe, &obligation.query)?;
                replay(std::slice::from_ref(obligation), &part)?;
                bundle.push_str(&part);
                bundle.push('\n');
                if bundle.len() > MAX_CERT_BYTES {
                    return Err("certificate exceeds 8 MiB".into());
                }
            }
            let checked = verify_source(input, &text, &bundle)?;
            (bundle, checked)
        }
        None => {
            let proof = std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?;
            let checked = verify_source(input, &text, &proof)?;
            (proof, checked)
        }
    };
    if solver.is_some() {
        std::fs::write(&path, &proof).map_err(|e| e.to_string())?;
    }
    if let Some(out) = receipt {
        let scope = checked.scope.to_owned();
        receipt::write_certificate(
            out,
            &ReceiptInput {
                command: "certificate".into(),
                input_path: input.into(),
                second_solver: None,
                antt_audit: AnttAudit::default(),
                claims: claims(&checked.obligations, &scope),
                settled: checked.obligations.len(),
                open: 0,
                broken: 0,
                scope,
                exit_code: 0,
                arm64_validate_digest: None,
                relink_deterministic: None,
                limits: Vec::new(),
            },
            &proof,
        )?;
    }
    match checked.format {
        Format::Alethe => println!("verified Boolean Alethe refutation of {}", input.display()),
        Format::Rup => println!(
            "verified RUP certificate ({} obligations) of {}",
            checked.obligations.len(),
            input.display()
        ),
    }
    Ok(ExitCode::SUCCESS)
}

#[cfg(test)]
mod tests {
    use super::*;
    fn verify(query: &str, proof: &str) -> Result<(), String> {
        replay(&obligations(Path::new("query.smt2"), query)?, proof)
    }
    const QUERY: &str = "(set-logic QF_UF) (declare-const p Bool) (declare-const q Bool)
        (assert (or p q)) (assert (not p)) (assert (not q)) (check-sat)";
    const PROOF: &str = "(
        (assume a0 (or p q)) (assume a1 (not p)) (assume a2 (not q))
        (step t0 (cl (not (or p q)) p q) :rule or_pos)
        (step t1 (cl (not (or p q))) :rule resolution :premises (t0 a1 a2))
        (step t2 (cl) :rule resolution :premises (a0 t1)))";
    #[test]
    fn checks_each_step_and_matches_the_problem() {
        verify(QUERY, PROOF).unwrap();
        for bad in [
            PROOF.replace("t0 a1 a2", "t0 a1"),
            PROOF.replace("or_pos", "hole"),
            PROOF.replace("a0 t1", "a0 t2"),
            PROOF.replace("t2", "t1"),
            PROOF.replace("(cl)", "(cl false)"),
        ] {
            assert!(verify(QUERY, &bad).is_err(), "{bad}");
        }
        assert!(verify(&QUERY.replace("(assert (not q))", ""), PROOF).is_err());
        assert!(verify(&format!("{QUERY} (reset)"), PROOF).is_err());
        assert!(verify(QUERY, &"(".repeat(1024)).is_err());
    }
    #[test]
    fn replay_from_a_receipt_and_lock_rejects_tampering() {
        let dir = std::env::temp_dir().join(format!("danger-alethe-{}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        let input = dir.join("test.smt2");
        let proof = input.with_extension("smt2.alethe");
        let out = dir.join("receipt.json");
        std::fs::write(&input, QUERY).unwrap();
        std::fs::write(&proof, PROOF).unwrap();
        let _ = run(&[input.clone().into(), "--receipt".into(), out.clone().into()]).unwrap();
        assert_eq!(
            super::super::lockfile::scan_workspace(&dir)
                .unwrap()
                .entries
                .len(),
            1
        );
        std::fs::write(&proof, PROOF.replace("t0 a1 a2", "t0 a2")).unwrap();
        assert!(super::super::lockfile::scan_workspace(&dir).is_err());
        receipt::verify_receipt(&out, None).unwrap();
        std::fs::write(&input, QUERY.replace("(assert (not p))", "")).unwrap();
        assert!(receipt::verify_receipt(&out, None).is_err());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn rup_export_replay_receipt_and_lock_reject_tampering() {
        let dir = std::env::temp_dir().join(format!("danger-alethe-rup-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir(&dir).unwrap();

        let smt = dir.join("bv.smt2");
        let smt_src = "(set-logic QF_ABV)\n(declare-const a (_ BitVec 32))\n(declare-const b (_ BitVec 32))\n(declare-const m (Array (_ BitVec 64) (_ BitVec 8)))\n(declare-const i (_ BitVec 64))\n(assert (not (and (= (bvxor (bvxor a b) b) a) (= (select (store m i #x2a) i) #x2a))))\n(check-sat)\n";
        std::fs::write(&smt, smt_src).unwrap();
        let receipt_path = dir.join("bv.receipt.json");
        assert_eq!(
            run(&[
                smt.clone().into(),
                "--export".into(),
                "own".into(),
                "--receipt".into(),
                receipt_path.clone().into(),
            ])
            .unwrap(),
            ExitCode::SUCCESS
        );
        receipt::verify_receipt(&receipt_path, None).unwrap();
        let smt_cert = std::fs::read_to_string(smt.with_added_extension("alethe")).unwrap();
        let checked = verify_source(&smt, smt_src, &smt_cert).unwrap();
        assert_eq!(checked.format, Format::Rup);
        assert_eq!(checked.checker, RUP_CHECKER);
        assert_eq!(checked.scope, "QF_ABV SMT");
        assert!(verify_source(&smt, smt_src, &smt_cert.replace(":proof (", ":rule hole :proof (")).is_err());
        assert!(verify_source(&smt, smt_src, &format!("{smt_cert}{PROOF}")).is_err());
        assert!(verify_source(&smt, smt_src, &smt_cert.replace(":vars ", ":vars 999 ")).is_err());

        let rs = dir.join("contract.rs");
        let rs_src = "#[requires(x < 200)] #[ensures(|r| r == x + 1)] pub fn inc(x: u8) -> u8 { x + 1 }\n";
        std::fs::write(&rs, rs_src).unwrap();
        let rs_receipt = dir.join("contract.receipt.json");
        assert_eq!(
            run(&[
                rs.clone().into(),
                "--export".into(),
                "own".into(),
                "--receipt".into(),
                rs_receipt.clone().into(),
            ])
            .unwrap(),
            ExitCode::SUCCESS
        );
        receipt::verify_receipt(&rs_receipt, None).unwrap();
        let lock = super::super::lockfile::scan_workspace(&dir).unwrap();
        assert_eq!(lock.entries.len(), 2);
        assert!(lock.entries.iter().all(|e| e.solver == RUP_CHECKER));

        std::fs::write(&rs, rs_src.replace("x + 1", "x + 2")).unwrap();
        assert!(receipt::verify_receipt(&rs_receipt, None).is_err());
        assert!(super::super::lockfile::scan_workspace(&dir).is_err());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn z3dg_rup_export_replay_receipt_and_lock_reject_tampering() {
        let dir = std::env::temp_dir().join(format!("danger-alethe-z3dg-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir(&dir).unwrap();

        let smt = dir.join("bv_dg.smt2");
        let smt_src = "(set-logic QF_ABV)\n(declare-const a (_ BitVec 32))\n(declare-const b (_ BitVec 32))\n(declare-const m (Array (_ BitVec 64) (_ BitVec 8)))\n(declare-const i (_ BitVec 64))\n(assert (not (and (= (bvxor (bvxor a b) b) a) (= (select (store m i #x2a) i) #x2a))))\n(check-sat)\n";
        std::fs::write(&smt, smt_src).unwrap();
        let receipt_path = dir.join("bv_dg.receipt.json");
        assert_eq!(
            run(&[
                smt.clone().into(),
                "--export".into(),
                "z3-dg".into(),
                "--receipt".into(),
                receipt_path.clone().into(),
            ])
            .unwrap(),
            ExitCode::SUCCESS
        );
        receipt::verify_receipt(&receipt_path, None).unwrap();
        let smt_cert = std::fs::read_to_string(smt.with_added_extension("alethe")).unwrap();
        assert!(smt_cert.starts_with("(danger-rup-z3dg-v1 "));
        let checked = verify_source(&smt, smt_src, &smt_cert).unwrap();
        assert_eq!(checked.format, Format::Rup);
        assert_eq!(checked.checker, RUP_CHECKER);
        assert!(verify_source(&smt, smt_src, &smt_cert.replace(":vars ", ":vars 999 ")).is_err());

        let rs = dir.join("contract_dg.rs");
        let rs_src = "#[requires(x < 200)] #[ensures(|r| r == x + 1)] pub fn inc(x: u8) -> u8 { x + 1 }\n";
        std::fs::write(&rs, rs_src).unwrap();
        let rs_receipt = dir.join("contract_dg.receipt.json");
        assert_eq!(
            run(&[
                rs.clone().into(),
                "--export".into(),
                "z3-dg".into(),
                "--receipt".into(),
                rs_receipt.clone().into(),
            ])
            .unwrap(),
            ExitCode::SUCCESS
        );
        receipt::verify_receipt(&rs_receipt, None).unwrap();
        let lock = super::super::lockfile::scan_workspace(&dir).unwrap();
        assert_eq!(lock.entries.len(), 2);
        assert!(lock.entries.iter().all(|e| e.solver == RUP_CHECKER));

        std::fs::write(&rs, rs_src.replace("x + 1", "x + 2")).unwrap();
        assert!(receipt::verify_receipt(&rs_receipt, None).is_err());
        std::fs::remove_dir_all(dir).unwrap();
    }
}
