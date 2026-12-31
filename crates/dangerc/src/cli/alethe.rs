//! Boolean Alethe replay. Each bit represents one valuation of the declared
//! constants. Prove each sequent by inclusion, without calling the producing solver.
mod rust;
use std::collections::{BTreeMap, BTreeSet};
use std::ffi::OsString;
use std::io::Write;
use std::path::Path;
use std::process::{Command, ExitCode, Stdio};

use super::receipt::{self, AnttAudit, ClaimSummary, ReceiptInput};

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
    if !text.is_ascii() || text.len() > 1_048_576 {
        return Err("expected at most 1 MiB of ASCII".into());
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

pub(super) struct Obligation {
    name: Option<String>,
    query: String,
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

// Each top-level list is an independent Alethe refutation. Never share
// premises or valuations between functions, even for identical signatures.
pub(super) fn replay(queries: &[Obligation], proof: &str) -> Result<(), String> {
    let parsed = parse(proof)?;
    if queries.is_empty() || parsed.len() != queries.len() {
        return Err(format!(
            "expected {} Alethe proofs, got {}",
            queries.len(),
            parsed.len()
        ));
    }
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
    Ok(())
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
        .map_err(|e| e.to_string())?;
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
        "usage: danger certificate FILE.smt2|FILE.rs [--export CVC5] [--receipt FILE]";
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
    let queries = obligations(input, &text)?;
    let proof = match solver {
        Some(exe) => {
            let mut bundle = String::new();
            for obligation in &queries {
                let part = export(exe, &obligation.query)?;
                replay(std::slice::from_ref(obligation), &part)?;
                bundle.push_str(&part);
                bundle.push('\n');
                if bundle.len() > 1_048_576 {
                    return Err("certificate exceeds 1 MiB".into());
                }
            }
            bundle
        }
        None => std::fs::read_to_string(&path).map_err(|e| format!("{}: {e}", path.display()))?,
    };
    replay(&queries, &proof)?;
    if solver.is_some() {
        std::fs::write(&path, &proof).map_err(|e| e.to_string())?;
    }
    if let Some(out) = receipt {
        let scope = if input.extension().is_some_and(|e| e == "rs") {
            "Boolean Rust postcondition"
        } else {
            "Boolean QF_UF"
        }
        .to_owned();
        receipt::write_certificate(
            out,
            &ReceiptInput {
                command: "certificate".into(),
                input_path: input.into(),
                second_solver: None,
                antt_audit: AnttAudit::default(),
                claims: claims(&queries, &scope),
                settled: queries.len(),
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
    println!("verified Boolean Alethe refutation of {}", input.display());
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
}
