//! Symbolic verification of parametric effect plans over exact integers (`Int`)
//! without materializing any DAG.
use super::arithmetic::Expr;
use super::parse::{Claim, Module, Plan, Selection};
use crate::cli::quoted as q;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader, Write};
use std::process::{Child, ChildStdin, ChildStdout, Stdio};

const RLIMIT: u64 = 5_000_000;
const SENTINEL: &str = "__danger_plan_end__";

enum Verdict {
    Unsat,
    Sat,
    Unknown(String),
}

struct Z3 {
    child: Child,
    stdin: ChildStdin,
    stdout: BufReader<ChildStdout>,
}

impl Z3 {
    fn start() -> Result<Self, String> {
        let mut child = crate::formal::z3::command()
            .arg("-in")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("cannot start Z3 for plan proof: {e}"))?;
        let stdin = child.stdin.take().ok_or("missing Z3 stdin")?;
        let stdout = BufReader::new(child.stdout.take().ok_or("missing Z3 stdout")?);
        let mut solver = Self {
            child,
            stdin,
            stdout,
        };
        solver.send("(set-option :produce-models true)")?;
        solver.send(&format!("(set-option :rlimit {RLIMIT})"))?;
        Ok(solver)
    }

    fn send(&mut self, line: &str) -> Result<(), String> {
        writeln!(self.stdin, "{line}").map_err(|e| format!("Z3 write failed: {e}"))?;
        self.stdin
            .flush()
            .map_err(|e| format!("Z3 flush failed: {e}"))
    }

    fn ask(&mut self, cmd: &str) -> Result<String, String> {
        writeln!(self.stdin, "{cmd}").map_err(|e| format!("Z3 write failed: {e}"))?;
        writeln!(self.stdin, "(echo \"{SENTINEL}\")")
            .map_err(|e| format!("Z3 write failed: {e}"))?;
        self.stdin
            .flush()
            .map_err(|e| format!("Z3 flush failed: {e}"))?;
        let mut out = String::new();
        let mut line = String::new();
        loop {
            line.clear();
            let n = self
                .stdout
                .read_line(&mut line)
                .map_err(|e| format!("Z3 read failed: {e}"))?;
            if n == 0 {
                return Err("Z3 exited unexpectedly during plan proof".into());
            }
            if line.trim() == SENTINEL {
                return Ok(out);
            }
            out.push_str(&line);
        }
    }

    fn check_sat(&mut self) -> Result<Verdict, String> {
        let out = self.ask("(check-sat)")?;
        let last = out.lines().rev().map(str::trim).find(|l| !l.is_empty());
        match last {
            Some("unsat") => Ok(Verdict::Unsat),
            Some("sat") => Ok(Verdict::Sat),
            Some("unknown") => Ok(Verdict::Unknown("solver returned unknown".into())),
            Some(other) => Ok(Verdict::Unknown(format!("unexpected Z3 answer: {other}"))),
            None => Err("empty Z3 response".into()),
        }
    }

    fn model_values(&mut self, params: &[(String, bool)]) -> Result<BTreeMap<String, u64>, String> {
        if params.is_empty() {
            return Ok(BTreeMap::new());
        }
        let vars: Vec<String> = params.iter().map(|(n, _)| format!("p_{n}")).collect();
        let out = self.ask(&format!("(get-value ({}))", vars.join(" ")))?;
        let tokens = tokenize_sexp(&out);
        let mut map = BTreeMap::new();
        let mut i = 0;
        while i + 2 < tokens.len() {
            if tokens[i] == "(" && tokens[i + 1].starts_with("p_") {
                let raw_name = &tokens[i + 1][2..];
                if let Some(name) = params.iter().find(|(n, _)| n == raw_name).map(|(n, _)| n) {
                    if let Ok(val) = tokens[i + 2].parse::<u64>() {
                        map.insert(name.clone(), val);
                    }
                }
            }
            i += 1;
        }
        Ok(map)
    }

    fn witness(&mut self, params: &[(String, bool)], prefer: Option<&str>) -> Result<BTreeMap<String, u64>, String> {
        if params.is_empty() {
            return Ok(BTreeMap::new());
        }
        let mut pushed_prefer = false;
        if let Some(extra) = prefer {
            self.send("(push 1)")?;
            self.send(&format!("(assert {extra})"))?;
            if matches!(self.check_sat()?, Verdict::Sat) {
                pushed_prefer = true;
            } else {
                self.send("(pop 1)")?;
                let _ = self.check_sat()?;
            }
        }
        let mut best = self.model_values(params)?;
        if best.len() < params.len() {
            let small: String = params
                .iter()
                .map(|(n, _)| format!("(<= p_{n} 32)"))
                .collect::<Vec<_>>()
                .join(" ");
            self.send("(push 1)")?;
            self.send(&format!("(assert (and {small}))"))?;
            if matches!(self.check_sat()?, Verdict::Sat) {
                let candidate = self.model_values(params)?;
                if candidate.len() == params.len() {
                    best = candidate;
                }
            }
            self.send("(pop 1)")?;
        }
        let current_sum = params.iter().try_fold(0u128, |acc, (n, _)| {
            acc.checked_add(u128::from(*best.get(n)?))
        });
        if let Some(mut hi) = current_sum {
            let min_sum: u128 = params.iter().map(|(_, pos)| u128::from(*pos)).sum();
            let sum_terms: Vec<String> = params.iter().map(|(n, _)| format!("p_{n}")).collect();
            let sum_expr = smt_add(&sum_terms);
            let mut lo = min_sum;
            let mut exact = true;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                self.send("(push 1)")?;
                self.send(&format!("(assert (<= {sum_expr} {mid}))"))?;
                match self.check_sat()? {
                    Verdict::Sat => {
                        let candidate = self.model_values(params)?;
                        self.send("(pop 1)")?;
                        let cand_sum = params.iter().try_fold(0u128, |acc, (n, _)| {
                            acc.checked_add(u128::from(*candidate.get(n)?))
                        });
                        if let Some(s) = cand_sum {
                            best = candidate;
                            hi = s.min(mid);
                        } else {
                            exact = false;
                            break;
                        }
                    }
                    Verdict::Unsat => {
                        self.send("(pop 1)")?;
                        lo = mid + 1;
                    }
                    Verdict::Unknown(_) => {
                        self.send("(pop 1)")?;
                        exact = false;
                        break;
                    }
                }
            }
            if exact && params.len() > 1 {
                self.send("(push 1)")?;
                self.send(&format!("(assert (= {sum_expr} {hi}))"))?;
                for (name, pos) in &params[..params.len() - 1] {
                    let Some(&cur) = best.get(name) else {
                        break;
                    };
                    let mut p_lo = u64::from(*pos);
                    let mut p_hi = cur;
                    let mut param_exact = true;
                    while p_lo < p_hi {
                        let mid = p_lo + (p_hi - p_lo) / 2;
                        self.send("(push 1)")?;
                        self.send(&format!("(assert (<= p_{name} {mid}))"))?;
                        match self.check_sat()? {
                            Verdict::Sat => {
                                let candidate = self.model_values(params)?;
                                self.send("(pop 1)")?;
                                if let Some(&v) = candidate.get(name) {
                                    best = candidate;
                                    p_hi = v.min(mid);
                                } else {
                                    param_exact = false;
                                    break;
                                }
                            }
                            Verdict::Unsat => {
                                self.send("(pop 1)")?;
                                p_lo = mid + 1;
                            }
                            Verdict::Unknown(_) => {
                                self.send("(pop 1)")?;
                                param_exact = false;
                                break;
                            }
                        }
                    }
                    if !param_exact {
                        break;
                    }
                    self.send(&format!("(assert (= p_{name} {p_hi}))"))?;
                }
                self.send("(pop 1)")?;
            }
        }
        if pushed_prefer {
            self.send("(pop 1)")?;
        }
        Ok(best)
    }
}

impl Drop for Z3 {
    fn drop(&mut self) {
        let _ = writeln!(self.stdin, "(exit)");
        let _ = self.stdin.flush();
        if self.child.try_wait().ok().flatten().is_none() {
            let _ = self.child.kill();
        }
        let _ = self.child.wait();
    }
}

fn tokenize_sexp(text: &str) -> Vec<&str> {
    let mut out = Vec::new();
    let bytes = text.as_bytes();
    let mut i = 0;
    while i < bytes.len() {
        let b = bytes[i];
        if b.is_ascii_whitespace() {
            i += 1;
        } else if b == b'(' || b == b')' {
            out.push(&text[i..=i]);
            i += 1;
        } else {
            let start = i;
            while i < bytes.len() && !bytes[i].is_ascii_whitespace() && !matches!(bytes[i], b'(' | b')') {
                i += 1;
            }
            out.push(&text[start..i]);
        }
    }
    out
}

fn expr_smt(
    e: &Expr,
    known: &BTreeSet<&str>,
    conds: &mut Vec<String>,
) -> Result<String, String> {
    Ok(match e {
        Expr::Num(n) => n.to_string(),
        Expr::Name(name) => {
            if !known.contains(name.as_str()) {
                return Err(format!("unknown parameter `{name}`"));
            }
            format!("p_{name}")
        }
        Expr::Binary(op, a, b) => {
            let a = expr_smt(a, known, conds)?;
            let b = expr_smt(b, known, conds)?;
            match op.as_str() {
                "+" => format!("(+ {a} {b})"),
                "*" => format!("(* {a} {b})"),
                "-" => {
                    conds.push(format!("(>= {a} {b})"));
                    format!("(- {a} {b})")
                }
                "/" => {
                    conds.push(format!("(> {b} 0)"));
                    format!("(div {a} {b})")
                }
                "%" => {
                    conds.push(format!("(> {b} 0)"));
                    format!("(mod {a} {b})")
                }
                "ceil_div" => {
                    conds.push(format!("(> {b} 0)"));
                    format!("(div (+ {a} (- {b} 1)) {b})")
                }
                "min" => format!("(ite (<= {a} {b}) {a} {b})"),
                "max" => format!("(ite (>= {a} {b}) {a} {b})"),
                other => return Err(format!("unsupported operator `{other}` in plan proof")),
            }
        }
    })
}

fn smt_add(terms: &[String]) -> String {
    match terms {
        [] => "0".into(),
        [only] => only.clone(),
        many => format!("(+ {})", many.join(" ")),
    }
}

fn smt_max(terms: &[String]) -> String {
    let Some((first, rest)) = terms.split_first() else {
        return "0".into();
    };
    rest.iter()
        .fold(first.clone(), |acc, t| format!("(ite (>= {acc} {t}) {acc} {t})"))
}

fn format_env(map: &BTreeMap<String, u64>) -> String {
    format!(
        "{{{}}}",
        map.iter()
            .map(|(k, v)| format!("{}:{v}", q(k)))
            .collect::<Vec<_>>()
            .join(",")
    )
}

fn check_obligation(
    z3: &mut Z3,
    params: &[(String, bool)],
    violation: &str,
    msg: String,
    failures: &mut Vec<String>,
    counterexample: &mut Option<BTreeMap<String, u64>>,
    undecided: &mut bool,
) -> Result<(), String> {
    z3.send("(push 1)")?;
    z3.send(&format!("(assert {violation})"))?;
    let verdict = z3.check_sat()?;
    match verdict {
        Verdict::Unsat => {}
        Verdict::Sat => {
            if counterexample.is_none() {
                *counterexample = Some(z3.witness(params, None)?);
            }
            failures.push(msg);
        }
        Verdict::Unknown(why) => {
            *undecided = true;
            failures.push(format!("{msg} ({why})"));
        }
    }
    z3.send("(pop 1)")
}

fn prove_claim(claim_name: &str, claim: &Claim, plan: &Plan) -> Result<(String, &'static str), String> {
    let resources: BTreeSet<&str> = plan.effects.iter().map(|f| f.resource.as_str()).collect();
    if !resources.iter().copied().eq(claim.work.keys().map(String::as_str)) {
        return Err(format!(
            "{claim_name}: exact work required for precisely {resources:?}"
        ));
    }
    for r in claim.resource_depth.keys() {
        if !resources.contains(r.as_str()) {
            return Err(format!("{claim_name}: unknown depth resource `{r}`"));
        }
    }
    let known: BTreeSet<&str> = plan.params.iter().map(|(n, _)| n.as_str()).collect();
    let mut conds = Vec::new();
    let mut count_exprs = Vec::with_capacity(plan.effects.len());
    for f in &plan.effects {
        count_exprs.push(expr_smt(&f.count, &known, &mut conds)?);
    }
    let plan_width_expr = expr_smt(&plan.width, &known, &mut conds)?;
    let mut work_exprs = BTreeMap::new();
    for (r, e) in &claim.work {
        work_exprs.insert(r.as_str(), expr_smt(e, &known, &mut conds)?);
    }
    let depth_limit = expr_smt(&claim.depth, &known, &mut conds)?;
    let mut resource_depth_limits = BTreeMap::new();
    for (r, e) in &claim.resource_depth {
        resource_depth_limits.insert(r.as_str(), expr_smt(e, &known, &mut conds)?);
    }
    let claim_width_expr = expr_smt(&claim.width, &known, &mut conds)?;

    let mut z3 = Z3::start()?;
    for (name, positive) in &plan.params {
        z3.send(&format!("(declare-const p_{name} Int)"))?;
        z3.send(&format!(
            "(assert (>= p_{name} {}))",
            if *positive { 1 } else { 0 }
        ))?;
    }
    for cond in &conds {
        z3.send(&format!("(assert {cond})"))?;
    }
    let mut index_by_name = BTreeMap::new();
    for (k, f) in plan.effects.iter().enumerate() {
        index_by_name.insert(f.name.as_str(), k);
        z3.send(&format!("(declare-const c_{k} Int)"))?;
        z3.send(&format!("(assert (= c_{k} {}))", count_exprs[k]))?;
    }
    z3.send("(declare-const plan_w Int)")?;
    z3.send(&format!("(assert (= plan_w {plan_width_expr}))"))?;
    z3.send("(declare-const claim_w Int)")?;
    z3.send(&format!("(assert (= claim_w {claim_width_expr}))"))?;

    match z3.check_sat()? {
        Verdict::Sat => {}
        Verdict::Unsat => {
            return Err(format!(
                "{claim_name}: no valid parameter assignment satisfies domain"
            ));
        }
        Verdict::Unknown(why) => {
            return Err(format!("{claim_name}: domain check returned {why}"));
        }
    }

    let mut failures = Vec::new();
    let mut counterexample: Option<BTreeMap<String, u64>> = None;
    let mut undecided = false;

    for (child, parent) in &claim.paired {
        let Some(&child_idx) = index_by_name.get(child.as_str()) else {
            return Err(format!("{claim_name}: unknown family `{child}`"));
        };
        if child == parent || !index_by_name.contains_key(parent.as_str()) {
            return Err(format!("{claim_name}: invalid parent `{parent}` for `{child}`"));
        }
        let family = &plan.effects[child_idx];
        if !matches!(&family.after[..], [(name, Selection::Same)] if name == parent) {
            if counterexample.is_none() {
                let prefer = format!("(>= c_{child_idx} 2)");
                counterexample = Some(z3.witness(&plan.params, Some(&prefer))?);
            }
            failures.push(format!("{claim_name}.paired: expected {child} after {parent}[i]"));
        }
    }

    for (k, f) in plan.effects.iter().enumerate() {
        for (parent, sel) in &f.after {
            let j = index_by_name[parent.as_str()];
            match sel {
                Selection::Same => check_obligation(
                    &mut z3,
                    &plan.params,
                    &format!("(not (= c_{k} c_{j}))"),
                    format!("{claim_name}.edge[{} after {parent}[i]]: cardinality mismatch", f.name),
                    &mut failures,
                    &mut counterexample,
                    &mut undecided,
                )?,
                Selection::One(idx) => check_obligation(
                    &mut z3,
                    &plan.params,
                    &format!("(>= {idx} c_{j})"),
                    format!("{claim_name}.edge[{} after {parent}[{idx}]]: index out of range", f.name),
                    &mut failures,
                    &mut counterexample,
                    &mut undecided,
                )?,
                Selection::All => {}
            }
        }
        for a in 0..f.after.len() {
            for b in a + 1..f.after.len() {
                let (pa, sa) = &f.after[a];
                let (pb, sb) = &f.after[b];
                if pa != pb {
                    continue;
                }
                let j = index_by_name[pa.as_str()];
                let violation = match (sa, sb) {
                    (Selection::Same, Selection::Same) => format!("(> c_{k} 0)"),
                    (Selection::One(x), Selection::One(y)) if x == y => format!("(> c_{k} 0)"),
                    (Selection::All, _) | (_, Selection::All) => {
                        format!("(and (> c_{k} 0) (> c_{j} 0))")
                    }
                    (Selection::Same, Selection::One(idx))
                    | (Selection::One(idx), Selection::Same) => {
                        format!("(and (> c_{k} 0) (> c_{k} {idx}))")
                    }
                    (Selection::One(_), Selection::One(_)) => continue,
                };
                check_obligation(
                    &mut z3,
                    &plan.params,
                    &violation,
                    format!("{claim_name}.edge[{} after {pa}]: duplicate dependency", f.name),
                    &mut failures,
                    &mut counterexample,
                    &mut undecided,
                )?;
            }
        }
    }

    for r in &resources {
        let terms: Vec<String> = plan
            .effects
            .iter()
            .enumerate()
            .filter(|(_, f)| f.resource == *r)
            .map(|(k, _)| format!("c_{k}"))
            .collect();
        let sum = smt_add(&terms);
        check_obligation(
            &mut z3,
            &plan.params,
            &format!("(not (= {sum} {}))", work_exprs[r]),
            format!("{claim_name}.work[{r}]: mismatch"),
            &mut failures,
            &mut counterexample,
            &mut undecided,
        )?;
    }

    for (k, f) in plan.effects.iter().enumerate() {
        let prevs: Vec<String> = f
            .after
            .iter()
            .map(|(parent, _)| {
                let j = index_by_name[parent.as_str()];
                format!("(ite (> c_{j} 0) d_{j} 0)")
            })
            .collect();
        z3.send(&format!("(declare-const d_{k} Int)"))?;
        z3.send(&format!(
            "(assert (= d_{k} (ite (> c_{k} 0) (+ 1 {}) 0)))",
            smt_max(&prevs)
        ))?;
    }
    let all_depths: Vec<String> = (0..plan.effects.len()).map(|k| format!("d_{k}")).collect();
    check_obligation(
        &mut z3,
        &plan.params,
        &format!("(> {} {depth_limit})", smt_max(&all_depths)),
        format!("{claim_name}.depth: exceeds bound"),
        &mut failures,
        &mut counterexample,
        &mut undecided,
    )?;

    for (ri, (r, limit)) in resource_depth_limits.iter().enumerate() {
        for (k, f) in plan.effects.iter().enumerate() {
            let prevs: Vec<String> = f
                .after
                .iter()
                .map(|(parent, _)| {
                    let j = index_by_name[parent.as_str()];
                    format!("(ite (> c_{j} 0) dr_{ri}_{j} 0)")
                })
                .collect();
            let step = u64::from(f.resource == *r);
            z3.send(&format!("(declare-const dr_{ri}_{k} Int)"))?;
            z3.send(&format!(
                "(assert (= dr_{ri}_{k} (ite (> c_{k} 0) (+ {step} {}) 0)))",
                smt_max(&prevs)
            ))?;
        }
        let r_depths: Vec<String> = (0..plan.effects.len())
            .map(|k| format!("dr_{ri}_{k}"))
            .collect();
        check_obligation(
            &mut z3,
            &plan.params,
            &format!("(> {} {limit})", smt_max(&r_depths)),
            format!("{claim_name}.depth[{r}]: exceeds bound"),
            &mut failures,
            &mut counterexample,
            &mut undecided,
        )?;
    }

    for (violation, msg) in [
        ("(< plan_w 1)", format!("{claim_name}.width: policy width must be positive")),
        ("(< claim_w 1)", format!("{claim_name}.width: claim width must be positive")),
        ("(not (= plan_w claim_w))", format!("{claim_name}.width: policy and claim widths differ")),
    ] {
        check_obligation(
            &mut z3,
            &plan.params,
            violation,
            msg,
            &mut failures,
            &mut counterexample,
            &mut undecided,
        )?;
    }

    let status = if counterexample.is_some() {
        "broken"
    } else if undecided {
        "undecided"
    } else {
        "proved"
    };
    let params_json = plan
        .params
        .iter()
        .map(|(n, _)| q(n))
        .collect::<Vec<_>>()
        .join(",");
    let ce_json = counterexample
        .as_ref()
        .map_or_else(|| "null".into(), format_env);
    let failures_json = failures.iter().map(|s| q(s)).collect::<Vec<_>>().join(",");
    let entry = format!(
        r#"{{"plan":{},"claim":{},"status":{},"parameters":[{params_json}],"counterexample":{ce_json},"failures":[{failures_json}]}}"#,
        q(&claim.plan),
        q(claim_name),
        q(status),
    );
    Ok((entry, status))
}

pub(super) fn prove_module(m: &Module) -> Result<(Vec<String>, bool, bool), String> {
    crate::formal::z3::prepare()?;
    let mut entries = Vec::with_capacity(m.claims.len());
    let mut all_proved = true;
    let mut any_broken = false;
    for (claim_name, claim) in &m.claims {
        let plan = &m.plans[&claim.plan];
        let (entry, status) = prove_claim(claim_name, claim, plan)?;
        all_proved &= status == "proved";
        any_broken |= status == "broken";
        entries.push(entry);
    }
    Ok((entries, all_proved, any_broken))
}
