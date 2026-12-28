//! Induction for a caller-supplied SMT-LIB transition relation and predicate.
//! The caller owns the state encoding and the correspondence between the
//! current and next predicates. See docs/formal-induction.md.

use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::OnceLock;

/// The solver binary the engines run: the one resolved for this process when
/// a `--prove` run pinned it, else `z3` from `PATH` as before.
static Z3_BINARY: OnceLock<PathBuf> = OnceLock::new();

/// Pin every solver query of this process to one binary. The first call
/// wins; later calls leave the settled choice standing.
pub fn set_z3_path(path: PathBuf) -> bool {
    Z3_BINARY.set(path).is_ok()
}

/// The binary pinned for this process, when something pinned it.
pub fn z3_path() -> Option<&'static PathBuf> {
    Z3_BINARY.get()
}

fn solver() -> Command {
    match Z3_BINARY.get() {
        Some(path) => Command::new(path),
        None => Command::new("z3"),
    }
}

fn answers_version(binary: &Path) -> bool {
    Command::new(binary)
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|s| s.success())
}

/// Returns whether the solver starts, probed once per binary per process.
pub fn z3_available() -> bool {
    static AVAILABLE: OnceLock<(Option<PathBuf>, bool)> = OnceLock::new();
    let binary = PathBuf::from(solver().get_program());
    let (seen, live) = AVAILABLE.get_or_init(|| (Some(binary.clone()), answers_version(&binary)));
    if seen.as_deref() == Some(binary.as_path()) {
        *live
    } else {
        answers_version(&binary)
    }
}

/// What Z3 may spend on one query, in units that it counts alike on every machine, so a slow or
/// busy one reaches the same verdict.
const WORK: &str = "rlimit=20000000";
/// Ends a solver that hangs. No verdict may depend on it, so it is far beyond [`WORK`].
const GUARD: &str = "-T:600";

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmtResult {
    Proved,
    Counterexample(String),
    /// Missing solver, unsupported input, unknown result or failed protocol.
    Unavailable,
}

/// Check the two induction obligations using independent solver contexts.
///
/// Supply declarations for current and next state, then one SMT term for
/// each of the initial condition, transition relation and two predicates.
/// A counterexample to closure need not be reachable from the initial state.
pub fn prove_inductive(
    logic: &str,
    declarations: &str,
    init: &str,
    trans: &str,
    inv_cur: &str,
    inv_next: &str,
) -> SmtResult {
    if logic.is_empty()
        || !logic.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        || !forms(declarations).is_some_and(|decls| decls.iter().all(|d| declaration(d)))
        || ![init, trans, inv_cur, inv_next].into_iter().all(single_term)
    {
        return SmtResult::Unavailable;
    }
    let header = format!("(set-logic {logic})\n{declarations}\n");
    let base = format!("{header}(assert {init})\n(assert (not {inv_cur}))\n(check-sat)");
    match run_z3(&base) {
        SmtResult::Counterexample(m) => return SmtResult::Counterexample(format!("base case failed: {m}")),
        SmtResult::Unavailable => return SmtResult::Unavailable,
        SmtResult::Proved => {}
    }

    let step = format!("{header}(assert {inv_cur})\n(assert {trans})\n(assert (not {inv_next}))\n(check-sat)");
    match run_z3(&step) {
        SmtResult::Counterexample(m) => SmtResult::Counterexample(format!("inductive step CTI: {m}")),
        other => other,
    }
}

/// The obligations of one batched solver session: the same four terms
/// `prove_inductive` takes, without the declarations they share with the
/// other obligations in that session.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BatchObligation<'a> {
    pub init: &'a str,
    pub trans: &'a str,
    pub inv_cur: &'a str,
    pub inv_next: &'a str,
}

/// More invariants than processes to ask z3 about: one process, shared
/// logic and parsing, and every obligation inside its own `push`/`pop`,
/// so neither its assertions nor its verdict can leak into a neighbor's.
pub fn prove_inductive_batch(
    logic: &str,
    declarations: &str,
    obligations: &[BatchObligation<'_>],
) -> Vec<SmtResult> {
    let valid = !obligations.is_empty()
        && !logic.is_empty()
        && logic.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
        && forms(declarations).is_some_and(|decls| decls.iter().all(|d| declaration(d)))
        && obligations
            .iter()
            .all(|o| [o.init, o.trans, o.inv_cur, o.inv_next].into_iter().all(single_term));
    if !valid {
        return obligations.iter().map(|_| SmtResult::Unavailable).collect();
    }
    let mut script = format!("(set-logic {logic})\n{declarations}\n");
    for o in obligations {
        script.push_str(&format!(
            "(push)\n(assert (not {cur}))\n(assert {init})\n(check-sat)\n(echo \"done\")\n(pop)\n",
            init = o.init,
            cur = o.inv_cur
        ));
        script.push_str(&format!(
            "(push)\n(assert {cur})\n(assert {trans})\n(assert (not {next}))\n(check-sat)\n(echo \"done\")\n(pop)\n",
            cur = o.inv_cur,
            trans = o.trans,
            next = o.inv_next
        ));
    }
    match run_batch(obligations.len(), &script) {
        Some(results) => results,
        None => obligations.iter().map(|_| SmtResult::Unavailable).collect(),
    }
}

fn run_batch(obligations: usize, script: &str) -> Option<Vec<SmtResult>> {
    if !z3_available() {
        return None;
    }
    let Ok(mut child) = solver()
        .args(["-in", "-smt2", WORK, GUARD])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    else {
        return None;
    };
    let _watched = crate::lifeline::watch(&child);
    let mut input = child.stdin.take().expect("piped z3 stdin");
    let output = std::thread::scope(|scope| {
        let writer = scope.spawn(move || input.write_all(script.as_bytes()));
        let result = child.wait_with_output();
        writer.join().ok()?.ok()?;
        result.ok()
    });
    let Output { status, stderr, stdout } = output?;
    stream_verdicts(status.success(), &stderr, &stdout, obligations)
}

/// Parse exactly `2 x obligations` interleaved answer-marker pairs. Anything
/// else — a model, an error report, a diagnostic, a partial reply — defeats
/// the batch: the whole session reads `None`, and each obligation falls back
/// to its own `prove_inductive` run. No verdict from one obligation is ever
/// reused to answer another.
fn stream_verdicts(success: bool, stderr: &[u8], stdout: &[u8], obligations: usize) -> Option<Vec<SmtResult>> {
    if !success || !stderr.is_empty() {
        return None;
    }
    let text = std::str::from_utf8(stdout).ok()?.replace("\r\n", "\n");
    let lines = text.strip_suffix("\n").filter(|lines| !lines.is_empty())?;
    let lines: Vec<&str> = lines.split('\n').collect();
    // Each obligation replied twice: its base query and its step query, in
    // push/pop order. A proved obligation has both as `unsat`; anything else
    // — a sat base, a model, a diagnostic, a partial reply — leaves that one
    // obligation unanswered and the caller reruns it on its own.
    if lines.len() != 4 * obligations {
        return None;
    }
    Some(lines.chunks(4).map(quartet).collect())
}

fn quartet(lines: &[&str]) -> SmtResult {
    if lines == ["unsat", "done", "unsat", "done"] {
        SmtResult::Proved
    } else {
        SmtResult::Unavailable
    }
}

// Keep the solver protocol under our control. Accept a conservative subset
// of SMT-LIB without strings, quoted symbols or comments, so delimiters always
// have their literal meaning. Z3 checks sorts and expression syntax.
fn forms(text: &str) -> Option<Vec<&str>> {
    let mut result = Vec::new();
    let mut depth = 0usize;
    let mut start = 0;
    for (i, b) in text.bytes().enumerate() {
        match b {
            b'"' | b'|' | b';' | 0 => return None,
            b'(' => {
                if depth == 0 {
                    start = i;
                }
                depth += 1;
            }
            b')' => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    result.push(&text[start..=i]);
                }
            }
            _ if depth == 0 && !b.is_ascii_whitespace() => return None,
            _ => {}
        }
    }
    (depth == 0).then_some(result)
}

fn single_term(text: &str) -> bool {
    let text = text.trim();
    if text.starts_with('(') {
        return forms(text).is_some_and(|terms| terms.len() == 1);
    }
    !text.is_empty() && text.bytes().all(|b| b.is_ascii_alphanumeric() || b"_-.!?$".contains(&b))
}

fn head(form: &str) -> &str {
    form[1..form.len() - 1].split_ascii_whitespace().next().unwrap_or("")
}

fn declaration(form: &str) -> bool {
    matches!(
        head(form),
        "declare-const"
            | "declare-fun"
            | "declare-sort"
            | "declare-datatype"
            | "declare-datatypes"
            | "define-fun"
            | "define-sort"
    )
}

fn prepare(smt: &str) -> Option<String> {
    let mut commands = forms(smt)?;
    if commands.last() == Some(&"(get-model)") {
        commands.pop();
    }
    if commands.pop()? != "(check-sat)" {
        return None;
    }
    if !commands.iter().all(|c| declaration(c) || matches!(head(c), "set-logic" | "assert")) {
        return None;
    }
    Some(format!("{}\n(check-sat)\n(echo \"done\")\n", commands.join("\n")))
}

/// Run a single SMT-LIB query consisting of a logic selection, declarations
/// and assertions followed by `(check-sat)` and an optional `(get-model)`.
/// Z3's `-model` emits a model only after `sat`. An unconditional get-model
/// after `unsat` would force a solver error even on a valid proof.
pub fn run_z3(smt: &str) -> SmtResult {
    if !z3_available() {
        return SmtResult::Unavailable;
    }
    let Some(query) = prepare(smt) else {
        return SmtResult::Unavailable;
    };
    let Ok(mut child) = solver()
        .args(["-in", "-smt2", "-model", WORK, GUARD])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
    else {
        return SmtResult::Unavailable;
    };
    let _watched = crate::lifeline::watch(&child);
    let mut input = child.stdin.take().expect("piped z3 stdin");
    // Drain both streams while writing, even if Z3 rejects a large script.
    let output = std::thread::scope(|scope| {
        let writer = scope.spawn(move || input.write_all(query.as_bytes()));
        let result = child.wait_with_output();
        writer.join().ok()?.ok()?;
        result.ok()
    });
    let Some(output) = output else {
        return SmtResult::Unavailable;
    };
    verdict(output.status.success(), &output.stderr, &output.stdout)
}

fn verdict(success: bool, stderr: &[u8], stdout: &[u8]) -> SmtResult {
    if !success || !stderr.is_empty() || !stdout.ends_with(b"\n") {
        return SmtResult::Unavailable;
    }
    let Ok(text) = std::str::from_utf8(stdout) else {
        return SmtResult::Unavailable;
    };
    let text = text.replace("\r\n", "\n");
    if text == "unsat\ndone\n" {
        return SmtResult::Proved;
    }
    if let Some(model) = text.strip_prefix("sat\ndone\n") {
        let Some(items) = forms(model) else { return SmtResult::Unavailable };
        if let [outer] = items.as_slice() {
            let definitions = &outer[1..outer.len() - 1];
            if forms(definitions).is_some_and(|defs| defs.iter().all(|d| head(d) == "define-fun")) {
                return SmtResult::Counterexample(model.trim().to_owned());
            }
        }
    }
    SmtResult::Unavailable
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn requires_a_complete_single_query_and_clean_solver_exit() {
        let proof = b"unsat\ndone\n";
        assert_eq!(verdict(true, b"", proof), SmtResult::Proved);
        assert_eq!(verdict(false, b"", proof), SmtResult::Unavailable);
        assert_eq!(verdict(true, b"diagnostic", proof), SmtResult::Unavailable);
        for i in 0..proof.len() {
            assert_eq!(verdict(true, b"", &proof[..i]), SmtResult::Unavailable);
        }
        for reply in [
            "unknown\ndone\n",
            "unsat\nsat\ndone\n",
            "unsat\ndone\n(error)\n",
            "sat\ndone\n",
            "sat\ndone\n(error)\n",
            "sat\ndone\n((error))\n",
            "sat\ndone\nunknown\n",
            "sat\ndone\n(\n(define-fun x () Int 0)\n",
        ] {
            assert_eq!(verdict(true, b"", reply.as_bytes()), SmtResult::Unavailable);
        }
    }

    #[test]
    fn command_boundaries_cannot_be_spoofed() {
        for script in [
            "(echo \"unsat\")",
            "(check-sat) (check-sat)",
            "(assert false) (check-sat) (exit)",
            "(assert false) (check-sat) (assert true)",
            "(assert true) (check-sat",
        ] {
            assert!(prepare(script).is_none());
        }
        assert!(!single_term("true) (assert false) (assert true"));
        assert_eq!(
            prove_inductive("QF_LIA", "(assert false)", "true", "true", "false", "false"),
            SmtResult::Unavailable
        );
    }

    #[test]
    fn a_batched_reply_stream_is_taken_verbatim_or_rejected() {
        // Three obligations, replying base-then-step each: proved, a base
        // refusal, then a step refusal.
        let stream = "unsat\ndone\nunsat\ndone\n\
                      sat\ndone\nunsat\ndone\n\
                      unsat\ndone\nsat\ndone\n";
        assert_eq!(
            stream_verdicts(true, b"", stream.as_bytes(), 3),
            Some(vec![SmtResult::Proved, SmtResult::Unavailable, SmtResult::Unavailable])
        );
        // A model or any extra line defeats the batching; the whole session
        // then reads unanswered, and the caller reruns each obligation.
        for reply in [
            "unsat\ndone\nextra\n",
            "unsat\nsat\ndone\n",
            "\nunsat\ndone\n",
        ] {
            assert_eq!(stream_verdicts(true, b"", reply.as_bytes(), 1), None, "{reply}");
        }
        assert_eq!(
            stream_verdicts(
                true,
                b"",
                "unsat\ndone\nunsat\ndone\nunsat\ndone\n".as_bytes(),
                1
            ),
            None
        );
        assert_eq!(stream_verdicts(false, b"", batched_stream(), 1), None);
        assert_eq!(stream_verdicts(true, b"diagnostic", batched_stream(), 1), None);
    }

    fn batched_stream() -> &'static [u8] {
        b"unsat\ndone\nunsat\ndone\n"
    }

    #[test]
    fn batches_passing_and_failing_obligations_in_both_orders_with_z3() {
        if !z3_available() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let declarations =
            "(declare-const a Int) (declare-const b Int) (declare-const a2 Int) (declare-const b2 Int)";
        let init = "(and (= a 0) (= b 0))";
        let trans = "(and (= a2 (+ a 1)) (= b2 (+ b 1)))";
        let proved = BatchObligation {
            init,
            trans,
            inv_cur: "(and (>= a 0) (= a b))",
            inv_next: "(and (>= a2 0) (= a2 b2))",
        };
        let broken_base = BatchObligation { init, trans, inv_cur: "(> a 0)", inv_next: "(> a2 0)" };
        let broken_step = BatchObligation { init, trans, inv_cur: "(<= a 5)", inv_next: "(<= a2 5)" };
        for order in [
            vec![proved, broken_base, broken_step],
            vec![broken_base, broken_step, proved],
            vec![broken_step, proved, broken_base],
        ] {
            let expected: Vec<SmtResult> = order
                .iter()
                .map(|o| {
                    if *o == proved {
                        SmtResult::Proved
                    } else {
                        SmtResult::Unavailable
                    }
                })
                .collect::<Vec<_>>();
            assert_eq!(
                prove_inductive_batch("QF_LIA", declarations, &order),
                expected,
                "the batch returned a verdict that belongs to a different obligation"
            );
        }
        // With its own run, each failing obligation reports its counterexample.
        assert!(matches!(
            prove_inductive("QF_LIA", declarations, init, trans, broken_base.inv_cur, broken_base.inv_next),
            SmtResult::Counterexample(ref m) if m.contains("base case")
        ));
        assert!(matches!(
            prove_inductive("QF_LIA", declarations, init, trans, broken_step.inv_cur, broken_step.inv_next),
            SmtResult::Counterexample(ref m) if m.contains("CTI")
        ));
    }

    #[test]
    fn proves_two_variable_invariant_and_catches_both_failures_with_z3() {
        if !z3_available() {
            eprintln!("z3 unavailable, skipping live solver cases");
            return;
        }
        let decl = "(declare-const a Int) (declare-const b Int) (declare-const a2 Int) (declare-const b2 Int)";
        let init = "(and (= a 0) (= b 0))";
        let trans = "(and (= a2 (+ a 1)) (= b2 (+ b 1)))";
        let inv = "(and (>= a 0) (= a b))";
        let inv2 = "(and (>= a2 0) (= a2 b2))";
        assert_eq!(prove_inductive("QF_LIA", decl, init, trans, inv, inv2), SmtResult::Proved);

        let base = prove_inductive("QF_LIA", decl, init, trans, "(> a 0)", "(> a2 0)");
        assert!(
            matches!(base, SmtResult::Counterexample(ref m) if m.contains("base case") && m.contains("define-fun"))
        );
        let step = prove_inductive("QF_LIA", decl, init, trans, "(<= a 5)", "(<= a2 5)");
        assert!(matches!(step, SmtResult::Counterexample(ref m) if m.contains("CTI") && m.contains("define-fun")));

        // The bit-vector equivalence checker asks for a model on both paths.
        assert_eq!(run_z3("(assert false)\n(check-sat)\n(get-model)"), SmtResult::Proved);
        assert!(matches!(run_z3("(assert true)\n(check-sat)\n(get-model)"), SmtResult::Counterexample(_)));
        assert_eq!(run_z3("(assert false)\n(assert undeclared)\n(check-sat)"), SmtResult::Unavailable);
    }

    #[test]
    fn a_query_beyond_the_limit_of_work_is_not_a_verdict() {
        if !z3_available() {
            return;
        }
        let prime = "(set-logic QF_BV)\n(declare-const a (_ BitVec 32))\n(declare-const b (_ BitVec 32))\n\
            (assert (= (bvmul ((_ zero_extend 32) a) ((_ zero_extend 32) b)) #x3fffffffffffffc7))\n(check-sat)\n";
        assert_eq!(run_z3(prime), SmtResult::Unavailable);
    }
}
