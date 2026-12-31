//! Deterministic QF_AUFBV obligations. Every successful check saves the exact
//! query for replay. A solver error, timeout or extra output is never UNSAT.
use super::native_cert::Source;
use super::sym::{Bv, Expr, Term};
mod coverage;
pub(super) use coverage::{Link, Part, Stage};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write as _;
use std::io::Write as _;
use std::process::{Command, Stdio};
use std::rc::Rc;

#[derive(Default)]
struct Printer {
    // Pointers are used only while the root holds all the nodes alive.
    seen: HashMap<*const Expr, String>,
    names: HashMap<String, u32>,
    shared: HashMap<String, String>,
    declarations: String,
}

fn symbol(s: &str) -> String {
    format!(
        "v_{}",
        s.as_bytes()
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect::<String>()
    )
}

fn sort(bits: u32) -> String {
    match bits {
        0 => "(Array (_ BitVec 64) (_ BitVec 8))".into(),
        _ => format!("(_ BitVec {bits})"),
    }
}

// SMT-LIB has no portable population-count operation. Sum the actual
// bits using a balanced tree, independently of the recursive AnTT model.
// Each partial sum is at most the word width and fits in the result sort.
fn population(name: &str, width: u32, start: u32, len: u32) -> String {
    if len == 1 {
        return format!(
            "((_ zero_extend {}) ((_ extract {start} {start}) {name}))",
            width - 1
        );
    }
    let half = len / 2;
    let lo = population(name, width, start, half);
    let hi = population(name, width, start + half, half);
    format!("(bvadd {lo} {hi})")
}

impl Printer {
    fn emit(&mut self, x: &Bv) -> Result<String, String> {
        let ptr = Rc::as_ptr(&x.0);
        if let Some(name) = self.seen.get(&ptr) {
            return Ok(name.clone());
        }
        let bits = x.bits();
        let body = match &x.0.term {
            Term::Lit(n) => return Ok(format!("(_ bv{n} {bits})")),
            Term::Var(s) => {
                // Never interpolate external names as SMT syntax.
                let name = symbol(s);
                match self.names.insert(name.clone(), bits) {
                    None => writeln!(self.declarations, "(declare-const {name} {})", sort(bits))
                        .unwrap(),
                    Some(w) if w != bits => {
                        return Err(format!("inconsistent variable width for {s}"));
                    }
                    _ => {}
                }
                return Ok(name);
            }
            Term::Extract(hi, lo, a) => format!("((_ extract {hi} {lo}) {})", self.emit(a)?),
            Term::Extend(sign, a) => format!(
                "((_ {}_extend {}) {})",
                if *sign { "sign" } else { "zero" },
                bits - a.bits(),
                self.emit(a)?
            ),
            // Use the union of two half intervals for a wrap, their
            // intersection otherwise. AnTT rotates the input word by
            // subtraction and proves the two formulations equivalent.
            Term::Op("in_range", args) => {
                let [word, lo, hi] = args.as_slice() else {
                    return Err("invalid range arity".into());
                };
                if bits != 1
                    || word.bits() == 0
                    || word.bits() != lo.bits()
                    || word.bits() != hi.bits()
                {
                    return Err("invalid range width".into());
                }
                let (word, lo, hi) = (self.emit(word)?, self.emit(lo)?, self.emit(hi)?);
                format!(
                    "(let ((lower (bvuge {word} {lo})) (upper (bvult {word} {hi}))) (ite (or (and lower upper) (and (bvult {hi} {lo}) (or lower upper))) #b1 #b0))"
                )
            }
            Term::Op("ctpop", args) => {
                let [word] = args.as_slice() else {
                    return Err("invalid population arity".into());
                };
                if word.bits() != bits || !matches!(bits, 8 | 16 | 32 | 64) {
                    return Err("invalid population width".into());
                }
                population(&self.emit(word)?, bits, 0, bits)
            }
            Term::Op(op, args) => {
                let mut values: Vec<_> = args
                    .iter()
                    .map(|a| self.emit(a))
                    .collect::<Result<_, _>>()?;
                if *op == "ite" {
                    values[0] = format!("(= {} #b1)", values[0]);
                }
                let app = format!("({op} {})", values.join(" "));
                match *op {
                    "=" | "distinct" | "bvult" | "bvule" | "bvugt" | "bvuge" | "bvslt"
                    | "bvsle" | "bvsgt" | "bvsge" => format!("(ite {app} #b1 #b0)"),
                    _ => app,
                }
            }
        };
        let name = if let Some(name) = self.shared.get(&body) {
            name.clone()
        } else {
            let name = format!("t{}", self.shared.len());
            writeln!(
                self.declarations,
                "(define-fun {name} () {} {body})",
                sort(bits)
            )
            .unwrap();
            self.shared.insert(body, name.clone());
            name
        };
        self.seen.insert(ptr, name.clone());
        Ok(name)
    }
}

pub(super) fn query(formula: &Bv) -> Result<String, String> {
    if formula.bits() != 1 {
        return Err("expected a one-bit proposition".into());
    }
    let mut p = Printer::default();
    let root = p.emit(formula)?;
    Ok(format!(
        "(set-logic QF_AUFBV)\n{}(assert (= {root} #b1))\n(check-sat)\n",
        p.declarations
    ))
}

fn z3(smt: &str) -> Result<String, String> {
    let solver = std::env::var_os("DANGER_Z3").unwrap_or_else(|| {
        #[cfg(test)]
        return super::test_tools::z3();
        #[cfg(not(test))]
        "z3".into()
    });
    let mut cmd = Command::new(&solver);
    if std::path::Path::new(&solver)
        .file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|n| n == "danger" || n == "danger.exe" || n.starts_with("danger-"))
    {
        cmd.arg("z3");
    }
    let mut child = cmd
        .args(["-smt2", "-in", "-T:60"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| format!("cannot run {solver:?}: {e}"))?;
    let written = child.stdin.take().unwrap().write_all(smt.as_bytes());
    let result = child.wait_with_output().map_err(|e| format!("z3: {e}"))?;
    let out = String::from_utf8(result.stdout).map_err(|_| "non-UTF-8 z3 output")?;
    if !result.status.success() || !result.stderr.is_empty() {
        return Err(format!(
            "z3 {}: {out} {}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    written.map_err(|e| format!("writing z3 input: {e}"))?;
    Ok(out.trim().into())
}

// A scheduling probe, never evidence. The caller must keep the residual
// paths and prove them unreachable in the ordinary certificate batch.
pub(super) fn might_reach(path: &Bv) -> Result<bool, String> {
    match z3(&query(path)?)?.as_str() {
        "sat" => Ok(true),
        "unsat" => Ok(false),
        other => Err(format!("inconclusive Z3 expansion probe {other:?}")),
    }
}

pub(super) struct Obligation {
    pub label: String,
    pub smt: String,
    pub expected: &'static str,
    pub native: Option<Source>,
    pub unsupported: Option<String>,
    incomplete: Option<String>,
    // A path exclusion or arithmetic lemma cannot replace a comparison
    // of actual results. Store that distinction for every role before
    // sharing identical queries between roles.
    parts: BTreeMap<Part, bool>,
}

#[derive(Default, PartialEq)]
enum Mode {
    #[default]
    Immediate,
    Mir,
    Ir,
}

#[derive(Default)]
pub(super) struct Checker {
    checked: Vec<Obligation>,
    mode: Mode,
    sample: Vec<u128>,
    active: Option<Part>,
    required: BTreeSet<Part>,
}

/// Returned only after both the solver batch and independent native
/// validation have succeeded. Publication requires this capability.
/// The link count prevents an LLVM-only proof from authorizing a MIR receipt.
pub(super) struct Proof<T, const LINKS: usize>(T);

impl<T, const LINKS: usize> Proof<T, LINKS> {
    pub fn verified(self) -> T {
        self.0
    }
}

impl Checker {
    pub fn obligations(&self) -> &[Obligation] {
        &self.checked
    }
    pub fn pending() -> Self {
        Self {
            checked: vec![],
            mode: Mode::Mir,
            required: Link::ALL.into_iter().map(Part::Compare).collect(),
            ..Self::default()
        }
    }

    pub fn sample(&self) -> &[u128] {
        &self.sample
    }

    pub fn domain(&mut self, condition: &Bv, sample: &[u128]) -> Result<(), String> {
        let witness = super::native_cert::inhabited(condition, sample)?;
        self.sample = sample.to_vec();
        self.run(Obligation {
            label: "domain".into(),
            smt: query(condition)?,
            expected: "sat",
            native: Some(witness.into()),
            unsupported: None,
            incomplete: None,
            parts: self.parts(false),
        })
    }
    #[cfg(test)]
    pub fn feasible(&mut self, domain: &Bv) -> Result<(), String> {
        self.run(Obligation {
            label: "domain".into(),
            smt: query(domain)?,
            expected: "sat",
            native: None,
            unsupported: None,
            incomplete: None,
            parts: self.parts(false),
        })
    }

    /// Show absence of a violating input, including unconstrained heap bytes
    /// and any machine registers not guaranteed by the calling convention.
    pub fn exclude(&mut self, label: &str, counterexample: &Bv) -> Result<(), String> {
        self.exclude_using(
            label,
            counterexample,
            super::native_cert::render(counterexample),
            None,
            false,
        )
    }

    fn parts(&self, principal: bool) -> BTreeMap<Part, bool> {
        self.active
            .into_iter()
            .map(|part| (part, principal))
            .collect()
    }

    pub fn result(&mut self, label: &str, counterexample: &Bv) -> Result<(), String> {
        self.exclude_using(
            label,
            counterexample,
            super::native_cert::render(counterexample),
            None,
            true,
        )
    }

    pub fn exclude_vector(&mut self, label: &str, counterexample: &Bv) -> Result<(), String> {
        self.exclude_using(
            label,
            counterexample,
            super::native_cert::render_proof(counterexample, true),
            None,
            true,
        )
    }

    pub fn exclude_incomplete(&mut self, label: &str, path: &Bv, why: &str) -> Result<(), String> {
        self.exclude_using(
            label,
            path,
            super::native_cert::render(path),
            Some(why.into()),
            false,
        )
    }

    fn exclude_using(
        &mut self,
        label: &str,
        counterexample: &Bv,
        goal: Result<impl Into<Source>, String>,
        incomplete: Option<String>,
        principal: bool,
    ) -> Result<(), String> {
        // Derive the AnTT goal from the typed term independently of the
        // SMT-LIB printer. Run the solver even for unsupported proof terms,
        // so a concrete counterexample takes priority in diagnostics.
        let (native, unsupported) = match goal {
            Ok(term) => (Some(term.into()), None),
            Err(reason) => (None, Some(reason)),
        };
        self.run(Obligation {
            label: label.into(),
            smt: query(counterexample)?,
            expected: "unsat",
            native,
            unsupported,
            incomplete,
            parts: self.parts(principal),
        })
    }

    pub fn exclude_smt(&mut self, label: &str, smt: String, native: String) -> Result<(), String> {
        self.run(Obligation {
            label: label.into(),
            smt,
            expected: "unsat",
            native: Some(native.into()),
            unsupported: None,
            incomplete: None,
            parts: self.parts(false),
        })
    }

    fn run(&mut self, job: Obligation) -> Result<(), String> {
        if self.mode == Mode::Immediate {
            job.solve()?
        }
        // Adjacent refinement steps often establish exactly the same
        // partition and safety obligations for the intermediate program.
        // Share a proof only for byte-identical queries AND AnTT goals.
        // Standalone receipts preserve one query per comparison.
        if self.mode == Mode::Mir
            && job.native.is_some()
            && let Some(prior) = self
                .checked
                .iter_mut()
                .find(|q| q.expected == job.expected && q.smt == job.smt && q.native == job.native)
        {
            prior.label.push('+');
            prior.label.push_str(&job.label);
            for (part, result) in job.parts {
                *prior.parts.entry(part).or_default() |= result;
            }
        } else {
            self.checked.push(job);
        }
        Ok(())
    }
}

impl Obligation {
    fn solve(&self) -> Result<(), String> {
        let Self {
            label,
            smt,
            expected,
            ..
        } = self;
        let start = std::time::Instant::now();
        let response = z3(smt)?;
        if std::env::var_os("DANGER_TV_TRACE").is_some() {
            eprintln!(
                "tv {label} {} bytes {response} in {:.3}s",
                smt.len(),
                start.elapsed().as_secs_f64()
            );
        }
        match response.as_str() {
            r if r == *expected => Ok(()),
            "sat" => {
                let names = smt
                    .lines()
                    .filter_map(|line| {
                        line.strip_prefix("(declare-const ")?
                            .split_once(' ')
                            .map(|p| p.0)
                    })
                    .collect::<Vec<_>>();
                let model = if names.is_empty() {
                    String::new()
                } else {
                    let values = z3(&format!("{smt}(get-value ({}))\n", names.join(" ")))?;
                    names.into_iter().fold(values, |out, n| {
                        let Some(encoded) = n.strip_prefix("v_") else {
                            return out;
                        };
                        if !encoded.len().is_multiple_of(2)
                            || !encoded.bytes().all(|b| b.is_ascii_hexdigit())
                        {
                            return out;
                        }
                        let name = (0..encoded.len())
                            .step_by(2)
                            .map(|i| u8::from_str_radix(&encoded[i..i + 2], 16).unwrap())
                            .collect::<Vec<_>>();
                        out.replace(n, &String::from_utf8_lossy(&name))
                    })
                };
                Err(format!(
                    "{label}: {}\n{}",
                    match &self.incomplete {
                        Some(why) => format!("unverified path reaches {why}"),
                        None => "translation counterexample".to_owned(),
                    },
                    model.chars().take(2500).collect::<String>()
                ))
            }
            "unsat" => Err(format!("{label}: inconsistent preconditions")),
            _ => Err(format!("{label}: inconclusive Z3 response {response:?}")),
        }
    }
}

#[cfg(test)]
pub(super) fn discharge<T>(
    batches: &[(&super::contract::Spec, Checker)],
    check_native: impl FnOnce(usize) -> Result<T, String>,
) -> Result<Proof<T, 3>, String> {
    let refs: Vec<_> = batches.iter().map(|(s, c)| (*s, c)).collect();
    check_links(&refs, Checker::links, check_native)
}

pub(super) fn discharge_refs<T>(
    batches: &[(&super::contract::Spec, &Checker)],
    check_native: impl FnOnce(usize) -> Result<T, String>,
) -> Result<Proof<T, 3>, String> {
    check_links(batches, Checker::links, check_native)
}

/// Produce a publication token when every function in the batch matched a
/// validated content-addressed cache entry (0 SMT queries and 0 AnTT checks
/// needed).
pub(super) fn discharge_cached<T>(
    check_native: impl FnOnce() -> Result<T, String>,
) -> Result<Proof<T, 3>, String> {
    Ok(Proof(check_native()?))
}

pub(super) fn discharge_ir<T>(
    batches: &[(&super::contract::Spec, Checker)],
    check_native: impl FnOnce(usize) -> Result<T, String>,
) -> Result<Proof<T, 2>, String> {
    let refs: Vec<_> = batches.iter().map(|(s, c)| (*s, c)).collect();
    check_links(&refs, Checker::ir_links, check_native)
}

/// Schedule across functions so two long vector proofs need not serialize
/// the build. Each query gets a fresh solver and its own time limit. Report
/// failures in source order regardless of which worker finished first.
fn check_links<T, const N: usize>(
    batches: &[(&super::contract::Spec, &Checker)],
    links: fn(&Checker) -> Result<[Vec<usize>; N], String>,
    check_native: impl FnOnce(usize) -> Result<T, String>,
) -> Result<Proof<T, N>, String> {
    use std::sync::atomic::{AtomicUsize, Ordering};
    let jobs: Vec<_> = batches
        .iter()
        .flat_map(|(spec, batch)| batch.checked.iter().map(move |q| (&spec.path, q)))
        .collect();
    if jobs.is_empty()
        || batches.iter().any(|(_, batch)| {
            batch
                .checked
                .first()
                .is_none_or(|q| q.expected != "sat" || q.label != "domain")
                || batch.checked.len() < 2
                || batch.checked[1..].iter().any(|q| q.expected != "unsat")
        })
    {
        return Err("missing domain or translation obligations".into());
    }
    for (spec, batch) in batches {
        links(batch).map_err(|e| format!("TV {}: {e}", spec.path))?;
    }
    let counts = super::Workers::read()?;
    let next = AtomicUsize::new(0);
    let (results, native) = std::thread::scope(|scope| {
        let workers: Vec<_> = (0..counts.solvers.min(jobs.len()))
            .map(|_| {
                scope.spawn(|| {
                    let mut results = Vec::new();
                    loop {
                        let i = next.fetch_add(1, Ordering::Relaxed);
                        let Some((path, q)) = jobs.get(i) else { break };
                        let answer = q.solve().map_err(|e| format!("TV {path}: {e}"));
                        results.push((i, answer));
                    }
                    results
                })
            })
            .collect();
        // Generate and check proofs inside a private staging directory
        // while the workers check the same immutable set of obligations.
        let native = check_native(counts.antt);
        let mut ordered = vec![Err("undischarged translation obligation".to_owned()); jobs.len()];
        for worker in workers {
            for (i, result) in worker.join().map_err(|_| "TV solver worker failed")? {
                ordered[i] = result;
            }
        }
        Ok::<_, String>((ordered, native))
    })?;
    for result in results {
        result?;
    }
    for (path, q) in jobs {
        if q.native.as_ref().is_none_or(|s| s.main.is_empty()) {
            return Err(format!(
                "TV {path}: {} requires a direct AnTT proof: {}",
                q.label,
                q.unsupported.as_deref().unwrap_or("missing term")
            ));
        }
    }
    Ok(Proof(native?))
}

// A relation between arguments can need a joint witness, e.g. a non-empty
// slice and a nonzero index. Z3 may *propose* one. Only width-checked words
// are passed on, and AnTT evaluates the original domain on those words.
pub(super) fn propose_sample(domain: &Bv, args: &[Bv]) -> Result<Vec<u128>, String> {
    let formula = query(domain)?;
    let names = args
        .iter()
        .enumerate()
        .map(|(i, arg)| {
            let Term::Var(name) = &arg.0.term else {
                return Err("domain sample requires input variables".to_string());
            };
            Ok((symbol(name), i, arg.bits()))
        })
        .collect::<Result<Vec<_>, String>>()?;
    let declared: Vec<_> = names
        .into_iter()
        .filter(|(s, _, _)| formula.contains(&format!("(declare-const {s} ")))
        .collect();
    if declared.is_empty() {
        return Err("empty relational domain".into());
    }
    let selected = declared
        .iter()
        .map(|(s, _, _)| s.as_str())
        .collect::<Vec<_>>()
        .join(" ");
    if !might_reach(domain)? {
        return Err("inconsistent preconditions".into());
    }
    let result = z3(&format!("{formula}(get-value ({selected}))\n"))?;
    sample_values(&result, &declared, args.len())
}

fn sample_values(
    model: &str,
    declared: &[(String, usize, u32)],
    arity: usize,
) -> Result<Vec<u128>, String> {
    let invalid = || "invalid Z3 domain witness".to_string();
    let mut sample = vec![0; arity];
    let mut rest = model
        .strip_prefix("sat")
        .ok_or_else(invalid)?
        .trim_start()
        .strip_prefix('(')
        .ok_or_else(invalid)?;
    for (name, index, bits) in declared {
        let (pair, next) = rest
            .trim_start()
            .strip_prefix('(')
            .ok_or_else(invalid)?
            .split_once(')')
            .ok_or_else(invalid)?;
        let mut fields = pair.split_whitespace();
        if fields.next() != Some(name.as_str()) {
            return Err(invalid());
        }
        let word = fields.next().ok_or_else(invalid)?;
        let (digits, radix, width) = match word.get(..2) {
            Some("#x") => (&word[2..], 16, 4),
            Some("#b") => (&word[2..], 2, 1),
            _ => return Err(invalid()),
        };
        if fields.next().is_some()
            || digits.len() * width != *bits as usize
            || !digits.bytes().all(|c| c.is_ascii_hexdigit())
        {
            return Err(invalid());
        }
        *sample.get_mut(*index).ok_or_else(invalid)? =
            u128::from_str_radix(digits, radix).map_err(|_| invalid())?;
        rest = next;
    }
    if rest.trim() != ")" {
        return Err(invalid());
    }
    Ok(sample)
}

#[cfg(test)]
mod tests;
