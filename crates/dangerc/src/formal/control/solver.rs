//! One incremental Z3 process with a strict line protocol: anything but an exact verdict is a
//! failure. Searches are limited in units of work, which Z3 counts alike on every machine.

use std::io::{BufRead as _, BufReader, Write as _};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering::Relaxed};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError};
use std::time::{Duration, Instant};

/// Each way to answer a query and the work it may take, cheapest first. The incremental solver
/// settles most queries at once. Bit-blasting settles the order facts over 64-bit words that stall
/// it, and the last solver those that stall bit-blasting or need arrays.
const LADDER: [(&str, u64); 4] = [
    ("(check-sat)", 300_000),
    (BIT_BLAST, 3_000_000),
    ("(check-sat-using smt)", 3_000_000),
    (BIT_BLAST, 12_000_000),
];
const BIT_BLAST: &str = "(check-sat-using (then simplify propagate-values solve-eqs simplify bit-blast sat))";
/// A hang guard, far beyond what the work limit allows on a slow machine. Only [`Halt::Clock`]
/// may come of it, never a verdict.
pub const GUARD: Duration = Duration::from_secs(900);

pub const SPENT: &str = "the search for helper facts spent its work limit";

/// Why a search ended without an answer.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Halt {
    /// This machine took longer than [`GUARD`], so the result would depend on its speed.
    Clock,
    Work,
    Failed(String),
}

impl From<String> for Halt {
    fn from(reason: String) -> Self {
        Halt::Failed(reason)
    }
}

impl From<super::syntax::Refusal> for Halt {
    fn from(refusal: super::syntax::Refusal) -> Self {
        Halt::Failed(refusal.into())
    }
}

impl std::fmt::Display for Halt {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Halt::Clock => write!(
                f,
                "undecided: time ran out on this machine after {} minutes, before the search spent its work. A faster or less busy machine may decide it",
                GUARD.as_secs() / 60
            ),
            Halt::Work => write!(f, "cannot prove: {SPENT}"),
            Halt::Failed(reason) => write!(f, "cannot prove: {reason}"),
        }
    }
}

/// The work that one attempt may spend, in Z3's resource units (about ten million a second).
///
/// Workers charge it in any order. The total they need does not depend on that order, and any
/// total above the limit halts, so whether an attempt halts does not depend on it either.
pub struct Meter {
    limit: u64,
    spent: AtomicU64,
    guard: Instant,
}

impl Meter {
    pub fn new(limit: u64, guard: Instant) -> Self {
        Meter { limit, spent: AtomicU64::new(0), guard }
    }

    pub fn charge(&self, work: u64) -> Result<(), Halt> {
        if Instant::now() > self.guard {
            return Err(Halt::Clock);
        }
        if self.spent.fetch_add(work, Relaxed) + work > self.limit { Err(Halt::Work) } else { Ok(()) }
    }

    pub fn guard(&self) -> Instant {
        self.guard
    }

    pub fn spent(&self) -> u64 {
        self.spent.load(Relaxed).min(self.limit)
    }
}

pub struct Solver {
    child: Child,
    input: Option<ChildStdin>,
    lines: Receiver<String>,
    guard: Instant,
    /// Z3's running count of work.
    counted: u64,
    written: u64,
    /// The command that settled the last query.
    answered: &'static str,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Sat,
    Unsat,
    Unknown,
}

impl Solver {
    pub fn start(guard: Instant) -> Result<Self, Halt> {
        let mut child = Command::new("z3")
            .args(["-in", "-smt2", &format!("-T:{}", GUARD.as_secs()), "-memory:1500"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("cannot run `z3`: {e}. Install it and put it on PATH"))?;
        let input = child.stdin.take();
        let output = BufReader::new(child.stdout.take().ok_or_else(|| "z3 has no stdout".to_owned())?);
        let (answers, lines) = channel();
        std::thread::spawn(move || {
            for line in output.lines().map_while(Result::ok) {
                if answers.send(line.trim().to_owned()).is_err() {
                    break;
                }
            }
        });
        Ok(Solver { child, input, lines, guard, counted: 0, written: 0, answered: "" })
    }

    /// Whether the `z3` on PATH answers as this protocol needs.
    pub fn probe(guard: Instant) -> Result<(), Halt> {
        let mut solver = Solver::start(guard)?;
        solver.send("(set-option :rlimit 1000)\n(check-sat)\n(get-info :rlimit)\n")?;
        solver.flush()?;
        solver.input = None;
        match solver.line()?.as_str() {
            "sat" => solver.count().map(drop),
            other => Err(Halt::Failed(format!("unexpected z3 answer: {other}"))),
        }
    }

    /// Forgets everything asserted and learned, so the next answers do not depend on earlier ones.
    pub fn reset(&mut self) -> Result<(), Halt> {
        self.send("(reset)\n(get-info :rlimit)\n")?;
        self.flush()?;
        self.counted = self.count()?;
        Ok(())
    }

    pub fn send(&mut self, text: &str) -> Result<(), Halt> {
        self.written += text.len() as u64;
        let input = self.input.as_mut().ok_or_else(|| "z3 has no stdin".to_owned())?;
        input.write_all(text.as_bytes()).map_err(|e| self.stopped(&e.to_string()))
    }

    fn flush(&mut self) -> Result<(), Halt> {
        let input = self.input.as_mut().ok_or_else(|| "z3 has no stdin".to_owned())?;
        input.flush().map_err(|e| self.stopped(&e.to_string()))
    }

    fn stopped(&self, why: &str) -> Halt {
        if Instant::now() > self.guard { Halt::Clock } else { Halt::Failed(format!("z3 stopped: {why}")) }
    }

    fn line(&mut self) -> Result<String, Halt> {
        let left = self.guard.saturating_duration_since(Instant::now());
        self.lines.recv_timeout(left).map_err(|e| match e {
            RecvTimeoutError::Timeout => Halt::Clock,
            RecvTimeoutError::Disconnected => self.stopped("no answer"),
        })
    }

    fn count(&mut self) -> Result<u64, Halt> {
        let line = self.line()?;
        let count = line.strip_prefix("(:rlimit ").and_then(|l| l.strip_suffix(')')).and_then(|n| n.trim().parse().ok());
        count.ok_or_else(|| Halt::Failed(format!("unexpected z3 answer: {line}")))
    }

    /// The numbers `n` of the assertions named `h{n}` that the last answer, `unsat`, rests on. None
    /// if it came from a tactic that does not say.
    pub fn core(&mut self) -> Result<Option<Vec<usize>>, Halt> {
        if self.answered != LADDER[0].0 {
            return Ok(None);
        }
        self.send("(get-unsat-core)\n")?;
        self.flush()?;
        let line = self.line()?;
        let names = line.strip_prefix('(').and_then(|l| l.strip_suffix(')'));
        let names = names.ok_or_else(|| Halt::Failed(format!("unexpected z3 answer: {line}")))?;
        Ok(names.split_whitespace().map(|n| n.strip_prefix('h').and_then(|n| n.parse().ok())).collect())
    }

    pub fn check(&mut self, meter: &Meter) -> Result<Verdict, Halt> {
        meter.charge(std::mem::take(&mut self.written))?;
        for (command, most) in LADDER {
            self.send(&format!("(set-option :rlimit {most})\n{command}\n(get-info :rlimit)\n"))?;
            self.flush()?;
            let verdict = match self.line()?.as_str() {
                "sat" => Verdict::Sat,
                "unsat" => Verdict::Unsat,
                "unknown" => Verdict::Unknown,
                gave_up if gave_up.starts_with("(error \"tactic failed") => Verdict::Unknown,
                other => return Err(Halt::Failed(format!("unexpected z3 answer: {other}"))),
            };
            let before = self.counted;
            self.counted = self.count()?;
            meter.charge(self.counted.saturating_sub(before))?;
            if verdict != Verdict::Unknown {
                self.answered = command;
                return Ok(verdict);
            }
        }
        Ok(Verdict::Unknown)
    }

    /// The value of each term in the last model, as Z3 writes it.
    pub fn values(&mut self, terms: &[String]) -> Result<Vec<String>, Halt> {
        if terms.is_empty() {
            return Ok(Vec::new());
        }
        self.send(&format!("(get-value ({}))\n(echo \"end\")\n", terms.join(" ")))?;
        self.flush()?;
        let mut text = String::new();
        loop {
            let line = self.line()?;
            if line == "end" {
                break;
            }
            text.push_str(&line);
            text.push(' ');
        }
        let out: Vec<String> = pairs(&text).into_iter().collect();
        if out.len() == terms.len() { Ok(out) } else { Err(Halt::Failed(format!("unexpected z3 model: {text}"))) }
    }
}

impl Drop for Solver {
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

fn pairs(text: &str) -> Vec<String> {
    let bytes = text.as_bytes();
    let mut out = Vec::new();
    let (mut depth, mut starts) = (0, Vec::new());
    let mut k = 0;
    while k < bytes.len() {
        match bytes[k] {
            b'(' => {
                depth += 1;
                if depth == 3 {
                    starts.push(k);
                }
            }
            b')' => {
                depth -= 1;
                if depth == 2 {
                    starts.push(k + 1);
                } else if depth == 1 {
                    if let [.., from, to] = starts.as_slice() {
                        out.push(text[*from..*to].to_owned());
                    }
                    starts.clear();
                }
            }
            b' ' => {}
            _ if depth == 2 => {
                let from = k;
                while k < bytes.len() && !matches!(bytes[k], b' ' | b'(' | b')') {
                    k += 1;
                }
                starts.extend([from, k]);
                continue;
            }
            _ => {}
        }
        k += 1;
    }
    out
}

/// A bit-vector or Boolean value as a number.
pub fn number(text: &str) -> Option<u64> {
    match text {
        "true" => return Some(1),
        "false" => return Some(0),
        _ => {}
    }
    if let Some(hex) = text.strip_prefix("#x") {
        return u64::from_str_radix(hex, 16).ok();
    }
    text.strip_prefix("#b").and_then(|bits| u64::from_str_radix(bits, 2).ok())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn values_are_read_from_nested_answers() {
        let text = "((v1 #x0a) ((select v2 #x00) true) (v3 ((as const (Array A B)) #b1)))";
        assert_eq!(pairs(text), ["#x0a", "true", "((as const (Array A B)) #b1)"]);
        assert_eq!(number("#x0a"), Some(10));
    }

    #[test]
    fn a_total_above_the_limit_halts_in_every_order() {
        let guard = Instant::now() + GUARD;
        for order in [[5, 1, 3], [1, 3, 5], [3, 5, 1]] {
            let within = Meter::new(9, guard);
            assert!(order.iter().all(|w| within.charge(*w).is_ok()));
            let beyond = Meter::new(8, guard);
            assert!(order.iter().any(|w| beyond.charge(*w) == Err(Halt::Work)));
            assert_eq!(beyond.spent(), 8);
        }
        assert_eq!(Meter::new(9, Instant::now() - Duration::from_secs(1)).charge(1), Err(Halt::Clock));
        assert!(Halt::Clock.to_string().starts_with("undecided: ") && Halt::Work.to_string().starts_with("cannot prove: "));
    }
}
