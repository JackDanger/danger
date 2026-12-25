//! One incremental Z3 process with a strict line protocol: anything but an exact verdict is a
//! failure, and the process carries its own wall-clock limit.

use std::io::{BufRead as _, BufReader, Write as _};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc::{channel, Receiver};
use std::time::Duration;

const WALL_SECS: u32 = 90;
const QUERY_MS: u32 = 1500;
/// Bit-blasting settles the many order facts over 64-bit words that stall the default solver, which
/// arrays need.
const CHECK: &str = "(check-sat-using (or-else (try-for (then simplify propagate-values solve-eqs simplify bit-blast sat) 4000) smt))\n";
/// How long any one answer may take, parsing included.
const ANSWER: Duration = Duration::from_secs(10);

pub struct Solver {
    child: Child,
    input: ChildStdin,
    lines: Receiver<String>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    Sat,
    Unsat,
    Unknown,
}

impl Solver {
    pub fn start() -> Result<Self, String> {
        let mut child = Command::new("z3")
            .args(["-in", "-smt2", &format!("-T:{WALL_SECS}"), "-memory:1500"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .map_err(|e| format!("cannot run `z3`: {e}. Install it and put it on PATH"))?;
        let input = child.stdin.take().ok_or("z3 has no stdin")?;
        let output = BufReader::new(child.stdout.take().ok_or("z3 has no stdout")?);
        let (answers, lines) = channel();
        std::thread::spawn(move || {
            for line in output.lines().map_while(Result::ok) {
                if answers.send(line.trim().to_owned()).is_err() {
                    break;
                }
            }
        });
        let mut solver = Solver { child, input, lines };
        solver.send(&format!("(set-option :timeout {QUERY_MS})\n(echo \"ready\")\n"))?;
        match solver.line()?.as_str() {
            "ready" => Ok(solver),
            other => Err(format!("unexpected z3 answer: {other}")),
        }
    }

    pub fn send(&mut self, text: &str) -> Result<(), String> {
        self.input.write_all(text.as_bytes()).map_err(|e| format!("z3 stopped: {e}"))
    }

    fn line(&mut self) -> Result<String, String> {
        self.input.flush().map_err(|e| format!("z3 stopped: {e}"))?;
        self.lines.recv_timeout(ANSWER).map_err(|_| "z3 stopped before it answered".into())
    }

    pub fn check(&mut self) -> Result<Verdict, String> {
        self.send(CHECK)?;
        match self.line()?.as_str() {
            "sat" => Ok(Verdict::Sat),
            "unsat" => Ok(Verdict::Unsat),
            "unknown" | r#"(error "tactic failed: canceled")"# => Ok(Verdict::Unknown),
            other => Err(format!("unexpected z3 answer: {other}")),
        }
    }

    /// The value of each term in the last model, as Z3 writes it.
    pub fn values(&mut self, terms: &[String]) -> Result<Vec<String>, String> {
        if terms.is_empty() {
            return Ok(Vec::new());
        }
        self.send(&format!("(get-value ({}))\n(echo \"end\")\n", terms.join(" ")))?;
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
        if out.len() == terms.len() { Ok(out) } else { Err(format!("unexpected z3 model: {text}")) }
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
    #[test]
    fn values_are_read_from_nested_answers() {
        let text = "((v1 #x0a) ((select v2 #x00) true) (v3 ((as const (Array A B)) #b1)))";
        assert_eq!(super::pairs(text), ["#x0a", "true", "((as const (Array A B)) #b1)"]);
        assert_eq!(super::number("#x0a"), Some(10));
    }
}
