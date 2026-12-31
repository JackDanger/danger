//! A conversation with z3 that starts it only for a question whose answer is not known.

use std::collections::VecDeque;
use std::io::{BufRead as _, BufReader, Write as _};
use std::process::{Child, ChildStdin, Stdio};
use std::sync::mpsc::{channel, Receiver, RecvTimeoutError, Sender};
use std::sync::{Condvar, Mutex, OnceLock, PoisonError};
use std::time::Instant;

use super::answers::{self, Shelf, Use, OF_Z3, SLOW};
use super::{hang_guard, pairs, Halt};

pub(super) struct Talk {
    process: Option<Process>,
    options: Vec<String>,
    /// Names the z3 program.
    z3: String,
    /// Everything said since the last reset, of which the process has read `sent` bytes and `asked`
    /// went into `key`.
    text: String,
    sent: usize,
    asked: usize,
    key: String,
    /// What is left of a known answer.
    known: VecDeque<String>,
    /// The answer that the process should give, if there is a known one.
    expected: Option<Vec<String>>,
    /// The lines of this answer read so far.
    heard: Vec<String>,
    /// Known answers that the process gives again once it reads the questions.
    owed: Vec<Answer>,
    /// Whether z3 had to be asked since nothing was kept.
    pub missed: bool,
    /// Whether the last question went to the process, and when.
    pub put: bool,
    since: Instant,
    /// Held while the process works on a question.
    turn: Option<Turn>,
}

#[derive(Clone)]
enum Answer {
    Lines(Vec<String>),
    /// The values of a model, without the terms that Z3 repeats before each.
    Values(Vec<String>),
}

/// One of as many processes at work as there are processors. More of them would only slow each other.
struct Turn;

static WORKING: (Mutex<usize>, Condvar) = (Mutex::new(0), Condvar::new());

impl Turn {
    fn take() -> Turn {
        static MOST: OnceLock<usize> = OnceLock::new();
        let most = *MOST.get_or_init(|| std::thread::available_parallelism().map_or(4, Into::into));
        let working = WORKING.0.lock().unwrap_or_else(PoisonError::into_inner);
        *WORKING.1.wait_while(working, |n| *n >= most).unwrap_or_else(PoisonError::into_inner) += 1;
        Turn
    }
}

impl Drop for Turn {
    fn drop(&mut self) {
        *WORKING.0.lock().unwrap_or_else(PoisonError::into_inner) -= 1;
        WORKING.1.notify_one();
    }
}

enum Backend {
    External {
        child: Child,
        /// None once nothing more will be said.
        input: Option<ChildStdin>,
        /// Dropped once the child is reaped.
        _watched: danger_rt::lifeline::Watched,
    },
    /// Zero-IPC in-process pure-`.dg` Z3 session (`DANGER_Z3=builtin`).
    Builtin(Option<Sender<String>>),
}

impl Backend {
    fn send(&mut self, text: &str) -> Result<(), String> {
        match self {
            Backend::External { input, .. } => {
                let stdin = input.as_mut().ok_or_else(|| "z3 was told that nothing follows".to_owned())?;
                stdin.write_all(text.as_bytes()).and_then(|()| stdin.flush()).map_err(|e| e.to_string())
            }
            Backend::Builtin(tx) => {
                let tx = tx.as_ref().ok_or_else(|| "z3 was told that nothing follows".to_owned())?;
                tx.send(text.to_owned()).map_err(|e| e.to_string())
            }
        }
    }

    fn close(&mut self) {
        match self {
            Backend::External { input, .. } => *input = None,
            Backend::Builtin(tx) => *tx = None,
        }
    }
}

struct Process {
    backend: Backend,
    lines: Receiver<String>,
    started: Instant,
    /// How many conversations it had before this one.
    reused: usize,
    /// Every setting it was told, in order, but for the work limit that each question sets itself.
    settings: String,
    /// Whether everything it was asked is answered, and each answer was read to its end.
    idle: bool,
}

impl Drop for Process {
    fn drop(&mut self) {
        if let Backend::External { child, .. } = &mut self.backend {
            let _ = child.kill();
            let _ = child.wait();
        }
    }
}

/// Processes that forgot what they were asked, oldest first.
static SPARE: Mutex<Vec<Process>> = Mutex::new(Vec::new());
const SPARES: usize = 16;
/// How often a process begins again, and after how much text at most: one that was told much keeps
/// more memory than a new one takes.
const REUSED: usize = 1000;
const LITTLE: usize = 1 << 18;
const FORGOT: &str = "forgot";

/// The settings in `text` that outlast a `(reset)`.
fn settings(text: &str) -> String {
    text.lines().filter(|l| l.starts_with("(set-option ") && !l.starts_with("(set-option :rlimit ")).collect()
}

/// Up to how many free bytes a solver keeps.
const KEPT: &str = "536870912";

impl Process {
    /// A process that answers a conversation that begins with `text` as a new one does. A `(reset)`
    /// takes half the time of a start, and restarts z3's count of work too. Only settings
    /// such as `:produce-unsat-cores` outlast it, so a spare one must have been told the same.
    fn take(options: &[String], text: &str, guard: Instant) -> Result<Process, String> {
        let wanted = settings(text);
        loop {
            let spare = {
                let mut all = SPARE.lock().unwrap_or_else(PoisonError::into_inner);
                // It ends by itself this long after its start, which must not cut this one short.
                let fits = |p: &Process| p.settings == wanted && p.started + hang_guard() >= guard;
                all.iter().rposition(fits).map(|n| all.remove(n))
            };
            let Some(mut spare) = spare else { return Process::start(options) };
            if spare.lines.recv_timeout(guard.saturating_duration_since(Instant::now())).is_ok_and(|l| l == FORGOT) {
                spare.reused += 1;
                return Ok(spare);
            }
        }
    }

    /// Lets another conversation have the process once it forgot this one, of `sent` bytes.
    fn spare(mut self, sent: usize) {
        if !self.idle || self.reused >= REUSED || sent > LITTLE {
            return;
        }
        if self.backend.send(&format!("(reset)\n(echo \"{FORGOT}\")\n")).is_err() {
            return;
        }
        let mut all = SPARE.lock().unwrap_or_else(PoisonError::into_inner);
        all.push(self);
        let oldest = (all.len() > SPARES).then(|| all.remove(0));
        drop(all);
        drop(oldest);
    }

    fn start(options: &[String]) -> Result<Process, String> {
        if crate::formal::z3::is_builtin() {
            let (tx_in, rx_in) = channel::<String>();
            let (answers, lines) = channel::<String>();
            std::thread::spawn(move || {
                let mut session = super::z3_dg::solver::Session::new();
                for chunk in rx_in {
                    match session.eval_script(&chunk) {
                        Ok(replies) => {
                            for reply in replies {
                                for line in reply.lines() {
                                    if answers.send(line.trim().to_owned()).is_err() {
                                        return;
                                    }
                                }
                            }
                        }
                        Err(err) => {
                            if answers.send(format!("(error \"{}\")", err.replace('"', "'"))).is_err() {
                                return;
                            }
                        }
                    }
                    if session.is_exited() {
                        break;
                    }
                }
            });
            return Ok(Process {
                backend: Backend::Builtin(Some(tx_in)),
                lines,
                started: Instant::now(),
                reused: 0,
                settings: String::new(),
                idle: true,
            });
        }
        let failed = |e| {
            super::CUT.store(true, std::sync::atomic::Ordering::Relaxed);
            format!("cannot run `z3`: {e}. Install it and put it on PATH")
        };
        // One that gives its memory back after each question spends a tenth of a check on getting it again.
        let kept = [("MALLOC_TRIM_THRESHOLD_", KEPT), ("MALLOC_MMAP_THRESHOLD_", KEPT), ("MALLOC_TOP_PAD_", "16777216")];
        let mut child = crate::formal::z3::command().args(options).envs(kept).stdin(Stdio::piped()).stdout(Stdio::piped()).stderr(Stdio::null()).spawn().map_err(failed)?;
        let watched = danger_rt::lifeline::watch(&child);
        let input = child.stdin.take();
        let output = BufReader::new(child.stdout.take().expect("the output is piped"));
        let (answers, lines) = channel();
        std::thread::spawn(move || {
            for line in output.lines().map_while(Result::ok) {
                if answers.send(line.trim().to_owned()).is_err() {
                    break;
                }
            }
        });
        Ok(Process {
            backend: Backend::External { child, input, _watched: watched },
            lines,
            started: Instant::now(),
            reused: 0,
            settings: String::new(),
            idle: true,
        })
    }
}

fn stopped(guard: Instant, why: &str) -> Halt {
    super::CUT.store(true, std::sync::atomic::Ordering::Relaxed);
    if Instant::now() > guard { Halt::Clock } else { Halt::Failed(format!("z3 stopped: {why}")) }
}

/// Names answers that have one line for each value. Danger once kept the words of z3 for them.
const VALUES: &str = "a line for each value";

impl Talk {
    pub fn new() -> Result<Self, Halt> {
        let options = vec!["-in".to_owned(), "-smt2".into(), format!("-T:{}", hang_guard().as_secs()), "-memory:1500".into()];
        let named = crate::formal::z3::program().and_then(|z3| answers::name(&z3, &options));
        let process = if named.is_some() { None } else { Some(Process::start(&options)?) };
        let z3 = named.unwrap_or_default();
        Ok(Talk { process, options, key: z3.clone(), z3, text: String::new(), sent: 0, asked: 0, known: VecDeque::new(), expected: None, heard: Vec::new(), owed: Vec::new(), missed: false, put: false, since: Instant::now(), turn: None })
    }

    /// Begins again with a process that answers as a new one does, so that no answer depends on what
    /// was asked before, and so on which worker asked.
    pub fn reset(&mut self) {
        if let Some(process) = self.process.take() {
            process.spare(self.sent);
        }
        self.turn = None;
        self.text.clear();
        (self.sent, self.asked) = (0, 0);
        self.key.clone_from(&self.z3);
        self.known.clear();
        self.owed.clear();
        self.heard.clear();
    }

    /// Whether another conversation had the process before.
    #[cfg(test)]
    pub fn reused(&self) -> bool {
        self.process.as_ref().is_some_and(|p| p.reused > 0)
    }

    /// Asks z3 everything from here on.
    #[cfg(test)]
    pub fn forget_answers(&mut self) {
        self.z3.clear();
        self.key.clear();
    }

    pub fn write(&mut self, text: &str) {
        self.text.push_str(text);
    }

    /// Ends a question.
    pub fn ask(&mut self, guard: Instant) -> Result<(), Halt> {
        self.put(guard, Answer::Lines)
    }

    fn put(&mut self, guard: Instant, answer: fn(Vec<String>) -> Answer) -> Result<(), Halt> {
        self.key = answers::key(&self.key, &self.text[self.asked..]);
        self.asked = self.text.len();
        self.heard.clear();
        self.known.clear();
        self.put = false;
        let used = if self.z3.is_empty() { Use::Off } else { answers::wanted() };
        self.expected = if used == Use::Off { None } else { answers::find(&self.key, &OF_Z3) };
        if used == Use::On {
            if let Some(lines) = &self.expected {
                self.owed.push(answer(lines.clone()));
                self.known = lines.iter().cloned().collect();
                return Ok(());
            }
        }
        self.missed |= used == Use::On;
        let process = match &mut self.process {
            Some(process) => process,
            none => none.insert(Process::take(&self.options, &self.text, guard)?),
        };
        if !process.idle {
            return Err(stopped(guard, "its last answer was not understood, and the rest of it would be read as the next"));
        }
        self.turn = Some(Turn::take());
        self.since = Instant::now();
        let rest = &self.text[self.sent..];
        process.idle = false;
        self.put = true;
        if process.reused == 0 || self.sent > 0 {
            process.settings.push_str(&settings(rest));
        }
        process.backend.send(rest).map_err(|e| stopped(guard, &e))?;
        self.sent = self.text.len();
        for k in 0..self.owed.len() {
            match self.owed[k].clone() {
                Answer::Lines(lines) => lines.iter().try_for_each(|line| differ(line, &self.hear(guard)?))?,
                Answer::Values(values) => differ(&values.join(" "), &pairs(&self.model(guard)?).join(" "))?,
            }
        }
        self.owed.clear();
        Ok(())
    }

    /// Tells z3 that nothing follows, so that it ends.
    pub fn close(&mut self) {
        if let Some(process) = &mut self.process {
            process.backend.close();
        }
    }

    fn hear(&mut self, guard: Instant) -> Result<String, Halt> {
        let process = self.process.as_ref().ok_or_else(|| "z3 was not asked".to_owned())?;
        let heard = process.lines.recv_timeout(guard.saturating_duration_since(Instant::now())).map_err(|e| match e {
            RecvTimeoutError::Timeout => {
                super::CUT.store(true, std::sync::atomic::Ordering::Relaxed);
                Halt::Clock
            }
            RecvTimeoutError::Disconnected => stopped(guard, "no answer"),
        });
        if self.owed.is_empty() || heard.is_err() {
            self.turn = None;
        }
        heard
    }

    pub fn line(&mut self, guard: Instant) -> Result<String, Halt> {
        if let Some(line) = self.known.pop_front() {
            return Ok(line);
        }
        let line = self.hear(guard)?;
        self.heard.push(line.clone());
        Ok(line)
    }

    /// Reads what Z3 says of a model up to a line that says `end`.
    fn model(&mut self, guard: Instant) -> Result<String, Halt> {
        let mut text = String::new();
        loop {
            let line = self.hear(guard)?;
            if line == "end" {
                return Ok(text);
            }
            text.push_str(&line);
            text.push(' ');
        }
    }

    /// Ends a question for the values of `count` terms, and reads them.
    pub fn values(&mut self, guard: Instant, count: usize) -> Result<Vec<String>, Halt> {
        self.key = answers::key(&self.key, VALUES);
        self.put(guard, Answer::Values)?;
        if !self.known.is_empty() {
            return Ok(std::mem::take(&mut self.known).into());
        }
        let said = self.model(guard)?;
        self.heard = pairs(&said);
        if self.heard.len() != count {
            return Err(Halt::Failed(format!("unexpected z3 model of {count} terms: {}", said.chars().take(400).collect::<String>())));
        }
        self.understood()?;
        Ok(std::mem::take(&mut self.heard))
    }

    /// Says that the answer was read to its end and understood. Only such an answer is kept.
    pub fn understood(&mut self) -> Result<(), Halt> {
        if let (true, Some(process)) = (std::mem::take(&mut self.put), &mut self.process) {
            process.idle = true;
        }
        if self.heard.is_empty() || self.z3.is_empty() {
            return Ok(());
        }
        match &self.expected {
            Some(before) => differ(&before.join(" "), &self.heard.join(" ")),
            None => {
                if answers::wanted() != Use::Off {
                    let shelf = if self.since.elapsed() < SLOW { Shelf::Usual } else { Shelf::Slow };
                    answers::keep(&self.key, shelf, &self.heard);
                }
                Ok(())
            }
        }
    }
}

/// Fails if z3 does not repeat itself, since then no kept answer can be trusted.
fn differ(before: &str, now: &str) -> Result<(), Halt> {
    if before == now {
        return Ok(());
    }
    assert!(answers::wanted() != Use::Verify, "z3 answered {now:?} to a question that it answered {before:?} before");
    Err(Halt::Failed(format!("z3 answered {now:?} to a question that it answered {before:?} before. Set DANGER_PROVE_ANSWERS=off, and report this")))
}
