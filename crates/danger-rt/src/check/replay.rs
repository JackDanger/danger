//! `DANGER_TRACE_JSONL=PATH`: each counterexample a spec's search prints is also written as a
//! `danger replay` trace, one action a line: the first counterexample to PATH, the k-th to PATH.k.
//! Values are written as the trace prints them (`{:?}`), which is JSON for numbers, bools and
//! arrays of them.

use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};

static WRITTEN: AtomicUsize = AtomicUsize::new(0);

pub(super) struct Writer(std::io::BufWriter<std::fs::File>);

impl Writer {
    pub(super) fn open() -> Option<Writer> {
        let path = std::env::var_os("DANGER_TRACE_JSONL")?;
        let k = WRITTEN.fetch_add(1, Ordering::Relaxed) + 1;
        let mut path = std::path::PathBuf::from(path);
        if k > 1 {
            let mut name = path.file_name().unwrap_or_default().to_os_string();
            name.push(format!(".{k}"));
            path.set_file_name(name);
        }
        match std::fs::File::create(&path) {
            Ok(f) => Some(Writer(std::io::BufWriter::new(f))),
            Err(e) => {
                eprintln!("danger: cannot write the replay trace {}: {e}", path.display());
                None
            }
        }
    }

    pub(super) fn step(&mut self, action: &str, args: &[(String, String)], before: Option<&[(String, String)]>, after: &[(String, String)]) {
        let object = |vars: &[(String, String)]| {
            let fields: Vec<String> = vars.iter().filter(|(k, _)| !k.ends_with(".pc")).map(|(k, v)| format!("{k:?}: {v}")).collect();
            format!("{{{}}}", fields.join(", "))
        };
        let args: Vec<&str> = args.iter().map(|(_, v)| v.as_str()).collect();
        let before = before.map(|b| format!(", \"before\": {}", object(b))).unwrap_or_default();
        let line = format!("{{\"action\": {action:?}, \"args\": [{}]{before}, \"after\": {}}}", args.join(", "), object(after));
        if writeln!(self.0, "{line}").and_then(|_| self.0.flush()).is_err() {
            eprintln!("danger: cannot write the replay trace");
        }
    }
}
