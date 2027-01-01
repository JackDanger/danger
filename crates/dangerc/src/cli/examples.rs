use crate::home::Home;
use std::ffi::OsString;
use std::fs;
use std::io::{self, Write};
use std::path::{Path, PathBuf};

fn bundled() -> Result<Vec<PathBuf>, String> {
    let root = Home::find()?.root;
    let folder = root.join("examples");
    let mut files = Vec::new();
    if folder.is_dir() {
        for entry in
            fs::read_dir(&folder).map_err(|e| format!("cannot read {}: {e}", folder.display()))?
        {
            let path = entry.map_err(|e| e.to_string())?.path();
            if path.extension().is_some_and(|ext| ext == "dg") && path.is_file() {
                files.push(path);
            }
        }
    }
    let counter = root.join("bench/agent/counter/counter.dg");
    if !folder.join("counter.dg").is_file() && counter.is_file() {
        files.push(counter);
    }
    files.sort_by(|a, b| a.file_name().cmp(&b.file_name()));
    if files.is_empty() {
        return Err(format!(
            "no examples in {}. Check DANGER_HOME with `danger doctor`.",
            folder.display()
        ));
    }
    Ok(files)
}

pub(crate) fn find(name: &str) -> Result<PathBuf, String> {
    let name = name.strip_suffix(".dg").unwrap_or(name);
    bundled()?
        .into_iter()
        .find(|p| p.file_stem().is_some_and(|s| s == name))
        .ok_or_else(|| {
            format!("unknown example `{name}`. Run `danger example` to list available models.")
        })
}

pub(super) fn run(args: &[OsString]) -> Result<(), String> {
    let Some((name, options)) = args.split_first() else {
        println!("Bundled models\n");
        let files = bundled()?;
        let names: Vec<String> = files.iter().map(|f| f.file_stem().unwrap_or_default().to_string_lossy().into_owned()).collect();
        let width = names.iter().map(|n| n.chars().count()).max().unwrap_or(0);
        for (name, file) in names.iter().zip(&files) {
            println!("  {name:<width$}  {}", shows(name, &fs::read_to_string(file).unwrap_or_default()));
        }
        println!("\nSave and test a model\n  danger example counter -o counter.dg\n  danger test counter.dg\n\nThe language on one page\n  danger help language");
        return Ok(());
    };
    let file = find(&name.to_string_lossy())?;
    if matches!(options,[flag] if flag=="--path") {
        println!("{}", file.display());
        return Ok(());
    }
    // Saving or piping a bundled network example must leave a standalone model.
    // --path above still names the original with its shared Rust module.
    let bytes = if matches!(file.file_stem().and_then(|s| s.to_str()), Some("gst_link" | "byzantine_multicast")) {
        let source = fs::read_to_string(&file).map_err(|e| format!("cannot read {}: {e}", file.display()))?;
        let helper = file.with_file_name("network").join("adversary.rs");
        let body = fs::read_to_string(&helper).map_err(|e| format!("cannot read {}: {e}", helper.display()))?;
        source.replace("\r\n", "\n").replace("#[path = \"network/adversary.rs\"]\nmod network;", &format!("mod network {{\n{body}\n}}")).into_bytes()
    } else {
        fs::read(&file).map_err(|e| format!("cannot read {}: {e}", file.display()))?
    };
    match options {
        [] => match io::stdout().write_all(&bytes) {
            Err(e) if e.kind() != io::ErrorKind::BrokenPipe => return Err(e.to_string()),
            _ => {}
        },
        [flag, path] if flag == "--output" || flag == "-o" => {
            let path = Path::new(path);
            let mut out = fs::File::create_new(path).map_err(|e| {
                if e.kind() == io::ErrorKind::AlreadyExists {
                    format!(
                        "{} already exists. Choose a new file with -o.",
                        path.display()
                    )
                } else {
                    format!("cannot create {}: {e}", path.display())
                }
            })?;
            out.write_all(&bytes)
                .map_err(|e| format!("cannot write {}: {e}", path.display()))?;
            eprintln!("Created {}", path.display());
            if file.file_stem().is_some_and(|stem| stem == "counter") {
                if let Some(display) = path
                    .to_str()
                    .filter(|s| !s.chars().any(char::is_control) && !s.starts_with('-'))
                {
                    let target = super::shell_arg(display);
                    eprintln!("Check the atomic counter, then replay the lost update with");
                    eprintln!("  danger check {target}\n  danger check {target} --variant racy");
                    eprintln!("The second command should fail. Run `danger test {target}` to verify both outcomes.");
                }
            }
        }
        _ => return Err("usage: danger example [NAME] [--path | -o FILE]".into()),
    }
    Ok(())
}

/// What a bundled example shows, in a line. One without a line in [`describe`] says it in its opening comment.
fn shows(name: &str, source: &str) -> String {
    if let Some(line) = describe(name) {
        return line.to_owned();
    }
    let opening: Vec<&str> = source.lines().map_while(|l| l.strip_prefix("//")).map(str::trim).take_while(|l| !l.is_empty()).collect();
    let opening = opening.join(" ");
    let sentence = opening.split_once(". ").map_or(opening.as_str(), |(first, _)| first);
    let clause = sentence.split_once(": ").map_or(sentence, |(first, _)| first);
    clause.trim_end_matches('.').to_owned()
}

fn describe(name: &str) -> Option<&'static str> {
    Some(match name {
        "alternating_bit" => "Reliable delivery over a lossy channel",
        "bank" => "Transfers between accounts, each with its own lock",
        "byzantine_multicast" => "Authenticated voting under partial synchrony",
        "counter" => "Atomic increments and a lost update",
        "crash_epochs" => "Acknowledged writes that must outlive a server crash",
        "epoch_reclamation" => "Concurrent memory reclamation",
        "even" => "The smallest proof: a byte that stays even",
        "fairness_probe" => "A process that starves at a lock held only briefly",
        "fault_queue" => "Fault adversaries: late writes, a session loss and partial deletes",
        "gst_link" => "Retry before stabilization and bounded delivery afterward",
        "gzippy_ring" => "A bounded ring for parallel compression",
        "host_locks" => "A server's lock order, partition locks, lanes and blocking requests",
        "lemma_decomposition" => "A claim that needs a helper lemma",
        "linear_counter" => "A shared counter that behaves like a sequential one",
        "linear_queue" => "A two-slot queue whose calls take effect one at a time",
        "linear_repeated" => "Repeated calls that act as if they came one at a time",
        "mpmc_queue" => "A queue with multiple producers and consumers",
        "network_rounds" => "Two-round authenticated Byzantine voting with a spec mailbox",
        "paxos" => "Agreement in single-decree Paxos",
        "peterson" => "Mutual exclusion and starvation",
        "postgres_deadlock" => "PostgreSQL's deadlock detector",
        "postgres_fastpath" => "PostgreSQL's fast-path locks",
        "postgres_group" => "PostgreSQL's group locking",
        "postgres_lmgr" => "PostgreSQL's lock manager",
        "postgres_releaseprocess" => "PostgreSQL's release of every lock when a process exits",
        "quorum_ack" => "Late replies, replayed from a log with --trace",
        "redo_log" => "A redo record that keeps a credit through a power failure",
        "s3_cleanup" => "A sweep that goes on after a failure",
        "schedule" => "Depth and work of a bounded fanout, with a serial variant",
        "server_slice" => "Lanes, partition locks and an inline callback, proved for every size",
        "stale_generation" => "A late release of a lock, replayed from a log",
        "termination" => "Distributed termination detection",
        "three_counters" => "A search too large for memory (16 million states)",
        "two_phase_commit" => "All commit or all abort, proved with lemmas about messages",
        "unwind_linear" => "Linear resources during unwinding (experimental)",
        "unwind_worker" => "Worker panics and unwinding (experimental)",
        _ => return None,
    })
}

#[cfg(test)]
mod tests {
    #[test]
    fn every_bundled_example_says_what_it_shows() {
        let folder = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples");
        let mut blank = Vec::new();
        for entry in std::fs::read_dir(&folder).unwrap() {
            let path = entry.unwrap().path();
            let name = path.file_stem().unwrap().to_string_lossy().into_owned();
            if path.extension().is_some_and(|e| e == "dg") && super::shows(&name, &std::fs::read_to_string(&path).unwrap()).is_empty() {
                blank.push(name);
            }
        }
        assert!(blank.is_empty(), "start each with a comment that says what it shows: {blank:?}");
    }

    #[test]
    fn an_example_without_a_line_says_what_its_opening_comment_does() {
        let source = "// A queue that holds\n// two writes: one is late. Then more.\n//\n// Usage\nshared x: u8 = 0;\n";
        assert_eq!(super::shows("not_listed", source), "A queue that holds two writes");
        assert_eq!(super::shows("not_listed", "shared x: u8 = 0;\n"), "");
    }
}
