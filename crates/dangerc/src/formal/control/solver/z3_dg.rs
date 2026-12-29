//! Pure-Danger (`.dg`) Z3 SMT solver implementation compiled directly into `dangerc` via `build.rs`.
//! Every module below is written in pure Danger (`.dg`) with formal `spec`/`invariant`/`expect`
//! models alongside the executable solver implementation.

pub mod big {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/big.rs"));
}

pub mod sat {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/sat.rs"));
}

pub mod smt2 {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/smt2.rs"));
}

pub mod euf {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/euf.rs"));
}

pub mod lia {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/lia.rs"));
}

pub mod bv {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/bv.rs"));
}

pub mod adt_str {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/adt_str.rs"));
}

pub mod quant {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/quant.rs"));
}

pub mod tactics {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/tactics.rs"));
}

pub mod solver {
    include!(concat!(env!("OUT_DIR"), "/z3_dg/solver.rs"));
}

pub use solver::Session;

/// Drop-in `danger z3` CLI entry point (`--version`, `-smt2`, `-in`, or `FILE.smt2`),
/// powered 100% by the pure-Danger (`.dg`) Z3 engine.
pub fn cli_main(args: &[String]) -> Result<(), String> {
    use std::io::{BufRead as _, Write as _};

    let mut read_stdin = false;
    let mut files: Vec<String> = Vec::new();
    for arg in args {
        match arg.as_str() {
            "--version" | "-version" => {
                println!("Z3 version 5.5.0 - 64 bit (danger-z3-dg)");
                return Ok(());
            }
            "-in" | "-smt2" => {
                if arg == "-in" {
                    read_stdin = true;
                }
            }
            a if a.starts_with('-') || a.contains('=') => {}
            file => files.push(file.to_owned()),
        }
    }

    let mut session = Session::new();
    let stdout = std::io::stdout();
    let mut out = stdout.lock();

    if !files.is_empty() && !read_stdin {
        for path in &files {
            let text = std::fs::read_to_string(path).map_err(|e| format!("cannot read {path}: {e}"))?;
            let replies = session.eval_script(&text)?;
            for line in replies {
                writeln!(out, "{line}").map_err(|e| e.to_string())?;
            }
        }
        out.flush().map_err(|e| e.to_string())?;
        return Ok(());
    }

    // Streaming SMT-LIB2 REPL on stdin, executing each complete balanced S-expression immediately.
    let stdin = std::io::stdin();
    let mut buf = String::new();
    let mut depth: i64 = 0;
    let mut in_str = false;
    let mut in_quote = false;
    for line_res in stdin.lock().lines() {
        let line = line_res.map_err(|e| e.to_string())?;
        let mut chars = line.chars().peekable();
        while let Some(ch) = chars.next() {
            if !in_str && !in_quote && ch == ';' {
                break;
            }
            if !in_quote && ch == '"' {
                if in_str && chars.peek() == Some(&'"') {
                    buf.push(ch);
                    buf.push(chars.next().unwrap());
                    continue;
                }
                in_str = !in_str;
            } else if !in_str && ch == '|' {
                in_quote = !in_quote;
            } else if !in_str && !in_quote {
                if ch == '(' {
                    depth += 1;
                } else if ch == ')' {
                    depth -= 1;
                }
            }
            buf.push(ch);
        }
        buf.push('\n');
        if depth <= 0 && !in_str && !in_quote && !buf.trim().is_empty() {
            let chunk = std::mem::take(&mut buf);
            depth = 0;
            match session.eval_script(&chunk) {
                Ok(replies) => {
                    for reply in replies {
                        writeln!(out, "{reply}").map_err(|e| e.to_string())?;
                    }
                    out.flush().map_err(|e| e.to_string())?;
                }
                Err(err) => {
                    writeln!(out, "(error \"{}\")", err.replace('"', "'")).map_err(|e| e.to_string())?;
                    out.flush().map_err(|e| e.to_string())?;
                }
            }
            if session.is_exited() {
                break;
            }
        }
    }
    Ok(())
}
