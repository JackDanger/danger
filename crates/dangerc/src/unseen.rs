//! What the MIR explorer passes over, so that its pass proves nothing.
//!
//! A failure it reports is a real run. A pass is withheld in two cases:
//!
//! - It records a process's local together with the process's next operation. A claim that reads a
//!   local therefore never sees the state between the change and that operation.
//! - Coarse steps join `aux` code behind a `lock` region to the release, although another process may
//!   take the lock first. A toolchain that separates them says so in its report, as [`SEPARATES`].

use crate::ast::Program;
use crate::backend::ExploreOutput;
use crate::moments;

/// What the explorer prints if `aux` code behind a release starts a step.
const SEPARATES: &str = "- `aux` code behind an unlock starts a step";

/// Why a pass is withheld, how the explorer comes to miss it, and what to do instead.
pub(crate) struct Withheld {
    pub why: String,
    pub how: &'static str,
    pub next: String,
}

/// What a pass of `program` in `mode` does not cover, if anything.
pub(crate) fn withheld(output: &ExploreOutput, program: &Program, mode: &str) -> Option<Withheld> {
    let elsewhere = !program.unwinds && program.requires_mir_explorer().is_none();
    let default = |otherwise: &str| if elsewhere { "check again without --explorer mir".to_owned() } else { otherwise.to_owned() };
    if let Some((process, local)) = moments::local_in_a_claim(program) {
        return Some(Withheld {
            why: format!("a claim reads `{local}` of `{process}`, and this explorer does not see every value it takes"),
            how: "The MIR explorer records a local only with the process's next operation, so it misses the state before that operation.",
            next: default(&format!("keep `{local}` in `aux` state, and let the claim read that")),
        });
    }
    if mode == "fine" || output.stdout.lines().any(|l| l.trim() == SEPARATES) {
        return None;
    }
    let place = moments::shown_after_a_release(program)?;
    Some(Withheld {
        why: format!("{place} lets another process see what comes behind it, and this toolchain does not"),
        how: "The installed MIR explorer runs that code in the step of the release, although another process may take the lock first.",
        next: default("check again with --fine"),
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn asked(source: &str, mode: &str, said: &str) -> Option<String> {
        let program = crate::parser::parse(crate::lexer::lex(source).unwrap()).unwrap();
        let output = ExploreOutput { exit_code: 0, stdout: said.to_owned(), stderr: String::new(), report: None };
        withheld(&output, &program, mode).map(|w| format!("{}; {}", w.why, w.next))
    }

    const LOCKED: &str = "shared m: Mutex<u8> = 0;\naux flag: bool = false;\n";

    #[test]
    fn code_behind_a_release_that_nobody_can_tell_from_it_keeps_the_pass() {
        for body in [
            "proc p { lock v = m { aux { flag = true; } } }",
            "proc p { let mut n: u8 = 0; lock v = m { n = *v; } n = 1; }",
            "proc p { lock v = m { aux { flag = true; } aux { flag = false; } } lock v = m { } }",
        ] {
            assert_eq!(asked(&format!("{LOCKED}{body}\ninvariant c: true;\n"), "coarse", ""), None, "{body}");
        }
    }

    #[test]
    fn aux_code_behind_a_release_needs_a_toolchain_that_separates_it() {
        let source = format!("{LOCKED}proc p {{ lock v = m {{ aux {{ flag = true; }} }} aux {{ flag = false; }} }}\ninvariant c: true;\n");
        let why = asked(&source, "coarse", "explored 3 states\n").unwrap();
        assert!(why.contains("the release of `lock v = m` at line 3") && why.ends_with("check again without --explorer mir"), "{why}");
        assert_eq!(asked(&source, "fine", ""), None);
        assert_eq!(asked(&source, "coarse", &format!("explored 3 states\n  {SEPARATES}\n")), None);
        assert!(asked(&source, "coarse", &format!("it says {SEPARATES}, or not\n")).is_some());
        let caught = asked(&format!("#![panic(unwind)]\n{source}"), "coarse", "").unwrap();
        assert!(caught.ends_with("check again with --fine"), "{caught}");
    }

    #[test]
    fn a_claim_that_reads_a_local_is_never_passed() {
        let program = |claim: &str| format!("aux g: u8 = 0;\nshared x: u8 = 0;\nproc p[i in 0..2] {{ let a: u8 = 3; store x = 1; }}\n{claim}\n");
        for claim in ["invariant c: p[0].a != 2;", "invariant c: forall q in p { q.a != 2 || x == 0 };", "invariant c: true;\nlemma l: p[1].a < 9;"] {
            for mode in ["coarse", "fine"] {
                let why = asked(&program(claim), mode, SEPARATES).unwrap_or_else(|| panic!("{claim}"));
                assert!(why.contains("reads `a` of `p`"), "{why}");
            }
        }
        for claim in ["invariant c: x < 2;", "invariant c: !p[0].done() || x == 1;", "invariant c: g == 0;"] {
            assert_eq!(asked(&program(claim), "coarse", ""), None, "{claim}");
        }
    }
}
