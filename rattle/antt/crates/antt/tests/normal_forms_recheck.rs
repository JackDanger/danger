// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Printed normal forms re-check (subject reduction, end to end): EVERY definition of every
//! accept fixture has its β-normal form — everything unfolded, printed by the plain printer —
//! admitted again as a NEW definition at the original's declared type, in the session that holds
//! the fixture. This is what makes the kernel-internal formers that appear only in normal forms
//! (`fcoe`, `tcoe` at indexed sorts; `hcom`/`coe` at stuck types; a `vin` or `box` under binders)
//! honest as input — what the printer writes, the checker reads back at the same type — and it
//! is the corpus-wide form of "typing is preserved by reduction": a definition's normal form has
//! the definition's type. (The fixture gate separately pins some normal forms byte for byte via
//! `-- nf:` sidecars; this test does not read those.) A definition may opt out with a line
//! `-- nf-recheck: skip NAME — reason` in its fixture when its normal form is too large or too deep
//! to re-admit (`grep -r 'nf-recheck: skip' fixtures/accept` lists them).

#[path = "common/core_text.rs"]
mod core_text;

use std::path::{Path, PathBuf};

fn walk(dir: &Path, out: &mut Vec<PathBuf>) {
    for e in std::fs::read_dir(dir).unwrap() {
        let p = e.unwrap().path();
        if p.is_dir() {
            walk(&p, out);
        } else if p.extension().is_some_and(|e| e == "antt") {
            out.push(p);
        }
    }
}

#[test]
fn printed_normal_forms_recheck_at_their_declared_types() {
    antt_terms::with_large_stack(|stack| {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../fixtures/accept");
        let mut files = Vec::new();
        walk(&root, &mut files);
        files.sort();
        let (mut defs, mut rechecked) = (0usize, 0usize);
        let mut failures = String::new();
        for f in &files {
            let src = std::fs::read_to_string(f).unwrap();
            let skipped: Vec<&str> = src
                .lines()
                .filter_map(|l| l.strip_prefix("-- nf-recheck: skip "))
                .filter_map(|l| l.split_whitespace().next())
                .collect();
            // (on this thread's budget: a normal form too deep to read back is then a failure that
            // names its file, below, and not a stack overflow, which names nothing)
            let mut session = core_text::session(stack);
            if let Err(e) = session.load(&src) {
                failures.push_str(&format!("{}: does not load: {e}\n", f.display()));
                continue;
            }
            let names: Vec<(String, String)> = session
                .items()
                .iter()
                .filter_map(|it| match it {
                    antt_text::Item::Def(d) => {
                        let def = session
                            .globals()
                            .def(*d)
                            .expect("an admitted item is known");
                        // (a proposition symbol's declaration is no term: it has no normal form)
                        if matches!(def.body, antt_terms::globals::DefBody::Symbol(_)) {
                            return None;
                        }
                        let levels = if def.level_names.is_empty() {
                            String::new()
                        } else {
                            let quoted: Vec<_> = (def.level_names.iter())
                                .map(|l| antt_text::names::text_name(l))
                                .collect();
                            format!(" {{{}}}", quoted.join(" "))
                        };
                        Some((def.name.to_string(), levels))
                    }
                    _ => None,
                })
                .collect();
            for (name, levels) in names {
                defs += 1;
                if skipped.contains(&name.as_str()) {
                    continue;
                }
                let ty = session
                    .type_of(&name, stack)
                    .expect("an admitted definition has a type, and a fixture's can be printed");
                let nf = match session.normal_form(&name, core_text::BY) {
                    Ok(nf) => nf,
                    Err(e) => {
                        failures.push_str(&format!(
                            "{}: the normal form of `{name}` cannot be taken: {e}\n",
                            f.display()
                        ));
                        continue;
                    }
                };
                let fresh = format!("{name}·nf");
                // (written as the text format writes a name: in quotes if it needs them)
                let written = antt_text::names::text_name(&fresh);
                let appended = format!("{written}{levels} : {ty}\n{written} = {nf}\n");
                match session.load(&appended) {
                    // admitted, and really there (not read as zero items)
                    Ok(_) if session.type_of(&fresh, stack).is_ok() => rechecked += 1,
                    Ok(_) => failures.push_str(&format!(
                        "{}: the normal form of `{name}` loaded but defined nothing\n",
                        f.display()
                    )),
                    Err(e) => failures.push_str(&format!(
                        "{}: the normal form of `{name}` does not re-check at its declared type: {e}\n  {fresh} : {ty}\n  {fresh} = {nf}\n",
                        f.display()
                    )),
                }
            }
        }
        assert!(
            defs > 200,
            "only {defs} definitions in the accept fixtures?"
        );
        assert!(
            failures.is_empty(),
            "{rechecked} of {defs} normal forms re-checked; failures:\n{failures}"
        );
    });
}
