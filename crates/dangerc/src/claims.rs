//! The claims a program makes, and the one status each ends a run with.
//!
//! The list comes from the source, never from an engine, so a claim that no engine answers stays
//! in it as `unchecked`.

use std::collections::BTreeMap;

use danger_rt::claims::{Claim, Kind, Status};

use crate::ast::{Program, Temporal};
use crate::cli::quoted;
use crate::diag::{Error, Result};
use crate::lexer::Token;

pub(crate) const BUILT_IN: [Kind; 4] = [Kind::Panic, Kind::Overflow, Kind::Deadlock, Kind::Leak];

fn unanswered(kind: Kind, id: &str, line: Option<u32>) -> Claim {
    Claim {
        kind,
        id: id.to_owned(),
        line,
        status: Status::Unchecked,
        reason: "no engine answered it".to_owned(),
        next: String::new(),
        accepted: None,
    }
}

fn first(tokens: &[Token]) -> Option<u32> {
    tokens.first().map(|t| t.line)
}

/// Every claim of the program, or of its specification `spec`, before anything is known.
pub(crate) fn declared(program: &Program, spec: Option<&str>) -> Vec<Claim> {
    let property = |p: &crate::ast::Property| {
        let expr = match &p.formula {
            Temporal::LeadsTo { p, .. }
            | Temporal::AlwaysEventually { p }
            | Temporal::Eventually { p }
            | Temporal::EventuallyAlways { p } => p,
        };
        unanswered(Kind::LeadsTo, &p.name, first(expr))
    };
    let mut out = Vec::new();
    match spec {
        Some(name) => {
            for s in program.specs.iter().filter(|s| s.name == name) {
                out.extend(s.invariants.iter().map(|i| unanswered(Kind::Invariant, &i.name, first(&i.expr))));
                out.extend(s.properties.iter().map(property));
            }
        }
        None => {
            out.extend(program.invariants.iter().map(|i| unanswered(Kind::Invariant, &i.name, first(&i.expr))));
            out.extend(program.transitions.iter().map(|t| unanswered(Kind::Transition, &t.name, first(&t.expr))));
            out.extend(program.properties.iter().map(property));
            let hot = program.monitors.iter().filter(|m| m.states.iter().any(|s| s.hot));
            out.extend(hot.map(|m| unanswered(Kind::LeadsTo, &m.name, Some(m.line))));
            out.extend(program.refinements.iter().map(|r| unanswered(Kind::Refinement, &r.spec, Some(r.line))));
        }
    }
    out.extend(BUILT_IN.map(|kind| unanswered(kind, kind.slug(), None)));
    out
}

/// Two claims under one name would share their answers, and so would a claim named after a
/// built-in one.
pub(crate) fn distinct(program: &Program) -> Result<()> {
    let specs = program.specs.iter().map(|s| Some(s.name.as_str()));
    for spec in [None].into_iter().chain(specs) {
        let mut seen: BTreeMap<String, Kind> = BTreeMap::new();
        for claim in declared(program, spec).into_iter().rev() {
            let line = claim.line.unwrap_or(1);
            match seen.insert(claim.id.clone(), claim.kind) {
                Some(kind) if BUILT_IN.contains(&kind) => {
                    return Err(Error::at(line, format!("`{}` names a built-in claim: rename this {}", claim.id, claim.kind.slug())));
                }
                Some(kind) => {
                    return Err(Error::at(line, format!("`{}` is also the name of a {}: each claim needs its own name", claim.id, kind.slug())));
                }
                None => {}
            }
        }
    }
    Ok(())
}

/// The fields of a claim, without the braces around them.
pub(crate) fn json(claim: &Claim) -> String {
    let text = |value: Option<&str>| value.map_or_else(|| "null".to_owned(), quoted);
    let (scope, given, evidence) = match &claim.status {
        Status::Proved { scope, given } => (Some(scope.slug()), given.iter().map(|g| quoted(g)).collect(), None),
        Status::Checked { scope } => (Some(scope.slug()), Vec::new(), None),
        Status::Broken { trace } => (None, Vec::new(), Some(("trace", trace.as_deref()))),
        Status::Unproved { stuck } => (None, Vec::new(), Some(("stuck", stuck.as_deref()))),
        Status::Unchecked => (None, Vec::new(), None),
    };
    let mut out = format!(
        "\"id\":{},\"kind\":{},\"line\":{},\"status\":{},\"scope\":{},\"given\":[{}],\"reason\":{},\"next\":{},\"accepted\":{}",
        quoted(&claim.id),
        quoted(claim.kind.slug()),
        claim.line.map_or_else(|| "null".to_owned(), |l| l.to_string()),
        quoted(claim.status.slug()),
        text(scope),
        given.join(","),
        quoted(&claim.reason),
        text(Some(claim.next.as_str()).filter(|n| !n.is_empty())),
        text(claim.accepted.as_deref()),
    );
    if let Some((name, value)) = evidence {
        out.push_str(&format!(",\"{name}\":{}", text(value)));
    }
    out
}

#[cfg(test)]
mod tests {
    use crate::{lexer, parser, sema};

    fn refusal(source: &str) -> String {
        let program = parser::parse(lexer::lex(source).unwrap()).unwrap();
        sema::analyze(&program).err().map(|e| e.message).unwrap_or_default()
    }

    #[test]
    fn no_claim_can_take_the_name_of_another_or_of_a_built_in_one() {
        let model = "shared x: u8 = 0; proc p { store x = 1; }";
        assert!(refusal(&format!("{model} invariant overflow: x <= 1;")).contains("built-in claim"));
        assert!(refusal(&format!("{model} property deadlock: eventually (x == 1);")).contains("built-in claim"));
        assert!(refusal(&format!("{model} invariant a: x <= 1; transition a: old.x <= x;")).contains("also the name"));
        assert!(refusal(&format!("{model} invariant a: x <= 1; invariant a: x <= 2;")).contains("also the name"));
        assert_eq!(refusal(&format!("{model} invariant a: x <= 1; transition b: old.x <= x;")), "");
    }
}
