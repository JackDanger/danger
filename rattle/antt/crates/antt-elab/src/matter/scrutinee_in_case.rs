// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `ScrutineeInCase`: the variable that an `elim` with no motive matches on is used inside one of its cases (spec §4.10).

use super::{NamedItem, Quoted, Worded, Wording};

shaped! {
/// What is found.
pub enum Finding in ScrutineeInCase {
    /// A recursive call stands in a case of the `elim`, one of whose cases names its induction hypothesis, and the variable is bound outside the function: every call of the function stands at it,
    /// though none writes it. The error's place is the call.
    CallStandsAtTheScrutinee = "call-stands-at-the-scrutinee" { case: Box<Case> },
    /// The variable is written in an argument of a recursive call, and one of the `elim`'s cases names its induction hypothesis. The error's place is the variable.
    ScrutineeInARecursiveCall = "scrutinee-in-a-recursive-call" { case: Box<Case> },
    /// The variable is written in the case. The eliminator does not put the case's pattern in its place, so it would mean the unmatched value. The error's place is the variable.
    ScrutineeUsedInACase = "scrutinee-used-in-a-case" { case: Box<Case> },
}
}

shaped! {
/// A case of an `elim` on a variable.
pub struct Case {
    /// the variable that the `elim` matches on
    pub variable: NamedItem,
    /// the case's pattern, as the term that it matches: a name for a hypothesis is left out, and what a host built is `…`
    pub pattern: Quoted,
    /// the pattern has a `_` outside braces
    pub has_a_blank: bool,
    /// the same where the value's type has other parameters than the blocks around, if that is written otherwise
    pub apart: Option<Quoted>,
}
}

impl Case {
    fn inside(&self, to: &mut Wording) {
        to.words("inside this case of `elim ")
            .name(&self.variable)
            .words(" [ … ]`, `")
            .name(&self.variable)
            .words("` is `")
            .quoted(&self.pattern)
            .words("`");
    }

    fn or_apart(&self, to: &mut Wording) {
        if let Some(apart) = &self.apart {
            to.words(" (or `").quoted(apart);
            to.words("`, if the type of `")
                .name(&self.variable)
                .words("` has other parameters than the block around)");
        }
    }

    /// It is `_ ↦ e`.
    fn is_a_blank(&self) -> bool {
        self.pattern.text() == Some("_")
    }

    fn runs_at_smaller_values(&self, to: &mut Wording) {
        self.inside(to);
        to.words(", but a case of this `elim` names its induction hypothesis, so these cases also run at smaller values, where a recursive call at `")
            .name(&self.variable)
            .words("` still uses the `")
            .name(&self.variable)
            .words("` from outside");
    }
}

impl Worded for Finding {
    fn word(&self, to: &mut Wording) {
        match self {
            Finding::CallStandsAtTheScrutinee { case } => {
                case.runs_at_smaller_values(to);
                to.words(". This call does not name that variable, but it stands at it, as every recursive call here does: the variable is bound outside the function")
                    .advice()
                    .words("bind the call before the `elim`, `let r = … in elim … [ … r … ]`, to keep it at the outer variable; or make that variable an argument of the function, so that each call says what stands for it");
            }
            Finding::ScrutineeInARecursiveCall { case } => {
                case.runs_at_smaller_values(to);
                to.advice()
                    .words("to keep the call at the outer `")
                    .name(&case.variable)
                    .words("`, bind it before the `elim`: `let r = … in elim ")
                    .name(&case.variable)
                    .words(" [ … r … ]`");
                if !case.is_a_blank() {
                    to.words("; to call at `")
                        .quoted(&case.pattern)
                        .words("`, write `")
                        .quoted(&case.pattern)
                        .words("`");
                    case.or_apart(to);
                    to.words(", or, if that is not structural, use nested clause patterns");
                }
            }
            // (An edit for each of two cases: the pattern does not fit in the type of a variable bound before the `elim`. What to write comes first, and the
            // parts are joined so that `report::laid_out` gives each a line.)
            Finding::ScrutineeUsedInACase { case } => {
                case.inside(to);
                to.words(" — for the matched value, ");
                if case.is_a_blank() {
                    to.words("put a new name in place of that `_`, and write that name here");
                } else {
                    to.words("write `").quoted(&case.pattern).words("`");
                    case.or_apart(to);
                    if case.has_a_blank {
                        to.words(", with a name for each `_`, in the pattern too");
                    }
                }
                to.words(" — for the unmatched value, as in the type of a variable bound before the `elim`, write `_` where the rest decides it, or give the `elim` a motive, `elim ")
                    .name(&case.variable)
                    .words(" as (λ ī x. T) [ … ]`, with `T` the type of the whole `elim`, `x` for `")
                    .name(&case.variable)
                    .words("` in it and `ī` for the indices of the type of `")
                    .name(&case.variable)
                    .words("`, if it has any: then the cases may use `")
                    .name(&case.variable)
                    .words("` — without a motive they may not: the eliminator does not substitute it, so it would mean the unmatched value");
            }
        }
    }
}
