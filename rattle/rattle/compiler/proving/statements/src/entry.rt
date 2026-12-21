// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `main`, whose contract is the program's claim.

use crate::clauses::{all_clauses, has_attribute, named_clause, plain_clauses};
use crate::functions::specs::spec_of;
use crate::names::{Library, Named, logic, name_of, quote_bool, quote_id};
use crate::stating::{Stated, Written};
use crate::{Error, Summary};
use antt::{Level, Term};
use types::{FunctionRef, Head, IntTy, Item, ItemKind, Scalar};

/// The least lock limit that `main`'s proof assumes. `main` starts with no lock held, so any number will do.
pub fn lock_limit(krate: &str) -> Term {
    Term::global(&Library::Contracts.path(krate), "main-lock_limit")
}

pub fn is_main(item: &Item) -> bool {
    matches!(item.kind(), ItemKind::Function(_)) && name_of(item.path()).as_str() == "main"
}

/// The program's claim is about no particular call or run, so `main`'s `this-call` has only `inputs`.
pub(crate) fn with_its_call(item: &Item, names: Named, call: Term) -> Named {
    if !is_main(item) {
        return names;
    }
    let ends = Term::project(call, "ends");
    names.with("this-call", logic("only_inputs").apply(ends))
}

/// Nothing calls `main`, so it may only promise things.
pub(crate) fn check_clauses(
    written: &Written<'_>,
    main: FunctionRef<'_>,
    summary: &Summary,
) -> Result<(), Error> {
    let asks = ["ghost", "requires", "total_if", "panics_only_if"]
        .iter()
        .any(|keyword| !plain_clauses(written.syntax, keyword).is_empty());

    if asks
        || summary.has_starred
        || summary.has_rows
        || named_clause(written.syntax, "requires", "io").is_some()
    {
        return Err(Error::ClauseOnMain);
    }
    if summary.is_unconfined && (summary.has_ensures || summary.has_io) {
        return Err(Error::PromiseOfUnconfinedMain);
    }
    // The crate's default goes by its root's own text, which doesn't show a `main` that a macro writes.
    if summary.is_unconfined
        && !has_attribute(written.syntax, "unconfined")
        && !all_clauses(written.syntax).is_empty()
    {
        return Err(Error::ClauseOnUnmarkedMain);
    }
    if summary.has_io && named_clause(written.syntax, "always", "io").is_none() {
        return Err(Error::IoWithoutAlways);
    }

    let generics = written.item.generics();
    let is_generic = !generics.parameters().is_empty() || !generics.lifetimes().is_empty();

    match &main.ty().only_child() {
        Some(only) if !is_generic && only.head() == Head::Scalar(Scalar::Int(IntTy::U8)) => Ok(()),
        _ => Err(Error::SignatureOfMain),
    }
}

/// Defines `main-guarantee`, which the verdict states, and `main-claim`, `main-lock_limit` and
/// `main-contract`, which its proof goes through.
pub(crate) fn define_claim(written: &Written<'_>, summary: &Summary, stated: &mut Stated) {
    let own = |part: &str| Library::Contracts.cite(written.item.path(), part);
    let promised = |started: Term| {
        own("ensures-as-written")
            .apply(logic("no_ghosts"))
            .apply(logic("first_call").apply(started))
    };

    // The inputs are variable 0, the status is variable 1, and the events come last.
    let started = || logic("started_with").apply(Term::Local(0));
    let always = || own("always").apply(started());
    let at_exit = || own("at_exit").apply(started());
    let at_the_end = |claim: Term| Term::lambda("_", Term::lambda("_", claim));
    let both = |name: &str| logic(name).apply(own("always")).apply(own("at_exit"));
    let small = |name: &str| logic(name).at_levels(vec![Level::number(0)]);
    // Each clause stays at its own level, which antt finds.
    let level_if = |is_written: bool| {
        if is_written {
            Level::blank()
        } else {
            Level::number(0)
        }
    };
    let (clauses, always, at_exit) = if summary.has_io {
        define_io_clauses(written, stated, promised(Term::Local(0)));
        (
            both("about_io"),
            logic("AfterEachCall").apply(logic("AlwaysInSessions").apply(always())),
            logic("OfCalls").apply(logic("EndsInSessions").apply(always()).apply(at_exit())),
        )
    } else if summary.is_unconfined {
        (logic("unconfined"), small("AnyIo"), at_the_end(logic("⊤")))
    } else {
        (
            logic("without_io").apply(Term::lambda("_", promised(Term::Local(0)))),
            small("NoIo"),
            at_the_end(promised(started()).apply(Term::Local(1))),
        )
    };

    let guarantee = Named::new()
        .with("always", always)
        .with("ensures", at_exit)
        .with("may_panic", may_panic(written, summary))
        .with(
            "total",
            if summary.may_be_total {
                quote::some(quote::cite("RattleGuarantees", "Guarantee", "usual_assumptions"))
            } else {
                quote::none()
            },
        )
        .with("detaches", quote_bool(!summary.may_be_total))
        .with("limit", optional_limit(written));
    written.define(
        stated,
        Library::Contracts,
        "guarantee",
        Named::new().with("_", logic("Inputs")),
        logic("Claim").at_levels(vec![Level::blank(), Level::blank()]),
        quote::cite("RattleGuarantees", "Guarantee", "apart_from_reports").apply(
            guarantee.into_record(),
        ),
    );

    let wanted = Named::new()
        .with("is_total", quote_bool(summary.may_be_total))
        .with("may_panic", may_panic(written, summary))
        .with("limit", optional_limit(written));
    let claim = Named::new()
        .with("id", quote_id(written.item.id()))
        .with("wanted", wanted.into_record())
        .with("clauses", clauses);
    written.define(
        stated,
        Library::Contracts,
        "claim",
        Named::new(),
        logic("MainContract").at_levels(vec![
            level_if(summary.has_io),
            level_if(!summary.is_unconfined),
        ]),
        claim.into_record(),
    );

    let picked = Library::Specs.cite(written.item.path(), "lock_limit");
    written.define(
        stated,
        Library::Contracts,
        "lock_limit",
        Named::new(),
        logic("ℕ"),
        Term::OrElse(
            Box::new(picked),
            Box::new(Term::Number(limits::DEFAULT_LOCK_LIMIT)),
        ),
    );

    let contract = logic("main_function")
        .apply(own("claim"))
        .apply(own("lock_limit"));
    written.define(
        stated,
        Library::Contracts,
        "contract",
        Named::new(),
        logic("FunctionContract"),
        contract,
    );
}

fn optional_limit(written: &Written<'_>) -> Term {
    if crate::clauses::limit_of(written.syntax).is_some() {
        quote::some(Library::Contracts.cite(written.item.path(), "limit"))
    } else {
        quote::none()
    }
}

fn may_panic(written: &Written<'_>, summary: &Summary) -> Term {
    if spec_of(written.syntax).is_some() {
        Library::Contracts.cite(written.item.path(), "may_panic")
    } else {
        quote_bool(!summary.never_panics)
    }
}

fn define_io_clauses(written: &Written<'_>, stated: &mut Stated, promised: Term) {
    let started = || Named::new().with("_", logic("Started"));
    let during = logic("io_during").apply(logic("nil")).apply(Term::Local(1));
    let always = with_log(written, "always", during);
    written.define(
        stated,
        Library::Contracts,
        "always",
        started().with("_", logic("Log")),
        Term::UniverseOfBody,
        always,
    );

    let at_exit = logic("io_at_exit").apply(Term::Local(2));
    let both = logic("Both")
        .apply(promised.apply(Term::Local(1)))
        .apply(with_log(written, "ensures", at_exit));
    let binders = started().with("result", logic("ℕ")).with("_", logic("Log"));
    written.define(
        stated,
        Library::Contracts,
        "at_exit",
        binders,
        Term::UniverseOfBody,
        both,
    );
}

fn with_log(written: &Written<'_>, keyword: &str, io: Term) -> Term {
    match named_clause(written.syntax, keyword, "io") {
        Some(text) => Term::let_in(
            "io",
            io,
            Term::let_in(
                "this-call",
                logic("seen_by_main").apply(Term::Local(0)),
                written.snippet(text),
            ),
        ),
        None => logic("⊤"),
    }
}
