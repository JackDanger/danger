// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A caller of the Rust API (`docs/kernel/interface.md`) can do what no text can: hand a door (an entry point that
//! admits a declaration) a level that no text spells. The door has to refuse.

use antt_elab::session::kernel::judged;
use antt_terms::data::{DataSig, SortSig};
use antt_terms::level::{Level, LevelParam};
use antt_terms::record::RecordSig;
use antt_terms::syntax::Tm;
use antt_terms::{Error, ErrorKind, Globals};

/// `u ⊔ v` in a declaration over `u` alone: in `t : Type ((u ⊔ v) + 1) = Type (u ⊔ v)`, and as the
/// universe that a record and a data declaration state for themselves. Every level is to be in scope
/// (`docs/kernel/interface.md`, "The scope pass"). A text cannot say it, since its reader knows no
/// level name that is not declared. Over both `u` and `v` each is admitted.
#[test]
fn a_level_over_a_parameter_that_the_declaration_lacks_is_refused() {
    let u_or_v = || Level::param(LevelParam(0), 0).max(&Level::param(LevelParam(1), 0));
    let names = |over: &[&str]| over.iter().map(|&name| name.to_string()).collect();
    let definition = |over: &[&str]| {
        let mut g = judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let ts = g.terms();
        let above = ts.add(Tm::Type(ts.level(u_or_v().plus(1).expect("a small level"))));
        let universe = ts.add(Tm::Type(ts.level(u_or_v())));
        g.add_definition("t", over, above, universe).map(drop)
    };
    let record = |over: &[&str]| {
        let sig = RecordSig {
            name: "R".into(),
            level_names: names(over),
            level: u_or_v(),
            params: vec![],
            fields: vec![],
        };
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED))
            .add_record(&sig)
            .map(drop)
    };
    let data = |over: &[&str]| {
        let sort = SortSig {
            name: "D".into(),
            indices: vec![],
        };
        let sig = DataSig {
            level_names: names(over),
            level: u_or_v(),
            params: vec![],
            sorts: vec![sort],
            cons: vec![],
        };
        judged(Globals::on(antt_terms::StackBudget::UNLIMITED))
            .add_data(&sig)
            .map(drop)
    };
    let hold = |what: &str, over_u: Result<(), Error>, over_both: Result<(), Error>| {
        match over_u {
            Ok(()) => panic!("{what} over u alone was admitted"),
            Err(e) => assert_eq!(e.kind, ErrorKind::LevelScope, "{what} over u alone: {e}"),
        }
        if let Err(e) = over_both {
            panic!("{what} over u and v was refused: {e}");
        }
    };
    hold("a definition", definition(&["u"]), definition(&["u", "v"]));
    hold("a record", record(&["u"]), record(&["u", "v"]));
    hold("a data declaration", data(&["u"]), data(&["u", "v"]));
}
