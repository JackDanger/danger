// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each of these makers gives the default limits on the stack budget that it is handed:
//! `Limits::on`, `Globals::on`, `CheckOptions::on` and `antt_text::Session::on_stack`. `CheckOptions::under` gives the
//! default options around the limits that it is handed.

use antt_elab::session::CheckOptions;
use antt_terms::store::Limits;
use antt_terms::{Globals, StackBudget};

#[test]
fn each_maker_gives_the_defaults_on_the_budget_that_it_is_handed() {
    antt_terms::with_large_stack(|stack| {
        assert_ne!(stack, StackBudget::UNLIMITED);
        let limits = Limits::on(stack);
        let written_out = Limits {
            max_bytes: 8 << 30,
            stack,
            max_steps: 50_000_000,
            arena: None,
        };
        assert_eq!(limits, written_out);
        assert_eq!(Globals::on(stack).limits(), limits);
        assert_eq!(
            antt_text::Session::on_stack(stack).globals().limits(),
            limits
        );
        let shown = |options: CheckOptions| format!("{options:?}");
        assert_eq!(
            shown(CheckOptions::on(stack)),
            shown(CheckOptions::under(limits))
        );
        let options_written_out = CheckOptions {
            record_info: false,
            implicits_shown: false,
            no_advice: false,
            for_a_report: false,
            folds: None,
            heads: None,
            parts_of_the_goal: Vec::new(),
            whole_types: None,
            types_within: None,
            computed_types: false,
            normal_form_of: None,
            limits,
            allow_holes: false,
            interfaces: Default::default(),
            natives: Default::default(),
            cache: None,
            cache_below: Vec::new(),
            passes: Vec::new(),
            carry: None,
            item_encoder: Default::default(),
            axioms: Default::default(),
            session_wanted: true,
            by_statement: true,
            // (a function, which is shown by its address)
            keeps_records: CheckOptions::under(limits).keeps_records,
            keeps_files: CheckOptions::under(limits).keeps_files,
            shows_goals: CheckOptions::under(limits).shows_goals,
            lists_tactics: CheckOptions::under(limits).lists_tactics,
            progress: None,
            places: None,
            kernel: None,
        };
        assert!([true, false].map(|it| (options_written_out.keeps_records)("M", it)) == [true; 2]);
        assert_eq!(
            shown(CheckOptions::under(limits)),
            shown(options_written_out)
        );
    });
}
