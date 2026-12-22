// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The plain printer goes as deep as the term that it prints, and whoever makes one hands it the
//! stack budget of the thread that prints (`antt_text::print::Printer::new`). Here a text is checked
//! through the surface language, and a type that it admitted is then asked for on a budget that cannot
//! follow it. The answer is a refusal in words, and no overflow. The words say which step met the limit,
//! computing or printing, and that the text itself checked.
//!
//! Every thread here has the kernel's large stack. Where a small budget is wanted, antt is told of less
//! than the thread has, so that a probe that is missing shows as a wrong answer and not as an abort of
//! the test program.

use antt_elab::session::{CheckOptions, Status, check_file_with};
use antt_terms::{ErrorKind, StackBudget};

/// A type that is deep as a term and not as a text: a numeral is as many constructors.
const TEXT: &str = "\
data N : Type 0 where
  z : N
  s : N → N

abbrev P : N → Type 0
P n = N

abbrev deep : P 60000
deep = z
";

/// `antt type`'s road. The type is asked for on the thread of the check with its budget, then on
/// another thread with a small budget of that thread's, and there with no budget.
#[test]
fn an_admitted_type_too_deep_for_the_asking_threads_budget_is_refused_in_words() {
    let (c, whole) = antt_terms::with_large_stack(|all| {
        let limits = antt_terms::store::Limits::on(all);
        let options = CheckOptions::under(limits);
        let c = check_file_with(TEXT, options);
        assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.status == Status::Admitted));
        let whole = c.type_of("deep", all).expect("1 GiB follows 60,000 levels");
        (c, whole)
    });
    assert!(whole.starts_with("P (s (s (s ") && whole.len() > 60_000 * 3);
    antt_terms::with_large_stack(move |_| {
        let small = StackBudget::at_thread_entry(2 * StackBudget::MARGIN);
        let refused = c.type_of("deep", small).expect_err("2 MiB do not");
        assert_eq!(refused.kind, ErrorKind::ResourceLimit);
        let words = "its type is nested too deep to print on the 2 MiB of stack";
        assert!(refused.message.starts_with(words), "{refused:?}");
        // (the budget decides, and nothing that an earlier print left behind)
        assert_eq!(c.type_of("P", small).unwrap(), "N → Type 0");
        assert_eq!(c.type_of("deep", StackBudget::UNLIMITED).unwrap(), whole);
        let unknown = c.type_of("shallow", small).expect_err("nothing bears it");
        assert_eq!(unknown.kind, ErrorKind::UnknownDefinition);
    });
}

/// `antt nf`'s road. The text is shallow and checks on 8 MiB. The normal form of `b7` is 128,000
/// constructors deep, and the task that computes it meets the stack limit before anything is printed.
#[test]
fn a_normal_form_too_deep_to_compute_is_said_to_be_that() {
    let mut text = String::from(
        "data N : Type 0 where\n  z : N\n  s : N → N\n\n\
         abbrev double : N → N\ndouble z = z\ndouble (s n) = s (s (double n))\n\nabbrev b0 : N\nb0 = 1000\n",
    );
    for k in 1..=7 {
        text += &format!("\nabbrev b{k} : N\nb{k} = double b{}\n", k - 1);
    }
    antt_terms::with_large_stack(move |_| {
        let stack = StackBudget::at_thread_entry(8 << 20);
        let options = CheckOptions::on(stack);
        let c = check_file_with(&text, options);
        assert!(c.stopped.is_none() && c.decls.iter().all(|d| d.status == Status::Admitted));
        assert!(c.normal_form("b0").unwrap().starts_with("s (s (s "));
        let refused = c
            .normal_form("b7")
            .expect_err("8 MiB do not follow 128,000 levels");
        assert_eq!(refused.kind, ErrorKind::ResourceLimit);
        let words = "its normal form is nested too deep to compute on the 8 MiB of stack that antt runs with";
        assert_eq!(refused.message, words);
    });
}
