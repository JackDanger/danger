// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use antt_terms::Globals;
use antt_terms::trust::TrustedAdmission;
use antt_text::Session;
use antt_text::door::{Door, Kernel, client::Client, two::Two};

/// A kernel with one answer for all.
struct Says(&'static [u8]);

impl Kernel for Says {
    fn connect(&self) -> Box<dyn Door> {
        Box::new(Says(self.0))
    }
}

impl Door for Says {
    fn exchange(&mut self, _: &[u8], _: usize, answer: &mut Vec<u8>) -> bool {
        answer.extend(self.0);
        true
    }
}

const YES: &[u8] = &[0, 0, 7, 0, 0];
const DIFFER: &[u8] = &[1, 0, 7, 0, 0];
const NO: &[u8] = &[2, 1, b'X', 0, 7, 0, 0];
const LIMIT: &[u8] = &[3, 2, 0, 7, 7, 0, 7, 0, 0];

/// Whether a definition is admitted and a written judgment stands, and what was seconded, if the first kernel says yes.
fn under(second: &'static [u8], compared: bool) -> ([bool; 2], Option<[u64; 2]>) {
    antt_terms::with_large_stack(move |stack| {
        let [first, second] = [YES, second].map(|it| Client::of(Box::new(Says(it))));
        let two = match compared {
            true => Two::compared(first, second, ["a", "b"]),
            false => Two::seconded(first, second, ["a", "b"]),
        };
        let mut g = Globals::on(stack).before(TrustedAdmission::granted_by_the_user(), two);
        let admitted = Session::on_globals(&mut g).load("t : Type 1\nt = Type 0\n");
        // Type 0 = Type 0
        let part = [5, 1, 4, 0, 0, 0, 0, 0, 1, 0, 0];
        let judged = g.judge_written(&mut Default::default(), &part);
        (
            [admitted.is_ok(), matches!(judged, Ok(Ok(_)))],
            g.seconded(),
        )
    })
}

#[test]
fn a_yes_counts_only_if_the_second_kernel_agrees() {
    assert_eq!(under(YES, false), ([true; 2], Some([2, 14])));
    assert_eq!(under(NO, false), ([false; 2], Some([0, 0])));
    assert_eq!(under(DIFFER, false), ([false; 2], Some([0, 0])));
    assert_eq!(under(LIMIT, false), ([false, true], Some([0, 0])));
}

#[test]
fn a_kernel_that_only_compares_moves_no_verdict() {
    for said in [NO, DIFFER, LIMIT] {
        assert_eq!(under(said, true), ([true; 2], None));
    }
}
