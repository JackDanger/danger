// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! antt-judge behind a session, for the tests that admit checked items.

use super::door::{Door, Kernel, client::Client};
use antt_terms::Globals;
use antt_terms::trust::TrustedAdmission;

pub struct Judge<T>(T);

impl Kernel for Judge<antt_judge::Kernel> {
    fn connect(&self) -> Box<dyn Door> {
        Box::new(Judge(self.0.connect()))
    }
}

impl Door for Judge<antt_judge::Door> {
    fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool {
        self.0.exchange(frame, floor, answer)
    }
}

/// What a trust report names as having decided.
pub type Decides = Client<Judge<antt_judge::Kernel>>;

/// `fresh`, which holds the prelude alone, with the judge behind it.
pub fn judged(fresh: Globals) -> Globals {
    let client = Decides::of(Box::new(Judge(antt_judge::Kernel::open())));
    fresh.before(TrustedAdmission::granted_by_the_user(), client)
}
