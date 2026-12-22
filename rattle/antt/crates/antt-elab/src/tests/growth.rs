// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How the cost of a text grows with its size, for tests that guard a cliff.

use crate::session::{CheckOptions, Status, check_file_with};
use std::time::Duration;

/// Of one declaration: the steps and the peak bytes of its elaboration and of the kernel's check; and the processor time of the whole text.
#[derive(Debug)]
pub(crate) struct Cost {
    pub(crate) steps: [u64; 2],
    pub(crate) bytes: [u64; 2],
    pub(crate) time: Duration,
}

/// What the last declaration of `text` costs, which must end as `want` with no limit met. Holes are allowed.
pub(crate) fn cost(text: String, want: Status) -> Cost {
    antt_terms::with_large_stack(move |stack| {
        let run = || {
            let options = CheckOptions {
                allow_holes: true,
                for_a_report: true,
                ..CheckOptions::on(stack)
            };
            let watch = super::OnCpu::start();
            let c = check_file_with(&text, options);
            (watch.elapsed(), c)
        };
        let ((one, _), (two, c)) = (run(), run());
        let d = c.decls.last().expect("a declaration");
        let first = d.errors.first();
        assert_eq!(d.status, want, "{}: {:?}", d.name, first.map(|e| e.words()));
        assert!(
            first.is_none_or(|e| e.limit.is_none()),
            "{:?}",
            first.map(|e| e.words())
        );
        Cost {
            steps: [d.steps.elaboration, d.steps.kernel],
            bytes: [d.memory.elaboration_peak_bytes, d.memory.kernel_peak_bytes],
            time: one.min(two),
        }
    })
}

/// From `text(small)` to `text(large)` steps and bytes grow less than `times`-fold, and the time, which also holds what no step counts, less than twice that.
#[track_caller]
pub(crate) fn grows_less_than(
    times: u32,
    [small, large]: [usize; 2],
    want: Status,
    text: impl Fn(usize) -> String,
) {
    let (a, b) = (cost(text(small), want), cost(text(large), want));
    println!("{a:?} at {small}, {b:?} at {large}");
    let within = |a: [u64; 2], b: [u64; 2], floor: u64| {
        (a.iter().zip(b)).all(|(a, b)| b < u64::from(times) * floor.max(*a))
    };
    assert!(
        within(a.steps, b.steps, 50)
            && within(a.bytes, b.bytes, 1 << 21)
            && b.time < a.time * 2 * times + Duration::from_millis(100),
        "[needs a calm machine] {a:?} at {small}, {b:?} at {large}: {times} times or more"
    );
}
