// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

mod sure;

fn main() -> std::process::ExitCode {
    std::process::ExitCode::from(sure::one() + sure::two())
}
