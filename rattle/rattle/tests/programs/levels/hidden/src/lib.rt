// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What the verdict has to find again when it adds an instance.

/// It is in a cycle with a private function that has no further level.
#[total]
pub fn down<level m>(n: u8) -> u8
    ensures { result ≡ 0 }
{
    if n == 0 { 0 } else { across(n - 1) }
}

#[total]
fn across(n: u8) -> u8
    ensures { result ≡ 0 }
{
    if n == 0 { 0 } else { down::<0>(n - 1) }
}

pub trait Score {
    ghost value: { Self → ℕ };

    fn score(&self) -> u8
        ensures { result ≡ value self.now };
}

impl Score for u8 {
    ghost value = { λ it. it };

    fn score(&self) -> u8 {
        *self
    }
}

pub fn worth<level l, level m>(rank: u8) -> impl Score + Drop
where
    l >= m + 1,
    logic l
    ensures { result-Score.value result ≡ rank }
{
    rank
}

pub async fn call<level m, F: Fn<m>(u8) + Drop>(step: F)
    requires { F-Fn.pre step 1 }
{
    step(1);
}
