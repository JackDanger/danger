// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[unsafe(defines(low::read))]
fn lasting(_value: &(impl Copy + 'static)) {}

#[unsafe(defines(low::read))]
fn sendable(_value: &(impl Copy + Send)) {}

#[unsafe(defines(low::next))]
fn assuming(value: u8) -> u8
where
    u8: Iterator,
{
    value
}
