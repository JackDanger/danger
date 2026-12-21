// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop's label may be a word that a generated proof uses for one of its own parts.

pub fn in_steps(limit: u8) -> u8
    ensures { result ≡ limit }
{
    let mut count = 0;
    'steps: loop {
        if count == limit {
            break 'steps;
        }
        count += 1;
    }
    count
}

pub fn in_tables(limit: u8) -> u8
    ensures { result ≡ limit }
{
    let mut count = 0;
    'tables: loop {
        if count == limit {
            break 'tables;
        }
        count += 1;
    }
    count
}

pub fn in_types(limit: u8) -> u8
    ensures { result ≡ limit }
{
    let mut count = 0;
    'types: loop {
        if count == limit {
            break 'types;
        }
        count += 1;
    }
    count
}

pub fn in_callees(limit: u8) -> u8
    ensures { result ≡ limit }
{
    let mut count = 0;
    'callees: loop {
        if count == limit {
            break 'callees;
        }
        count += 1;
    }
    count
}

pub fn in_cuts(limit: u8) -> u8
    ensures { result ≡ limit }
{
    let mut count = 0;
    'cuts: loop {
        if count == limit {
            break 'cuts;
        }
        count += 1;
    }
    count
}

pub fn in_claims(limit: u8) -> u8
    ensures { result ≡ limit }
{
    let mut count = 0;
    'claims: loop {
        if count == limit {
            break 'claims;
        }
        count += 1;
    }
    count
}

pub fn in_certificate(limit: u8) -> u8
    ensures { result ≡ limit }
{
    let mut count = 0;
    'certificate: loop {
        if count == limit {
            break 'certificate;
        }
        count += 1;
    }
    count
}
