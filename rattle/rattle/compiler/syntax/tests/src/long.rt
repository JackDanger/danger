// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Long lists, and that no list goes round without reading.

use syntax::Error;

const LENGTH: usize = 17_000_000;

fn long(before: &str, element: &str, after: &str) -> String {
    format!("{before}{}{after}", element.repeat(LENGTH))
}

#[test]
fn lists_in_bodies_are_long() {
    assert!(syntax::parse_body(&long("{f(", "1,", ")}")).is_ok());
    assert!(syntax::parse_body(&long("{type", " a", ";}")).is_ok());
}

#[test]
fn lists_in_files_are_long() {
    for text in [
        long("type A = for<", "'a,", "> fn();"),
        long("", "a!{}", ""),
    ] {
        assert!(syntax::parse_file(&text).errors().is_empty());
    }
}

const TOKENS: &str = "a 'a 1 \"a\" yield $ _ Self as async await break const continue crate do dyn else \
    ensures enum extern false final fn for ghost if impl in let loop match mod move mut pub ref \
    requires return self static struct super trait type unsafe use where while always level logic \
    macro_rules pin prove raw safe <<= >>= ..= << >> <= >= == && || :: -> => .. /* += + - * & | < > \
    = ! ( ) [ ] { } , : ; . ? # @";

/// The start of each kind of list.
const IN_BODY: &str = "{ {f( {[ {S{ {| {||->a {a {a:: {a::< {match(a){ {let( {let[ {let&S{ {let&a {let&a:( \
    {let&a:for< {let&a:dyn {fn";

const IN_FILE: [&str; 13] = [
    "",
    "mod a {",
    "#[a]",
    "use {",
    "fn a<",
    "fn a(",
    "fn a() where",
    "fn a()",
    "struct A {",
    "struct A(",
    "enum A {",
    "=>",
    "=> ;",
];

/// Otherwise this test wouldn't end in time.
#[test]
fn each_round_reads_or_fails() {
    for first in TOKENS.split_whitespace() {
        for second in TOKENS.split_whitespace() {
            for start in IN_BODY.split_whitespace() {
                let text = format!("{start} {first} {second} }}");
                assert!(!matches!(
                    syntax::parse_body(&text),
                    Err((_, Error::TooLong))
                ));
            }
            for start in IN_FILE {
                let text = format!("{start} {first} {second} }}");
                assert!(syntax::parse_file(&text).errors().len() <= text.len());
            }
        }
    }
}
