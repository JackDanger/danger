// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Names for digests of terms within one session.

use antt_terms::syntax::DefId;

/// What a term refers to, written by its number.
pub(crate) struct ByNumber;

impl antt_text::digest::RefNames for ByNumber {
    fn def_name(&self, d: DefId) -> std::sync::Arc<str> {
        d.0.to_string().into()
    }
    fn sort_name(&self, s: antt_terms::syntax::SortRef) -> std::sync::Arc<str> {
        format!("{}.{}", s.data.0, s.sort).into()
    }
    fn con_key(&self, c: antt_terms::syntax::ConRef) -> (std::sync::Arc<str>, std::sync::Arc<str>) {
        (c.data.0.to_string().into(), c.con.to_string().into())
    }
    fn record_name(&self, r: antt_terms::syntax::RecordId) -> std::sync::Arc<str> {
        r.0.to_string().into()
    }
    fn ext_name(&self, x: antt_terms::native::ExtIx) -> &'static str {
        const NUMBERS: [&str; antt_terms::native::MAX_EXTENSIONS] = [
            "0", "1", "2", "3", "4", "5", "6", "7", "8", "9", "10", "11", "12", "13", "14", "15",
            "16", "17", "18", "19", "20", "21", "22", "23", "24", "25", "26", "27", "28", "29",
            "30", "31",
        ];
        NUMBERS[x.index()]
    }
}
