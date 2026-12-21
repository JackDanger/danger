// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The table of items: one lasting tree, its row, for each kind and id.
//!
//! - DEF: an entry, a LIST with its number of levels for aux: [type, body or none, seal or none], closed texts. A symbol has a PRF.
//! - DATA, RECORD: see decl.rs.
//! - APP, a definition's id: what native.rs keeps of an operation. NAT, 0 to 2: of the sorts nat, char and string.
//! - COE, 0: kan.rs's texts.
use crate::prelude::*;

pub struct G {
    /// none, but while declare.rs checks the faces of this declaration, at this stage
    pub draft: T,
    pub stage: u64,
    pub pages: Vec<Vec<T>>,
}

#[inline(always)]
pub fn key(kind: u8, id: u64) -> u64 {
    let table = match kind {
        DEF => 0,
        DATA => 1,
        RECORD => 2,
        APP => 3,
        NAT => 4,
        COE => 5,
        _ => panic!(),
    };
    id * 6 + table
}

/// A page holds rows of one kind, since most ids have only one row.
#[inline(always)]
pub fn stored(pages: &Vec<Vec<T>>, key: u64) -> T {
    let (page, at) = (
        (key / 6 / 4096 * 6 + key % 6) as usize,
        (key / 6 % 4096) as usize,
    );
    if page < pages.len() && at < pages[page].len() {
        pages[page][at]
    } else {
        none()
    }
}

fn more_pages(pages: &mut Vec<Vec<T>>, page: usize) {
    while pages.len() <= page {
        pages.push(Vec::new());
    }
}

fn write(page: &mut Vec<T>, at: usize, row: T) {
    while page.len() <= at {
        page.push(none());
    }
    page[at] = row;
}

pub fn store_row(pages: &mut Vec<Vec<T>>, key: u64, row: T) {
    let page = (key / 6 / 4096 * 6 + key % 6) as usize;
    more_pages(pages, page);
    write(&mut pages[page], (key / 6 % 4096) as usize, row);
}

/// What stands under a kind and an id, or none. No read is noted.
#[inline(always)]
pub fn find(g: &G, kind: u8, id: u64) -> T {
    stored(&g.pages, key(kind, id))
}

/// The same of what must stand. The read is noted: of APP and NAT as a native answer.
#[inline(always)]
pub fn item(m: &mut M, g: &G, kind: u8, id: u64) -> T {
    let row = find(g, kind, id);
    want(!is_none(row), UNKNOWN_DEFINITION);
    advice::door::read(&mut m.adv, kind, id);
    row
}

/// The entry of a DEF, which has its number of levels.
#[inline(always)]
pub fn entry(m: &mut M, g: &G, c: T) -> T {
    let it = item(m, g, DEF, aux(c));
    want(tag(it) == LIST, LEVEL_ARITY);
    want(!is_none(kid(c, 0)), LEVEL_ARITY);
    want(aux(it) == len(kid(c, 0)) as u64, LEVEL_ARITY);
    it
}

/// The type of a constant (DEF to ELIM), as a closed text under the constant's levels, its kid 0.
#[inline(always)]
pub fn type_text(m: &mut M, g: &G, c: T) -> T {
    if tag(c) == DEF {
        kid(entry(m, g, c), 0)
    } else if tag(c) == RECORD {
        let r = item(m, g, RECORD, aux(c));
        want(!is_none(kid(c, 0)), LEVEL_ARITY);
        want(crate::decl::levels(r) == len(kid(c, 0)) as u64, LEVEL_ARITY);
        crate::decl::record_former(r)
    } else {
        assert!(tag(c) >= DATA && tag(c) <= ELIM);
        crate::decl::constant_type(item(m, g, DATA, aux(c) / PAIR), c)
    }
}

/// The body of a DEF likewise; none if it has none, or its seal is shut. A body that is still to come is a limit.
#[inline(always)]
pub fn body_text(m: &mut M, g: &G, cx: T, c: T) -> T {
    if tag(c) != DEF {
        return none();
    }
    let it = entry(m, g, c);
    if advice::door::opens(&mut m.adv, cx, c, it) {
        kid(it, 1)
    } else {
        none()
    }
}
