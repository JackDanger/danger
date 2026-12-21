// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each `use` and each function names something that is missing or private.

#![dialect(Rust)]

// id: absent
// id: app::Absent
// id: app::inner::Absent
// id: low::Absent
// id: low::nested::Absent

mod inner {
    struct Private;

    pub struct Public;
}

use absent::Public;
use inner::Private;
use low::Hidden;
use low::nested::Absent as Other;

fn in_root(_: Absent) {}

fn in_module(_: inner::Absent) {}

fn in_dependency(_: low::Absent) {}
