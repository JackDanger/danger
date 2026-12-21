// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

mod own {
    macro_rules! assert {
        ($($input:tt)*) => { () };
    }

    pub(crate) use assert;
}

mod user {
    use crate::own::*;

    fn check() {
        assert!(false);
    }

    fn check_in_block() {
        use crate::own::*;

        assert!(false);
    }
}

mod earlier {
    use super::*;

    fn check() -> bool {
        matches!(1, 1)
    }
}

#[macro_export]
macro_rules! matches {
    ($($input:tt)*) => { false };
}

mod later {
    use super::*;

    fn accepted() -> bool {
        matches!()
    }
}
