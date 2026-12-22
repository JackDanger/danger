// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

ghost { from Rattle.engine.specs.Inputs use AreInputs };
ghost { from Rattle.engine.specs.Reader use Extends, available };
ghost { from Rattle.engine.specs.Table use HasKey };
ghost { from RattleLemmas.Results use IfErr, IfOk };

use crate::reader::{Pending, Reader};
use crate::rules::Rules;

/// The code of a program's queries. The engine knows nothing else about them.
///
/// The engine doesn't keep a `Q`, so that may borrow what lasts for only one build.
pub trait Queries<Q>: Rules {
    /// It may run queries only once this key is set.
    ghost uses: { Q → Self-Key → Type 0 };

    /// Computes a key that hasn't been set as an input.
    ///
    /// It starts over after each `Pending`, so it should read first and work afterward.
    ///
    /// The engine tracks only `reader`, and won't rerun it when `queries`, a file or the clock changes.
    /// Nothing checks that, beyond the value having to meet `computes`, which can't mention them.
    fn run(
        queries: &Q,
        key: Self::Key,
        reader: &mut Reader<'_, Self>,
    ) -> Result<Self::Value, Pending<Self::Key>>
        requires unset { ¬ HasKey (available reader.old).inputs key }
        requires presumed { AreInputs (available reader.old).inputs (Self-Rules.presumes key) }
        requires used { AreInputs (available reader.old).inputs (uses queries.now) }
        ensures reader { Extends reader.old reader.new }
        ensures ok { IfOk result (Self-Rules.computes reader.new.reads key) }
        ensures pending { IfErr result (Self-Rules.needs reader.new.reads key) }
        ensures named {
            IfOk result (λ value. AreInputs (available reader.old).inputs (Self-Rules.names key value))
        }
        ensures next {
            IfErr result (λ next. AreInputs (available reader.old).inputs (Self-Rules.presumes next))
        };
}
