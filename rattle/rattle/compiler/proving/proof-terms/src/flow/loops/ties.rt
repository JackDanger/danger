// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a loop's head says of a variable's drop flags.

use crate::Unsupported;
use crate::builder::Builder;
use crate::flow::flags::Flag;
use crate::handles::Variable;
use crate::handles::steps::Join;
use crate::terms::expr::Expr;

impl<'a> Builder<'a> {
    /// As the checker's `Case`, with a tie for each flag that isn't known.
    pub(crate) fn tied_case(
        &mut self,
        variable: Variable<'a>,
        context: &Join<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, own) = (self.exprs, self.own_flags(variable));
        let (mut known, mut settings, mut open) = (Vec::new(), Vec::new(), Vec::new());
        for flag in &own {
            match self.flag_at_head(*flag, &own) {
                Some(is_set) => {
                    known.push((*flag, is_set));
                    settings.push(x.pair(flag.local, x.truth(is_set)));
                }
                None => open.push(*flag),
            }
        }

        let mut ties = Vec::new();
        for flag in &open {
            let mut if_set = known.clone();
            if_set.push((*flag, true));
            let moves = self.loans(variable, context, &if_set)?;
            let damage = self.with_breaks(variable, Some(flag.place), moves);
            ties.push(x.call(
                "a_tie",
                &[flag.local, self.excluded_by(*flag, &open), damage],
            ));
        }

        let unbroken = self.loans(variable, context, &known)?;
        let loans = self.with_breaks(variable, None, unbroken);
        Ok(x.call("tied_case", &[x.list(&settings), x.list(&ties), loans]))
    }

    fn own_flags(&self, variable: Variable<'a>) -> Vec<Flag<'a>> {
        let mut own = Vec::new();
        for flag in self.all_flags() {
            if self.function.places().root(flag.place) == variable {
                own.push(flag);
            }
        }
        own
    }

    fn flag_at_head(&self, flag: Flag<'a>, others: &[Flag<'a>]) -> Option<bool> {
        for other in others {
            if self.known_flag(other.place) == Some(true)
                && self.excludes(other.place, flag.place)
            {
                return Some(false);
            }
        }
        self.known_flag(flag.place)
    }

    fn excluded_by(&self, flag: Flag<'a>, others: &[Flag<'a>]) -> Expr<'a> {
        let mut excluded = Vec::new();
        for other in others {
            if self.excludes(other.place, flag.place) {
                excluded.push(other.local);
            }
        }
        self.exprs.list(&excluded)
    }
}
