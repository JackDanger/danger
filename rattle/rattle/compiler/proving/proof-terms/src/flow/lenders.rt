// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A local stays past its scope while a field is lent from under an invariant that is behind it.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::Variable;

impl<'a> Builder<'a> {
    pub(crate) fn keep_past_scope(&mut self, variable: Variable<'a>) -> Result<(), Unsupported> {
        // One that mentions a `dyn`'s hidden type has no local outside its opening.
        if let Some(unopened) = self.openings.unopened
            && unopened.outermost().local(variable.index()).is_none()
        {
            self.restore_inside(self.function.places().of(variable), None)?;
            return self.give_up_variable(variable);
        }
        self.walk.past_scope.push(variable);
        Ok(())
    }
}
