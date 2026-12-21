// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An opened `dyn` lacks the methods whose types depend on the impl that it hides. It and a bound may also lack
//! one that says `where Self: 'static`.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Need;
use crate::items::Member;
use crate::terms::instances::Type;

impl<'a> Builder<'a> {
    pub(crate) fn check_is_promised(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
    ) -> Result<(), Unsupported> {
        if self.openings.current().is_some()
            && member.declared.keeps_own_witness()
            && matches!(&self.in_own_scope(witness), Ok((terms, value, _)) if terms.opened_by(value).is_some())
        {
            return self.unsupported(
                "a use of an opened `dyn`'s method whose types depend on the impl that it hides",
            );
        }
        if member.declared.needs_static_self() && self.lacks_method(witness, member) {
            return self.unsupported(
                "a use of a method that says `where Self: 'static`, through a `dyn` or a bound that lacks it",
            );
        }
        Ok(())
    }

    fn lacks_method(&mut self, witness: &Type<'a>, member: Member<'a>) -> bool {
        let need = if statements::is_generic_method(member.declared) {
            Need::GenericMethod(witness.clone(), member)
        } else {
            Need::Method(witness.clone(), member)
        };
        self.is_assumed(witness)
            && self.root_of(witness).is_none()
            && self.position_of_need(&need).is_none()
    }
}
