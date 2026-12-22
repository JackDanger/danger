// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A const parameter is in its range, as the function's contract assumes.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Need;
use crate::certificate::known::Entry;
use crate::ownership::values::Typed;
use crate::terms::expr::count;
use crate::terms::instances::Instance;
use types::{IntTy, Parameter, Scalar};

impl<'a> Builder<'a> {
    pub(crate) fn has_const_parameter(&self) -> bool {
        for parameter in self.function.generics().parameters() {
            if matches!(parameter, Parameter::Const(_)) {
                return true;
            }
        }
        false
    }

    pub(crate) fn note_const_ranges(&mut self, entry: Entry<'a>) -> Result<(), Unsupported> {
        for (index, parameter) in self.function.generics().parameters().iter().enumerate() {
            if let Parameter::Const(name) = parameter {
                self.note_const_range(entry, name.as_str(), count(index))?;
            }
        }
        Ok(())
    }

    fn note_const_range(
        &mut self,
        entry: Entry<'a>,
        name: &str,
        index: u32,
    ) -> Result<(), Unsupported> {
        let parameter = Instance::parameter(index, &[]);
        let (x, limit) = (
            self.exprs,
            self.function.generics().const_limit(index as usize),
        );
        if self
            .position_of_need(&Need::Fits(parameter.clone(), limit))
            .is_none()
        {
            return Ok(());
        }

        let value = Typed::fixed(self.constant(&parameter));
        let (claim, proof) = match limit {
            Some(limit) => {
                let sides = [value, Typed::fixed(self.as_power(limit))];
                (
                    Typed::apply(x, x.library("NaturalLess"), &sides),
                    self.is_below(&parameter, limit),
                )
            }
            None => (
                self.in_range(Scalar::Int(IntTy::Usize), value),
                self.is_usize(&parameter)?,
            ),
        };
        self.add_fact(entry, &format!("generics-{name}"), claim, proof);
        Ok(())
    }
}
