// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading a scalar, or a struct of one integer that has an `impl Owns`.

use super::{NOT_WHOLE, Reading};
use crate::Unsupported;
use crate::builder::Builder;
use crate::terms::instances::Type;
use antt::Term;
use mir::Constant;
use types::Scalar;

const WIDE_POSITIVE: &str = "a constant or a static that holds an `isize` from 2^31 up to 2^32";

impl<'a> Builder<'a> {
    pub(super) fn read_scalars(
        &self,
        scalar: Scalar,
        constants: &[Constant<'a>],
    ) -> Result<Reading<'a>, Unsupported> {
        self.check_scalars(scalar, constants)?;
        self.check_plain(constants)?;
        let (reader, law) = match scalar {
            Scalar::Char => ("char_reader", "reads_char"),
            _ => ("scalar_reader", "reads_scalar"),
        };
        Ok(Reading {
            reader: self.exprs.library(reader),
            law: self.exprs.library(law),
        })
    }

    /// The reader computes `allows` on each value.
    pub(super) fn read_integers(
        &self,
        ty: &Type<'a>,
        allows: &Term,
        constants: &[Constant<'a>],
    ) -> Result<Reading<'a>, Unsupported> {
        let mut integers = Vec::new();
        for constant in constants {
            let Constant::Aggregate(_, _, fields) = constant else {
                return self.unsupported(NOT_WHOLE);
            };
            for field in fields.clone() {
                integers.push(field);
            }
        }
        self.check_plain(&integers)?;

        let (x, allows) = (self.exprs, self.import(allows, &[]));
        let named = [self.own_givens(), self.type_name(ty), allows];
        Ok(Reading {
            reader: x.call("integer_reader", &[allows]),
            law: x.apply(x.call("reads_integer", &named), &[x.refl(), x.refl()]),
        })
    }

    fn check_plain(&self, constants: &[Constant<'a>]) -> Result<(), Unsupported> {
        if has_wide_positive(constants) {
            self.unsupported(WIDE_POSITIVE)
        } else if !are_scalars(constants) {
            self.unsupported(NOT_WHOLE)
        } else {
            Ok(())
        }
    }
}

pub(super) fn are_scalars(constants: &[Constant<'_>]) -> bool {
    for constant in constants {
        if !matches!(constant, Constant::Scalar(..)) {
            return false;
        }
    }
    true
}

/// Such an `isize`'s bits are negative on a smaller target.
pub(super) fn has_wide_positive(constants: &[Constant<'_>]) -> bool {
    for constant in constants {
        if matches!(constant, Constant::Scalar(mir::Ty::Isize, bits) if *bits >> 31 == 1) {
            return true;
        }
    }
    false
}
