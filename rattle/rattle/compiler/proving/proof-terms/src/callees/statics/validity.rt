// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values that unsafe code computed, and that their types do not allow. antt would refuse them with no word of why.

use super::start_and_length;
use crate::builder::Builder;
use crate::{Blame, Unsupported};
use mir::{Constant, Declaration, Static};
use types::{IntTy, Scalar};

const NOT_A_CHAR: &str = "this uses a constant or a static with a `char` that is out of range";

const NOT_A_BOOL: &str = "this uses a constant or a static with a `bool` that is neither 0 nor 1";

const NOT_UTF8: &str = "this uses a constant or a static with a `&str` that isn't UTF-8";

const OTHER_TYPE: &str = "a constant or a static that points to a number of another type";

impl<'a> Builder<'a> {
    pub(crate) fn check_bits(&self, scalar: Scalar, bits: u128) -> Result<(), Unsupported> {
        match scalar {
            Scalar::Char if bits > 0x10_ffff || (0xd800 <= bits && bits <= 0xdfff) => self.invalid(
                NOT_A_CHAR,
            ),
            Scalar::Bool if bits > 1 => self.invalid(NOT_A_BOOL),
            _ => Ok(()),
        }
    }

    pub(super) fn check_scalars(
        &self,
        scalar: Scalar,
        constants: &[Constant<'a>],
    ) -> Result<(), Unsupported> {
        for constant in constants {
            if let Constant::Scalar(ty, bits) = constant {
                if is_other_number(scalar, *ty) {
                    return self.unsupported(OTHER_TYPE);
                }
                self.check_bits(scalar, *bits)?;
            }
        }
        Ok(())
    }

    pub(super) fn check_text(&self, text: &Constant<'a>) -> Result<(), Unsupported> {
        match self.bytes_of(text) {
            Some(bytes) if std::str::from_utf8(&bytes).is_err() => self.invalid(NOT_UTF8),
            _ => Ok(()),
        }
    }

    /// A repeated byte comes once, which is UTF-8 just if more of it are.
    fn bytes_of(&self, text: &Constant<'a>) -> Option<Vec<u8>> {
        let Constant::Aggregate(_, _, fields) = text else {
            return None;
        };
        let (id, length) = start_and_length(fields.clone().next()?)?;
        let Declaration::Static(Static { initial, .. }) = self.plan.read_only(id)?.mir().get()
        else {
            return None;
        };

        let mut bytes = Vec::new();
        for part in self.array_parts(initial, length).ok()? {
            let Constant::Scalar(_, bits) = part else {
                return None;
            };
            bytes.push(u8::try_from(bits).ok()?);
        }
        if length == 0 { None } else { Some(bytes) }
    }

    fn invalid(&self, what: &'static str) -> Result<(), Unsupported> {
        let mut refusal = Unsupported::at(self.walk.point, what);
        refusal.3 = Blame::Source;
        Err(refusal)
    }
}

fn is_other_number(scalar: Scalar, ty: mir::Ty) -> bool {
    match (scalar, ty) {
        (Scalar::Int(IntTy::Usize), mir::Ty::Usize) | (Scalar::Int(IntTy::Isize), mir::Ty::Isize) =>
            false,
        (Scalar::Int(IntTy::Usize | IntTy::Isize) | Scalar::Bool, mir::Ty::Int(_)) => true,
        (Scalar::Int(int), mir::Ty::Int(it)) => {
            int.is_signed() != it.is_signed() || int.mask().count_ones() != it.width()
        }
        (Scalar::Char, mir::Ty::Int(it)) => it.is_signed() || it.width() != 32,
        (Scalar::Int(_) | Scalar::Char, mir::Ty::Bool | mir::Ty::Usize | mir::Ty::Isize) => true,
        _ => false,
    }
}
