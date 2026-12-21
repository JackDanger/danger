// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The power series whose quotients are the curves.

use crate::marker::Model;

/// A sum of the terms `t^k / k!`, each of them added, subtracted or left out.
#[derive(Clone, Copy)]
pub(super) enum Series {
    One,
    Exp,
    ExpM1,
    Sinh,
    Cosh,
    Sin,
    Cos,
    NegCos,
}

impl Model for Series {
    ghost Value = { specs.series.Series };
    ghost One = { specs.series.One };
    ghost Exp = { specs.series.Exp };
    ghost ExpM1 = { specs.series.ExpM1 };
    ghost Sinh = { specs.series.Sinh };
    ghost Cosh = { specs.series.Cosh };
    ghost Sin = { specs.series.Sin };
    ghost Cos = { specs.series.Cos };
    ghost NegCos = { specs.series.NegCos };
}

impl Series {
    pub(super) fn has(self, k: u64) -> bool
        ensures { result ≡ specs.series.has self k }
    {
        match self {
            Series::One => k == 0,
            Series::Exp => true,
            Series::ExpM1 => k != 0,
            Series::Sinh | Series::Sin => k % 2 == 1,
            Series::Cosh | Series::Cos | Series::NegCos => k % 2 == 0,
        }
    }

    pub(super) fn subtracts(self, k: u64) -> bool
        ensures { result ≡ specs.series.subtracts self k }
    {
        match self {
            Series::Sin | Series::Cos => k % 4 >= 2,
            Series::NegCos => k % 4 < 2,
            _ => false,
        }
    }
}
