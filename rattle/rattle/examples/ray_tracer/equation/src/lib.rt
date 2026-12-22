// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The rendering equation, and how near the spec comes to it. `specs/` states both.

#![total]

ghost { from Rattle.equation.specs.Bias use BiasIsAtMostSpread, PictureShowsEstimate };
ghost {
  from Rattle.equation.specs.Furnace use FloorHasLittleSpread, FloorShowsItsColor, FurnaceIsOrdinary
};
ghost {
  from Rattle.equation.specs.Limit use SomeLightIsExpected, SomeSolutionExists, SpecConverges
};

/// It does nothing, and builds only if each theorem is proved.
pub fn holds<level l>()
where
    l >= 2,
    logic l
    ensures {
        BiasIsAtMostSpread × PictureShowsEstimate
        × SpecConverges × SomeLightIsExpected × SomeSolutionExists
        × FurnaceIsOrdinary × FloorShowsItsColor × FloorHasLittleSpread
    }
{}
