// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Theorems about the spec itself. `specs/` states them.

#![total]

/// It does nothing, and builds only if each theorem is proved.
pub fn hold<level l>()
where
    l >= 1,
    logic l
    ensures {
        specs.AimIsExact × specs.HitIsFirst × specs.HitIsUnique × specs.BallIsQuadratic
        × specs.HitIsNear × specs.MoreSlackAllowsMore
        × specs.EverySceneHasAPicture × specs.ExactRaysDecideZero
        × specs.NoAcne × specs.EmptySceneIsSky × specs.ShutRoomIsDark × specs.FullMoonIsBright
        × specs.DiceAreFair
    }
{}
