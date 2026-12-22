-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A proof here knows that a box holds a handle, but not what that owns. So it can't make one.
-- Nor does it know that a `Text` owns such a box, so it can't pass one off as another type.

from RattleGenerated.Prelude use ThisTarget
mod proofs {𝓁} ⦃this_target : ThisTarget⦄ where
from Rattle.core.types {𝓁} use ffi-Handle-name, ffi-RustBox-name
from Rattle.handles.crate.goals {𝓁} use main-uses
from Rattle.handles.types {𝓁} use Text-name
from RattleDescriptions.Use {𝓁} use Use, locally, ownership
from RattleLanguage.Types use Concrete, instance_of
from RattleOwnership.Name {𝓁} use concrete_of
from native.Bool use eqb
from std.Bool use Bool, false, true
from std.List use any
from std.Path use refl, ◌≡◌

abbrev defines : Concrete → Use → Bool
defines (instance_of id _) (ownership other _) = eqb id other
defines type (locally _ it) = defines type it
defines _ _ = false

knows_the_box : any main-uses (defines (concrete_of ffi-RustBox-name)) ≡ true
unfolding any
knows_the_box = refl

lacks_the_handle : any main-uses (defines (concrete_of ffi-Handle-name)) ≡ false
unfolding any
lacks_the_handle = refl

lacks_the_text : any main-uses (defines (concrete_of Text-name)) ≡ false
unfolding any
lacks_the_text = refl
