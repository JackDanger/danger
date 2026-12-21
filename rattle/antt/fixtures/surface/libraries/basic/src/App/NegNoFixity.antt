-- expect: reject [Scope] t
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- Module App.NegNoFixity, the reject twin of App.NegFixity: `¬◌` is Data.NegBare's, imported
-- explicitly, and Data.NegBare gives it no fixity, so none is in scope here — the prelude's
-- `infix 3` belongs to the prelude's `¬◌`, which this import shadows (docs/elaborator/
-- s3-scope-and-resolution.md (9): "an imported operator's fixity is the import's"). Using it in
-- operator form is therefore refused ("no fixity for it is in scope; it is imported without
-- one"); applying it by name, `¬◌ two`, would be fine. A checker that let the prelude's fixity
-- leak through would accept this file.
from basic.Data.Nat use ℕ, two
from basic.Data.NegBare use ¬◌

abbrev t : ℕ
t = ¬ two
