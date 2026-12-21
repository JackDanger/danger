-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- What os's goals are stated with, besides its contracts.
mod invariants {𝓁} where
use Rattle.core.types {𝓁} as core_types
use Rattle.os.types {𝓁} as types
from RattleDescriptions.ThreadLocal {𝓁} use ThreadLocalItem
from RattleLanguage.Types use instance_of, to_args
from RattleLanguage.Value use aggregate, no_provenance, ptr, to_values
from RattleOwnership.Model use nil
from RattleOwnership.Name {𝓁} use concrete_of
from RattleOwnership.Values use raw_pointer_type
from std.List use [], ◌∷◌

abbrev pub thread_local-REGISTERED : ThreadLocalItem
thread_local-REGISTERED = record {
  type = λ _. types.thread_local-Registered-name;
  model = nil;
  value = λ _.
      let cell = instance_of core_types.cell-UnsafeCell-head.id (to_args [ raw_pointer_type ]) in
      let no_node = ptr (record { address = 0; provenance = no_provenance }) in
      aggregate (concrete_of (types.thread_local-Registered-name)) 0
        (to_values [ aggregate cell 0 (to_values [ no_node ]) ]);
}
