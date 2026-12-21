# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# A hash table is not walked in table order. One copy of this file stands in each of
# the six crates the rule covers (antt-bytes, antt-cli, antt-formats, antt-text, antt-elab, antt): clippy reads the nearest clippy.toml
# at or above a crate's manifest and does not merge it with any other.
disallowed-types = [
    { path = "std::collections::HashMap", reason = "its iteration order is an accident: use antt_text::hashed::Map (TextMap for keys a text chooses), or a BTreeMap where a walk in order is the point" },
    { path = "std::collections::HashSet", reason = "its iteration order is an accident: use antt_text::hashed::Set (TextSet for keys a text chooses), or a BTreeSet where a walk in order is the point" },
]
