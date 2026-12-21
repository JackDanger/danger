# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

name = "driver"
defaultTargets = ["driver"]

# The flags of lean-zip's own programs.
moreLeancArgs = ["-flto", "-fno-semantic-interposition"]
moreLinkArgs = ["-flto", "-fno-semantic-interposition", "-O3"]

[[require]]
name = "lean-zip"
path = "zip"

[[require]]
name = "zipCommon"
path = "common"

[[lean_exe]]
name = "driver"
root = "Driver"
