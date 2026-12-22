# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("//bazel:logic.bzl", "logic_test")
load("//bazel:proofs.bzl", "rattle_logic")

rattle_logic(
    name = "logic",
    axioms = [
        "Postulates.digit",
        "Prim.Axiom.ac",
        "Prim.Axiom.lem",
    ],
    libraries = {
        "//antt:reals_classical": "reals_classical",
        "//tests/prover/axioms/postulates": "Postulates",
    },
    visibility = [":__subpackages__"],
)

logic_test(
    name = "refusals_test",
    size = "large",
    compiler = "//bazel:rattle",
    data = [
        "//bazel:hash_library.sh",
        "//tests/prover:steps.sh",
    ],
    program = "refusals.sh",
)
