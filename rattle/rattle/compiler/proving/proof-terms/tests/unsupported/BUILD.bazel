# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

load("@rules_shell//shell:sh_test.bzl", "sh_test")

# These crates don't prove, so only their .dev scripts are run.
SCRIPTS = [
    "//%s/%s.dev" % (package_name(), crate)
    for crate in [
        "borrows:borrows",
        "bounds:bounds",
        "calls:calls",
        "data:data",
        "dyns:dyns",
        "early:futures",
        "early:pointers",
        "early:thread_locals",
        "early:unstated",
    ]
]

sh_test(
    name = "unsupported_test",
    size = "large",
    srcs = ["check.sh"],
    args = ["$(rootpath //compiler/proving/proof-terms:README.md)"] + ["$(rootpath %s)" % it for it in SCRIPTS],
    data = SCRIPTS + [
        "compare.awk",
        "//compiler/proving/proof-terms:README.md",
    ],
    tags = [
        "cpu:8",
    ],
)
