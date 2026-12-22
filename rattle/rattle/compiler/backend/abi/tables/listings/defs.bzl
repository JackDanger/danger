# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Makes a crate from the text that an antt definition computes."""

load("//bazel:antt.bzl", "AnttLibraryInfo")
load("//bazel:rules.bzl", "rattle_library")

_COMMAND = """
set -euo pipefail
tree=$(mktemp -d)
trap 'rm -rf "$tree"' EXIT
{lay_out} "$tree" "$@"
cat {header} > {out}
{antt} nf --whole --no-cache "$tree/{module}" {definition} | tr -d '"' >> {out}
"""

def _printed_impl(ctx):
    library = ctx.attr.library[AnttLibraryInfo]
    out = ctx.actions.declare_file("src/lib.rt")

    ctx.actions.run_shell(
        command = _COMMAND.format(
            antt = ctx.executable._antt.path,
            definition = ctx.attr.definition,
            header = ctx.file.header.path,
            lay_out = ctx.file._lay_out.path,
            module = library.folder + "/src/" + ctx.attr.module,
            out = out.path,
        ),
        arguments = [ctx.actions.args().add_all(library.layout)],
        inputs = depset([ctx.file.header], transitive = [library.sources]),
        tools = [ctx.executable._antt, ctx.file._lay_out],
        use_default_shell_env = True,
        outputs = [out],
    )
    return [DefaultInfo(files = depset([out]))]

_printed = rule(
    implementation = _printed_impl,
    attrs = {
        "definition": attr.string(),
        "header": attr.label(allow_single_file = True),
        "library": attr.label(providers = [AnttLibraryInfo]),
        "module": attr.string(),
        "_antt": attr.label(default = "@antt_src//:antt", executable = True, cfg = "target"),
        "_lay_out": attr.label(default = "//bazel:lay_out.sh", allow_single_file = True),
    },
)

def printed_crate(name, deps, logic, large = False, **printing):
    _printed(name = name + "_source", tags = [], **printing)
    rattle_library(name = name, srcs = [name + "_source"], const_eval = True, root = name + "_source", large = large, logic = logic, proves_on_build = False, deps = deps)
