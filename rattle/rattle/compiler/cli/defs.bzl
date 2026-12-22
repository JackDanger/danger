# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Hashes the compiler's source, for the header of each file that it writes."""

_SourcesInfo = provider("The source of a crate and of those below it.", fields = ["files"])

def _below(deps):
    return [dep[_SourcesInfo].files for dep in deps]

def _collect_impl(_target, ctx):
    # The bootstrap hashes only these, and a crate's folder can also hold licenses.
    files = [file for file in getattr(ctx.rule.files, "srcs", []) if file.extension == "rt"]
    return [_SourcesInfo(files = depset(files, transitive = _below(getattr(ctx.rule.attr, "deps", []))))]

_collect = aspect(implementation = _collect_impl, attr_aspects = ["deps"])

def _sources_impl(ctx):
    return [DefaultInfo(files = depset(ctx.files.srcs, transitive = _below(ctx.attr.deps)))]

_sources = rule(
    implementation = _sources_impl,
    attrs = {
        "deps": attr.label_list(aspects = [_collect]),
        "srcs": attr.label_list(allow_files = True),
    },
)

def all_sources(name, crate, leaving_out = []):
    """The source of this package's crate and of those below it.

    It doesn't depend on `crate` or on `leaving_out`, so those can depend on the hash.
    """
    left_out = [native.package_relative_label(label) for label in leaving_out]
    _sources(
        name = name,
        srcs = native.glob(["src/**/*.rt"]),
        visibility = ["//compiler/cli:__pkg__"],
        deps = [dep for dep in native.existing_rule(crate)["deps"] if native.package_relative_label(dep) not in left_out],
    )
