# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Keeps the logic's trusted definitions apart from its lemmas."""

load(":antt.bzl", "AnttLibraryInfo")

# A file with each item on one line, less the lines that are just a comment. A library may declare its own Proofs/.
_CODE = """code() {
    sed -E -e '/-}/!s/^ *--.*//' -e '/^ *$/d' -e '/^pub mod Proofs$/d' "$1" | sed -e :a -e '$!N' -e 's/\\n[[:blank:]}]/ /' -e ta -e P -e D
}
name='(^|[^[:alnum:]_])Proofs'"""

def _trusted_test_impl(ctx):
    info = ctx.attr.library[AnttLibraryInfo]
    lines = ["#!/bin/sh", "status=0", _CODE]
    for entry in info.layout.to_list():
        folder = entry.split("=")[0]
        is_below = any([(folder + "/").startswith(it + "/") for it in ctx.attr.below])
        if folder.endswith("/tests") or not (is_below or folder in ctx.attr.folders):
            lines.append("echo '%s is below a trusted library'; status=1" % folder)

    sources = [
        it
        for it in info.sources.to_list()
        if it.short_path.split("/src/")[0] in ctx.attr.folders and "/src/Proofs" not in it.short_path
    ]
    for it in sources:
        is_listed = it.short_path in ctx.attr.with_proofs
        lines.append("code {path} | grep -qE \"$name\" {test} {{ echo '{path} {wrong}'; status=1; }}".format(
            path = it.short_path,
            test = "||" if is_listed else "&&",
            wrong = "no longer imports Proofs/" if is_listed else "imports Proofs/",
        ))
        lines.append("code {path} | grep -E 'pub[[:blank:]]+(use|from)[[:blank:]]' | grep -E \"$name\" && {{ echo '{path} exports Proofs/'; status=1; }}".format(
            path = it.short_path,
        ))

    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(script, "\n".join(lines + ["exit $status", ""]), is_executable = True)
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles(sources))]

trusted_test = rule(
    doc = "Fails if a trusted library depends on a library of lemmas, or if one of its files imports Proofs/.",
    implementation = _trusted_test_impl,
    test = True,
    attrs = {
        "below": attr.string_list(doc = "The other folders that they may depend on."),
        "folders": attr.string_list(doc = "The trusted libraries."),
        "library": attr.label(doc = "The last of them.", providers = [AnttLibraryInfo]),
        "with_proofs": attr.string_list(doc = "The files that do import Proofs/."),
    },
)
