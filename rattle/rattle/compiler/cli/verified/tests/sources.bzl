# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""A test that is given a program and all of its sources."""

_SourcesInfo = provider(
    doc = "A crate and all the crates below it.",
    fields = {
        "files": "A depset of their source Files.",
        "words": "A depset with NAME=ROOT,DEPENDENCY.. for each, with dependencies first.",
    },
)

def _gather_impl(target, ctx):
    deps = ctx.rule.attr.deps
    word = ",".join(["%s=%s" % (target.label.name, ctx.rule.file.root.short_path)] + [dep.label.name for dep in deps])
    return _SourcesInfo(
        files = depset([ctx.rule.file.root] + ctx.rule.files.srcs, transitive = [dep[_SourcesInfo].files for dep in deps]),
        words = depset([word], transitive = [dep[_SourcesInfo].words for dep in deps], order = "postorder"),
    )

_gather = aspect(implementation = _gather_impl, attr_aspects = ["deps"])

def _with_sources_impl(ctx):
    info = ctx.attr.program[_SourcesInfo]
    crates, paths, script = [ctx.actions.declare_file(ctx.label.name + it) for it in [".crates", ".paths", ".sh"]]
    ctx.actions.write(crates, "\n".join(info.words.to_list()) + "\n")
    ctx.actions.write(paths, "\n".join([it.short_path for it in info.files.to_list()]) + "\n")

    program = ctx.executable.program
    names = {"{crates}": crates.short_path, "{paths}": paths.short_path, "{program}": program.short_path}
    ctx.actions.expand_template(template = ctx.file.script, output = script, substitutions = names, is_executable = True)
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles([crates, paths, program], transitive_files = info.files))]

with_sources_test = rule(
    doc = "In the script, {crates} names a list of the arguments of `verified mir`, {paths} one of the source files, and {program} the program.",
    implementation = _with_sources_impl,
    attrs = {
        "program": attr.label(aspects = [_gather], cfg = "target", executable = True, mandatory = True),
        "script": attr.label(allow_single_file = True, mandatory = True),
    },
    test = True,
)
