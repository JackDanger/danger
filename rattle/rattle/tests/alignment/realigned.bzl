# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Links and runs a program after raising the alignment of its statics."""

load("//bazel:limits.bzl", "LIMIT_ATTRIBUTES", "limit_words")
load("//bazel:rules.bzl", "CrateInfo")

def _realigned_test_impl(ctx):
    objects = ctx.attr.crate[CrateInfo].objects.to_list()
    tools = [ctx.executable._rattle, ctx.executable._realign]
    images = [ctx.executable.image] if ctx.attr.image else []
    text = """#!/bin/sh -e
{realign} {widest} {own} $TEST_TMPDIR/object
{rattle} link --crate-name {name} --output $TEST_TMPDIR/program --unproved {limits} {image} $TEST_TMPDIR/object {others}
$TEST_TMPDIR/program {widest}
""".format(
        rattle = tools[0].short_path,
        realign = tools[1].short_path,
        widest = ctx.attr.widest,
        name = ctx.attr.crate.label.name.split(".")[0],
        limits = " ".join(limit_words(ctx)),
        image = " ".join(["--image " + file.short_path for file in images]),
        own = " ".join([file.short_path for file in objects if file.owner == ctx.attr.crate.label]),
        others = " ".join([file.short_path for file in objects if file.owner != ctx.attr.crate.label]),
    )

    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(script, text, is_executable = True)
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles(tools + images + objects))]

realigned_test = rule(
    implementation = _realigned_test_impl,
    attrs = LIMIT_ATTRIBUTES | {
        "crate": attr.label(providers = [CrateInfo]),
        "image": attr.label(executable = True, cfg = "target"),
        "widest": attr.string(),
        "_rattle": attr.label(default = "//bazel:rattle", executable = True, cfg = "target"),
        "_realign": attr.label(default = "//tests/alignment/realign", executable = True, cfg = "target"),
    },
    test = True,
)
