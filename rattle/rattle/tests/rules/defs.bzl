# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""A test of which proofs a build would run. It reads the action graph, and builds nothing."""

load("//bazel:proofs.bzl", "ProofInfo")

_GraphInfo = provider(fields = {"actions": "A depset of a target's actions, and those of all the targets below it."})

def _graph_impl(target, ctx):
    below = []
    for name in dir(ctx.rule.attr):
        value = getattr(ctx.rule.attr, name)
        for it in value if type(value) == "list" else [value]:
            if type(it) == "Target" and _GraphInfo in it:
                below.append(it[_GraphInfo].actions)
    return [_GraphInfo(actions = depset(target.actions, transitive = below))]

_graph = aspect(implementation = _graph_impl, attr_aspects = ["*"])

def _needed_files(target):
    """Every file that Bazel needs to build the target."""
    makers = {file: action for action in target[_GraphInfo].actions.to_list() for file in action.outputs.to_list()}
    validations = getattr(target[OutputGroupInfo], "_validation", depset())
    pending = [target[DefaultInfo].files, target[DefaultInfo].default_runfiles.files, validations]

    needed = set()
    for _ in range(len(makers) + 1):
        found = set(depset(transitive = pending).to_list()) - needed
        needed |= found
        pending = [makers[file].inputs for file in found if file in makers]
    return needed

def _proves_test_impl(ctx):
    needed = _needed_files(ctx.attr.target)
    errors = ["doesn't prove %s" % crate.label for crate in ctx.attr.proves if crate[ProofInfo].theorem not in needed]

    # Every step of proving reads the checked logic.
    if not ctx.attr.proves and ctx.file._logic in needed:
        errors.append("runs a proof")

    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    lines = ['echo "Building %s %s."\n' % (ctx.attr.target.label, error) for error in errors]
    ctx.actions.write(script, "#!/bin/sh\n%sexit %d\n" % ("".join(lines), 1 if errors else 0), is_executable = True)
    return [DefaultInfo(executable = script)]

_proves_test = rule(
    implementation = _proves_test_impl,
    # Bazel doesn't run a tool's validations.
    attrs = {
        "proves": attr.label_list(providers = [ProofInfo], cfg = "exec"),
        "target": attr.label(aspects = [_graph], cfg = "exec"),
        "_logic": attr.label(default = "//bazel:checked_logic", allow_single_file = True, cfg = "exec"),
    },
    test = True,
)

def proves_test(**kwargs):
    """Checks that building `target` proves the crates in `proves`, or with none, that it runs no proof."""
    _proves_test(**dict(kwargs, size = "small"))
