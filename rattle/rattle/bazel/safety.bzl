# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Rules for the crates of //compiler/cli/bootstrap. Each also declares NAME.safe, which proves the crate safe."""

load("//bazel:rules.bzl", "rattle_binary", "rattle_library")

# One crate's proof can take most of 32 GiB. Asking for this many cores makes it run alone on such a machine.
_THREADS = 12

def _safe(dep):
    label = Label(dep)
    return label.same_package_label(label.name + ".safe") if dep.startswith("//compiler/") else dep

def _with_ghosts(name):
    """If the proof needs ghost code, this copies the source with that added, and returns the attributes for it."""
    patches = native.glob(["ghost.patch"], allow_empty = True)
    if not patches:
        return {}

    srcs = native.glob(["src/**"])
    copies = ["safe/" + file for file in srcs]
    native.genrule(
        name = name + "_source",
        srcs = srcs + patches,
        outs = copies,
        cmd = "cp -RL %s/src $(RULEDIR)/safe && patch -s -p1 -d $(RULEDIR)/safe < $(location %s)" % (native.package_name(), patches[0]),
        tags = ["manual"],
    )
    return {"root": "safe/src/lib.rt", "srcs": copies}

def _with_proof(rule, name, deps = [], **kwargs):
    rule(name = name, proved = False, deps = deps, **kwargs)
    kwargs |= _with_ghosts(name + ".safe")
    rule(name = name + ".safe", tags = ["manual"], threads = _THREADS, deps = [_safe(dep) for dep in deps], **kwargs)

def provable_library(name, **kwargs):
    _with_proof(rattle_library, name, **kwargs)

def provable_binary(name, **kwargs):
    _with_proof(rattle_binary, name, **kwargs)
