# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The model's table of system calls and all that it imports, as one antt library.

Adapted from the earlier Rattle's rule x86_src.
"""

load(":model.bzl", "copy_model")

_NAME = "RattleCallTable"

def _renamed(text):
    for theirs in ["X86", "X86User"]:
        parts = text.split(theirs + ".")
        out = [parts[0]]
        for before, after in zip(parts, parts[1:]):
            is_path = after[:1].isupper() and not (before[-1:].isalnum() or before.endswith("_"))
            out.append((_NAME if is_path else theirs) + "." + after)
        text = "".join(out)
    return text

def _call_table_impl(rctx):
    children = {}
    for path in copy_model(rctx, Label(":model.lock")):
        module = path.split("/", 3)[3]
        rctx.file("src/" + module, _renamed(rctx.read("locked/" + path)), executable = False)
        parent = "src"
        for part in module.removesuffix(".antt").split("/"):
            children.setdefault(parent, {})["pub mod %s\n" % part] = None
            parent += "/" + part
    for parent, lines in children.items():
        if not rctx.path(parent + ".antt").exists:
            rctx.file(parent + "/Lib.antt", "".join(lines.keys()), executable = False)
    rctx.delete("locked")

    # Under its usual name, antt would prefer it to the file that an editor reads.
    project = json.decode(rctx.read(Label(":antt-project.json")))
    project.pop("src")
    rctx.file("project.json", json.encode(project), executable = False)
    rctx.file("BUILD.bazel", """load("%s", "antt_library")

antt_library(name = "table", folder = "%s", project = "project.json")
""" % (Label("//bazel:antt.bzl"), Label(":model.lock").package), executable = False)

call_table = repository_rule(implementation = _call_table_impl)
