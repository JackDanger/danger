# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The model of x86-64 and Linux, as the antt libraries X86 and X86User."""

load("//logic/linux/table:model.bzl", "copy_model")

_FOLDERS = ["x86", "x86-user"]

_BUILD = """load("{rules}", "antt_library")

antt_library(name = "{name}", deps = {deps}, folder = "{folder}", jobs = 8, project = "project.json")
"""

def _x86_model_impl(rctx):
    copy_model(rctx, Label(":model.lock"), is_whole = True)

    for index, name in enumerate(_FOLDERS):
        file = Label(":%s/antt-project.json" % name)
        project = json.decode(rctx.read(file))
        rctx.rename("locked/%s/antt/%s" % (name, project["name"]), name + "/src")

        # Under its usual name, antt would prefer it to the file that an editor reads.
        project.pop("src")
        rctx.file(name + "/project.json", json.encode(project), executable = False)
        rctx.file(name + "/BUILD.bazel", _BUILD.format(
            rules = Label("//bazel:antt.bzl"),
            name = name,
            deps = ["//" + it for it in _FOLDERS[:index]],
            folder = file.package + "/" + name,
        ), executable = False)
    rctx.delete("locked")

x86_model = repository_rule(implementation = _x86_model_impl)
