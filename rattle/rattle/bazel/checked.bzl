# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Takes the logic's and the library's proof results from a release, in place of checking them.

With `--define checked=take`, each of their steps copies its outputs from build/checked, which is
trusted. With `--define checked=record`, each runs as usual and also packs them. Otherwise this does nothing.
"""

CHECKED_ATTRIBUTES = {
    "_checked": attr.label(default = "//:checked"),
    "_checked_by": attr.label(default = "//:bootstrapped", allow_single_file = True),
    "_checked_script": attr.label(default = "//bazel:checked.sh", allow_single_file = True),
}

def _is_released(label):
    # Building a program also proves NAME.tests of each crate below it.
    is_library = label == Label("//library/%s:%s" % (label.name.removesuffix(".tests"), label.name))
    return is_library or label in [Label("//bazel:checked_logic"), Label("//bazel:checked_linux_logic")]

def _as_file(ctx, files, **kwargs):
    return ctx.actions.args().add_all(files, **kwargs).use_param_file("%s", use_always = True).set_param_file_format("multiline")

def actions_for(ctx):
    """Gives `ctx.actions`, or a stand-in whose `run` and `run_shell` go through checked.sh."""
    mode = ctx.var.get("checked", "off")
    if mode not in ["off", "record", "take"]:
        fail("--define checked has to be off, record or take")
    if mode == "off" or not _is_released(ctx.label):
        return ctx.actions

    def run_shell(command, tools, arguments, inputs, outputs, progress_message, **kwargs):
        # A release has only the theorem of NAME.tests, and not the steps that running its tests adds.
        if ctx.label.name.endswith(".tests") and outputs[0].extension != "theorem":
            ctx.actions.run_shell(command = command, tools = tools, arguments = arguments, inputs = inputs, outputs = outputs, progress_message = progress_message, **kwargs)
            return

        # No other step reads antt's cache beside an output.
        results = _as_file(ctx, [file for file in outputs if file.extension != "cache"], expand_directories = False)
        words = [mode, ctx.bin_dir.path, ctx.label.repo_name, ctx.file._checked_by.path, _as_file(ctx, inputs), results, command]
        if mode == "take":
            folder, others = (ctx.label.workspace_root or ".") + "/build/checked", ctx.files._checked
            kwargs = {"mnemonic": "RattleTake", "progress_message": progress_message.replace("Checking", "Taking")}
        else:
            record = ctx.actions.declare_directory(outputs[0].basename + ".record")
            folder, others, outputs = record.path, [], outputs + [record]
            kwargs["progress_message"] = progress_message
            kwargs["execution_requirements"] = kwargs["execution_requirements"] | {"no-cache": ""}

        ctx.actions.run_shell(
            command = 'exec bash %s "$@"' % ctx.file._checked_script.path,
            arguments = words + [folder] + arguments,
            inputs = depset([ctx.file._checked_by, ctx.file._checked_script] + others, transitive = [inputs]),
            tools = tools,
            outputs = outputs,
            **kwargs
        )

    def run(executable, **kwargs):
        run_shell('exec %s "$@"' % executable.path, [executable], **kwargs)

    return struct(run = run, run_shell = run_shell)
