# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The antt sources that the compiler reads when it proves a crate."""

load(":antt.bzl", "AnttLibraryInfo")

LogicInfo = provider(
    doc = "The logic's libraries.",
    fields = {
        "bases": "The `hashes` of each logic that this one adds to, at any depth.",
        "checked": "The File of antt's cache for the libraries, if they have been checked.",
        "hashes": "The File that lists the libraries, each with a hash of its files.",
        "roots": "Each library's name and a file directly in its src/, with dependencies first.",
        "sources": "A depset of the libraries' Files.",
    },
)

def _is_plain(name):
    return name.replace("_", "").isalnum()

def _root(files):
    """Returns a file directly in a library's src/, and checks that each is a module below that."""
    root = sorted(files, key = lambda file: len(file.dirname))[0]
    for file in files:
        names = file.path.removeprefix(root.dirname + "/").removesuffix(".antt").split("/")
        if not (root.dirname.endswith("/src") and file.path.startswith(root.dirname + "/") and all([_is_plain(it) for it in names])):
            fail("%s isn't a module of its library" % file.path)
    return root

def _logic_impl(ctx):
    base = ctx.attr.base[LogicInfo] if ctx.attr.base else None
    libraries = {}
    for target, name in ctx.attr.libraries.items():
        if name in libraries or base and name in base.roots:
            fail("the logic already has a library named %s" % name)
        if not _is_plain(name):
            fail("a library's name has only letters, digits and `_`, unlike %r" % name)
        libraries[name] = target[AnttLibraryInfo].srcs

    roots = {name: _root(files) for name, files in libraries.items()}
    sources = [file for files in libraries.values() for file in files]

    earlier = [base.hashes] if base else []
    lines = ["cat " + file.path for file in earlier]
    for name, files in libraries.items():
        folder = roots[name].dirname
        paths = " ".join([file.path.removeprefix(folder + "/") for file in files])
        lines.append("bash %s %s '%s' %s" % (ctx.file._script.path, name, folder.replace("'", "'\\''"), paths))

    hashes = ctx.actions.declare_file(ctx.label.name + ".hashes")
    ctx.actions.run_shell(
        command = "set -e\nexec > %s\n%s" % (hashes.path, "\n".join(lines)),
        inputs = [ctx.file._script] + earlier + sources,
        outputs = [hashes],
    )
    info = LogicInfo(
        bases = base.bases + earlier if base else [],
        checked = None,
        hashes = hashes,
        roots = (base.roots if base else {}) | roots,
        sources = depset(sources, transitive = [base.sources] if base else []),
    )
    return [info, DefaultInfo(files = info.sources), OutputGroupInfo(hashes = [hashes])]

logic = rule(
    implementation = _logic_impl,
    attrs = {
        "base": attr.label(doc = "A logic that this one adds to.", providers = [LogicInfo]),
        "libraries": attr.label_keyed_string_dict(doc = "Each library with its name, after those that it imports."),
        "_script": attr.label(default = "//bazel:hash_library.sh", allow_single_file = True),
    },
)

def _logic_test_impl(ctx):
    hashes = ctx.attr._logic[LogicInfo].hashes
    words = ["LOGIC_HASHES=" + hashes.short_path, ctx.executable.program.short_path, '"$TEST_TMPDIR/cache"']
    for name, root in ctx.attr._logic[LogicInfo].roots.items():
        words += [name, root.short_path.rpartition("/")[0]]

    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    tools = [ctx.executable.compiler] if ctx.attr.compiler else []
    words = ["RATTLE=" + tool.short_path for tool in tools] + words
    ctx.actions.write(script, "#!/bin/sh\nexec env %s\n" % " ".join(words + ['"$@"']), is_executable = True)
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles([ctx.executable.program, hashes] + tools + ctx.files.data + ctx.files._logic))]

logic_test = rule(
    doc = "Runs a program on a folder for antt's cache, each library's name and folder, and then the test's args. Their list is in $LOGIC_HASHES.",
    implementation = _logic_test_impl,
    test = True,
    attrs = {
        "compiler": attr.label(doc = "The program finds it in $RATTLE.", executable = True, cfg = "target"),
        "data": attr.label_list(allow_files = True),
        "program": attr.label(allow_files = True, executable = True, cfg = "target"),
        "_logic": attr.label(default = "//bazel:linux_logic"),
    },
)
