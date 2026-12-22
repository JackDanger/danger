# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Takes files from the model of x86, and only those that a lock has the sums of."""

def _find(rctx):
    """Returns the folder that $X86_MODEL names, or else the one beside this workspace."""
    named = rctx.getenv("X86_MODEL")
    if named:
        return rctx.path(named)
    workspace = rctx.path(Label("//:MODULE.bazel")).realpath.dirname
    beside = workspace.dirname.get_child("x86-model")
    rctx.watch(beside)
    if beside.exists:
        return beside
    fail("%s is missing: put the model of x86 there, or set X86_MODEL to its absolute path" % beside)

def _without_license(text):
    """A release begins each file with a comment that the lock's sums leave out."""
    if text.startswith("-- Copyright "):
        lines = text.split("\n")
        for at, line in enumerate(lines):
            if line.startswith(("-- SPDX-License-Identifier: ", "-- Modified by ")):
                return "\n".join(lines[at + 1:])
            if not line.startswith("--"):
                break
    return text

def _path(line):
    sum, _, path = line.partition("  ")
    if not sum.isalnum() or path.startswith("/") or ".." in path:
        fail("This line of a lock isn't a sum and a path inside the model: " + line)
    return path

def _others(model, paths):
    """Returns what else is in the libraries that have these files."""
    known = {}
    for path in paths:
        parts = path.split("/")
        for end in range(3, len(parts) + 1):
            known[model.get_child(*parts[:end])] = None
    return [it for folder in known if folder.is_dir for it in folder.readdir() if it not in known]

def copy_model(rctx, lock, is_whole = False):
    """Copies a lock's files to locked/, and fails if one is missing or differs.

    Args:
      rctx: the repository's context.
      lock: the label of a list that sha256sum wrote.
      is_whole: whether to fail if their libraries have any other file.

    Returns:
      Their paths, which are like x86/antt/X86/Base/Bits.antt.
    """
    paths = [_path(line) for line in rctx.read(lock).splitlines()]
    model = _find(rctx)
    differs = "The model of x86 in %s differs from %s:\n" % (model, rctx.path(lock))

    for path in paths:
        file = model.get_child(path)
        if not file.exists:
            fail(differs + path + " is missing")
        rctx.file("locked/" + path, _without_license(rctx.read(file)), executable = False)

    compared = rctx.execute(["sha256sum", "--check", "--quiet", "--strict", lock], working_directory = "locked")
    if compared.return_code:
        fail(differs + compared.stdout + compared.stderr)
    others = _others(model, paths) if is_whole else []
    if others:
        fail(differs + "%s isn't in the lock" % others[0])
    return paths
