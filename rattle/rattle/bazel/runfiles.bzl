# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Paths for a test's arguments."""

def runfile(path):
    """Returns where a test finds `path` of this workspace, which need not be the root one."""
    repository = native.repo_name()
    return "../%s/%s" % (repository, path) if repository else path
