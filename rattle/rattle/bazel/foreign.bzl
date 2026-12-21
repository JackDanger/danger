# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The image of a program that calls foreign code, which has all of that code and libc."""

load("@rules_cc//cc:cc_library.bzl", "cc_library")
load("@rules_rust//rust:defs.bzl", "rust_binary", "rust_common", "rust_library", "rust_library_group", "rust_static_library")
load(":proofs.bzl", "crate_name")
load(":rust.bzl", "RUSTC_FLAGS")

ForeignInfo = provider(
    doc = "The foreign code of a crate and of all the crates below it.",
    fields = {
        "crates": "A depset with the name of each that has any.",
        "shims": "A depset with a Rust crate for each of those, as rules_rust's DepVariantInfo.",
    },
)

FOREIGN_ATTRIBUTES = {
    "shims": attr.label(doc = "The result of `compile_shims`.", providers = [rust_common.crate_group_info]),
}

_GENERATED = {"edition": "2024", "tags": ["manual", "no-clippy", "no-rustfmt"]}

_LINK_OBJECT = '#[link(name = "%s", kind = "static", modifiers = "+verbatim")] unsafe extern "C" {}'

def foreign_info(ctx):
    own = [ctx.attr.shims[rust_common.crate_group_info].dep_variant_infos] if ctx.attr.shims else []
    below = [dep[ForeignInfo] for dep in ctx.attr.deps]
    return ForeignInfo(
        crates = depset([crate_name(ctx)] if own else [], transitive = [it.crates for it in below]),
        shims = depset(transitive = own + [it.shims for it in below]),
    )

def compile_shims(name, source, cc_deps, rust_deps):
    """Makes one foreign crate of a Rattle crate's shims, which also brings its C libraries."""
    rust_library(
        name = name + "_crate",
        srcs = [source],
        link_deps = cc_deps,
        rustc_flags = RUSTC_FLAGS,
        deps = rust_deps,
        **_GENERATED
    )
    rust_library_group(name = name, deps = [name + "_crate"], tags = ["manual"])

def _image_root_impl(ctx):
    shims = ctx.attr.crate[ForeignInfo].shims

    # The imports have `main`. Naming them here puts them before the archives that they refer to.
    lines = ["#![no_main]", _LINK_OBJECT % ctx.file.imports.basename] if ctx.file.imports else []

    # Only the crates that are named are linked.
    lines += ["extern crate %s;" % it.crate_info.name for it in shims.to_list()]

    root = ctx.actions.declare_file(ctx.label.name + ".rs")
    ctx.actions.write(root, "\n".join(lines) + "\n")
    return [DefaultInfo(files = depset([root])), rust_common.crate_group_info(dep_variant_infos = shims)]

_image_root = rule(
    implementation = _image_root_impl,
    attrs = {
        "crate": attr.label(providers = [ForeignInfo]),
        "imports": attr.label(allow_single_file = True),
    },
)

def link_image(name, crate, imports):
    """Runs the system's linker on a program's imports and its foreign code."""
    _image_root(name = name + "_root", crate = crate, imports = imports, tags = ["manual"])
    workspace = native.package_relative_label(imports).workspace_root
    rust_binary(
        name = name,
        srcs = [name + "_root"],
        compile_data = [imports],
        rustc_flags = ["-Lnative=$(BINDIR)/%s/%s" % (workspace, native.package_name())],
        deps = [name + "_root"],
        **_GENERATED
    )

def image_library(name, crate, imports, **kwargs):
    """Makes a C library of a crate's imports and its foreign code, for an image that other rules link."""
    _image_root(name = name + "_root", crate = crate, tags = ["manual"])
    rust_static_library(name = name + "_foreign_code", srcs = [name + "_root"], deps = [name + "_root"], **_GENERATED)

    # The toolchain lists this library after libc, which has some functions only in an archive.
    cc_library(name = name + "_libc", linkopts = ["-lc"], tags = ["manual"])
    cc_library(
        name = name,
        srcs = [imports],
        # A thread runs our code as it ends, so a shared object has to stay loaded.
        linkopts = ["-Wl,-z,nodelete"],
        linkstatic = True,
        deps = [name + "_foreign_code", name + "_libc"],
        alwayslink = True,
        **kwargs
    )
