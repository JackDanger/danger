# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Modified by Jack Danger for Danger, 2026

"""What a build picks for all of its crates, as in `--//bazel:max_type_depth=256`."""

_LimitInfo = provider(doc = "A limit's words for the command line.", fields = ["words"])

def _limit_impl(ctx):
    value = ctx.build_setting_value
    if value and not value.isdigit():
        fail("%s has to be a number" % ctx.label)
    return _LimitInfo(words = ["--" + ctx.label.name.replace("_", "-"), value] if value else [])

limit = rule(
    doc = "An empty value means the compiler's default. It is a string, since an int flag has only 31 bits.",
    implementation = _limit_impl,
    build_setting = config.string(flag = True),
)

# Each is the compiler's option of that name.
LIMITS = [
    "max_constant_steps",
    "max_copied_static_bytes",
    "max_expanded_bytes",
    "max_foreign_types",
    "max_guarded_alternatives",
    "max_implied_bounds",
    "max_interpreted_block_bytes",
    "max_interpreted_call_depth",
    "max_interpreted_elements",
    "max_interpreted_steps",
    "max_macro_depth",
    "max_macro_steps",
    "max_nested_screenings",
    "max_nested_solvers",
    "max_type_depth",
    "search_depth",
]

_SwitchInfo = provider(doc = "A switch's value.", fields = ["value"])

def _switch_impl(ctx):
    return _SwitchInfo(value = ctx.build_setting_value)

switch = rule(
    doc = "A build setting that is on or off. `--//bazel:library_debug_assertions=false` compiles and proves the standard library's crates without debug assertions, as a release library. `--//bazel:panic_unwind=true` builds every crate with `--panic unwind`, so the library's `cfg(panic = \"unwind\")` code is the one checked and proved; the interpreter and LLVM back end run it.",
    implementation = _switch_impl,
    build_setting = config.bool(flag = True),
)

_StepLimitInfo = provider(doc = "AnTT per-declaration step limit override.", fields = ["value"])

def _step_limit_impl(ctx):
    value = ctx.build_setting_value
    if value and (not value.isdigit() or int(value) == 0):
        fail("%s has to be a positive integer" % ctx.label)
    return _StepLimitInfo(value = value)

step_limit = rule(
    doc = "Per-declaration AnTT step limit (`--//bazel:proof_step_limit=200000000`). Empty uses AnTT's default (50,000,000).",
    implementation = _step_limit_impl,
    build_setting = config.string(flag = True),
)

LIMIT_ATTRIBUTES = {
    "_library_debug_assertions": attr.label(default = "//bazel:library_debug_assertions"),
    "_panic_unwind": attr.label(default = "//bazel:panic_unwind"),
    "_proof_step_limit": attr.label(default = "//bazel:proof_step_limit"),
    "_limits": attr.label_list(default = ["//bazel:" + name for name in LIMITS]),
}

def proof_step_limit_value(ctx, override = ""):
    """Returns the effective AnTT step limit string, or empty for AnTT's default."""
    if override:
        if not override.isdigit() or int(override) == 0:
            fail("%s: proof_step_limit / step_limit has to be a positive integer" % ctx.label)
        return override
    flag = getattr(ctx.attr, "_proof_step_limit", None)
    return flag[_StepLimitInfo].value if flag else ""

def has_debug_assertions(ctx, is_library):
    """A crate's own `debug_assertions`, and for the standard library's crates the build's `library_debug_assertions` too."""
    if not getattr(ctx.attr, "debug_assertions", True):
        return False
    switch = getattr(ctx.attr, "_library_debug_assertions", None)
    return not (is_library and switch and not switch[_SwitchInfo].value)

def panic_words(ctx):
    """`--panic unwind` when the build's `panic_unwind` is on."""
    switch = getattr(ctx.attr, "_panic_unwind", None)
    return ["--panic", "unwind"] if switch and switch[_SwitchInfo].value else []

def limit_words(ctx, max_type_depth = -1):
    """A `max_type_depth` that isn't negative takes the place of the build's."""
    if max_type_depth < 0:
        return [word for it in ctx.attr._limits for word in it[_LimitInfo].words]
    others = [it for it in ctx.attr._limits if it.label.name != "max_type_depth"]
    return [word for it in others for word in it[_LimitInfo].words] + ["--max-type-depth", str(max_type_depth)]
