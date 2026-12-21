# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""A `--define` that takes only the listed values, so that a misspelled one doesn't build the default."""

def _choice_impl(ctx):
    value = ctx.var.get(ctx.label.name, ctx.attr.values[0])
    if value not in ctx.attr.values:
        fail("--define=%s=%s is unknown. The values are: %s" % (ctx.label.name, value, ", ".join(ctx.attr.values)))
    return config_common.FeatureFlagInfo(value = value)

choice = rule(
    doc = "Reads `--define=NAME=VALUE`, for a `config_setting`'s `flag_values`. The first value is the default.",
    implementation = _choice_impl,
    attrs = {"values": attr.string_list(mandatory = True, allow_empty = False)},
)
