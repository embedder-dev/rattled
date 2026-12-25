# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""What a build picks for all of its crates, as in `--//bazel:max_type_depth=256` or `--//bazel:target=thumbv8m.main-none`."""

_LimitInfo = provider(doc = "A limit's words for the command line.", fields = ["words"])

# What `--//bazel:target` may name. The default is x86_64-linux.
TARGETS = ["x86_64-linux", "thumbv8m.main-none"]

def _limit_impl(ctx):
    value = ctx.build_setting_value
    if ctx.label.name == "target":
        if value and value not in TARGETS:
            fail("%s has to be one of %s" % (ctx.label, ", ".join(TARGETS)))
    elif value and not value.isdigit():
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
    "target",
]

LIMIT_ATTRIBUTES = {
    "_limits": attr.label_list(default = ["//bazel:" + name for name in LIMITS]),
}

def _for_the_chip_impl(_settings, _attr):
    return {"//bazel:target": "thumbv8m.main-none"}

def _for_the_host_impl(_settings, _attr):
    return {"//bazel:target": ""}

# A bare-metal program's crates are always built for its chip. What doesn't depend on the target, which is
# the tools and the logic, goes back to the default, or Bazel would build it a second time for them.
for_the_chip = transition(implementation = _for_the_chip_impl, inputs = [], outputs = ["//bazel:target"])
for_the_host = transition(implementation = _for_the_host_impl, inputs = [], outputs = ["//bazel:target"])

def builds_for_linux(ctx):
    """Whether the build is for x86-64 Linux, as it is unless `--//bazel:target` names another. Only then are there objects."""
    for it in ctx.attr._limits:
        if it.label.name == "target":
            return it[_LimitInfo].words in ([], ["--target", "x86_64-linux"])
    return True

def limit_words(ctx, max_type_depth = -1):
    """A `max_type_depth` that isn't negative takes the place of the build's."""
    if max_type_depth < 0:
        return [word for it in ctx.attr._limits for word in it[_LimitInfo].words]
    others = [it for it in ctx.attr._limits if it.label.name != "max_type_depth"]
    return [word for it in others for word in it[_LimitInfo].words] + ["--max-type-depth", str(max_type_depth)]
