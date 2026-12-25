"""The chip models of chip-model/ as antt libraries: the framework as Chip, and each chip that the
bridge uses as the translation of its Lean model and the glue that makes it a Platform."""

_BUILD = """load("{rules}", "antt_library")

antt_library(name = "{name}", axioms = {axioms}, deps = {deps}, folder = "{folder}", jobs = 8, project = "project.json")
"""

# Each library: the package that holds it, its folder in chip-model/, the folder that antt checks
# it in, the libraries that it mounts besides std and native, those libraries' packages, and the
# axioms beyond excluded middle and choice that it or a library below it lists.
_LIBRARIES = [
    struct(package = "", name = "framework", source = "framework/antt", folder = "build/chip-model/framework", mounts = {}, deps = [], axioms = []),
    struct(package = "stm32h5", name = "stm32h5", source = "chips/stm32h5/antt", folder = "build/chip-model/chips/stm32h5/antt", mounts = {}, deps = [], axioms = ["Stm32h5Lean.Base.Choice.eps"]),
    struct(
        package = "stm32h5/glue",
        name = "glue",
        source = "chips/stm32h5/glue",
        folder = "build/chip-model/chips/stm32h5/glue",
        mounts = {"Chip": "build/chip-model/framework", "Stm32h5Lean": "build/chip-model/chips/stm32h5/antt"},
        deps = ["//:framework", "//stm32h5"],
        axioms = ["Stm32h5Lean.Base.Choice.eps"],
    ),
]

def _find(rctx):
    """Returns the folder that $CHIP_MODEL names, or else chip-model beside this workspace."""
    named = rctx.getenv("CHIP_MODEL")
    if named:
        return rctx.path(named)
    workspace = rctx.path(Label("//:MODULE.bazel")).realpath.dirname
    beside = workspace.dirname.get_child("chip-model")
    if not beside.exists:
        fail("%s is missing: put the chip models there, or set CHIP_MODEL to its absolute path" % beside)
    return beside

def _up(folder):
    """The relative path from `folder` back to the top of the tree that antt checks."""
    return "/".join([".."] * len(folder.split("/")))

def _copy(rctx, models, library):
    source = models.get_child(*library.source.split("/"))
    project = json.decode(rctx.read(source.get_child("antt-project.json")))
    top = source.get_child(project.pop("src", "src"))
    rctx.watch_tree(top)
    into = library.package + "/" if library.package else ""

    # Starlark has no recursion, and a folder of a model is never this deep.
    folders = [(top, into + "src")]
    for _ in range(16):
        deeper = []
        for folder, to in folders:
            for entry in folder.readdir():
                if entry.is_dir:
                    deeper.append((entry, to + "/" + entry.basename))
                elif entry.basename.endswith(".antt"):
                    rctx.file(to + "/" + entry.basename, rctx.read(entry, watch = "no"), executable = False)
        folders = deeper
    if folders:
        fail("%s has folders too deep to copy" % top)

    up = _up(library.folder)
    mounts = {"native": up + "/antt/lib/native", "std": up + "/antt/lib"}
    for name, folder in library.mounts.items():
        mounts[name] = up + "/" + folder
    for name in project.get("mounts", {}):
        if name not in mounts:
            fail("%s mounts %s, which chip_model.bzl doesn't place" % (library.source, name))
    project["mounts"] = mounts
    rctx.file(into + "project.json", json.encode(project), executable = False)
    rctx.file(into + "BUILD.bazel", _BUILD.format(
        rules = Label("//bazel:antt.bzl"),
        name = library.name,
        axioms = json.encode(library.axioms),
        deps = json.encode(library.deps),
        folder = library.folder,
    ), executable = False)

def _chip_model_impl(rctx):
    models = _find(rctx)
    for library in _LIBRARIES:
        _copy(rctx, models, library)

chip_model = repository_rule(implementation = _chip_model_impl)
