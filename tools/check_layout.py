"""Check the directory and file names in the repository's documented layout."""

from collections.abc import Callable
from dataclasses import dataclass
from pathlib import Path
import sys
from typing import Never


README = "README.md"
MAIN = "Main.lean"
COMPANION = "COMPANION.md"
NOTES = "NOTES.md"
LIBRARY = "Ex"
LIBRARY_IMPORT = f"{LIBRARY}.lean"
EXPLORATION_FILES = (MAIN, COMPANION, NOTES)
MISPLACED_EXPLORATION = f"explorations belong inside a group under {LIBRARY}/"


class LayoutError(ValueError):
    def __init__(self, path: Path, message: str) -> None:
        super().__init__(f"{path.as_posix()}: {message}")


@dataclass(frozen=True)
class Directory:
    path: Path
    files: frozenset[str]
    directories: tuple[Directory, ...]

    def contains(self, name: str) -> bool:
        return name in self.files or any(child.path.name == name for child in self.directories)


@dataclass(frozen=True)
class ProjectPaths:
    files: frozenset[str]
    root_exploration_files: tuple[str, ...]
    library: Directory | None


@dataclass(frozen=True)
class Support:
    entry: Path | Directory


@dataclass(frozen=True)
class Group:
    """The import file sits beside the group directory, as in Ex/FreeWill.lean."""

    path: Path
    import_file: Path
    readme: Path
    topics: tuple[Topic, *tuple[Topic, ...]]
    support: tuple[Support, ...]


@dataclass(frozen=True)
class Exploration:
    path: Path
    main: Path
    companion: Path
    notes: Path | None
    topics: tuple[Exploration, ...]
    support: tuple[Support, ...]


type Topic = Group | Exploration


@dataclass(frozen=True)
class Project:
    readme: Path
    import_file: Path
    groups: tuple[Group, ...]


def walk_directory(root: Path, path: Path) -> Directory:
    entries = sorted((root / path).iterdir())
    return Directory(
        path,
        frozenset(entry.name for entry in entries if entry.is_file()),
        tuple(
            walk_directory(root, path / entry.name)
            for entry in entries
            if entry.is_dir() and not entry.is_symlink()
        ),
    )


def walk_project(root: Path) -> ProjectPaths:
    return ProjectPaths(
        frozenset(name for name in (README, LIBRARY_IMPORT) if (root / name).is_file()),
        tuple(name for name in EXPLORATION_FILES if (root / name).exists()),
        walk_directory(root, Path(LIBRARY)) if (root / LIBRARY).is_dir() else None,
    )


def group_import_name(directory: Directory) -> str:
    return f"{directory.path.name}.lean"


def remaining_files(directory: Directory, reserved: tuple[str, ...] = ()) -> tuple[Path, ...]:
    # A matching directory claims its sibling import. An unpaired Lean file
    # can be support inside a topic, but is an error directly under Ex/.
    imports = {group_import_name(child) for child in directory.directories}
    names = directory.files.difference(reserved, imports)
    return tuple(directory.path / name for name in sorted(names))


def require_file(path: Path, files: frozenset[str], message: str) -> Path:
    if path.name not in files:
        raise LayoutError(path, message)
    return path


def make_group(parent: Directory, directory: Directory) -> Group:
    path = directory.path
    import_path = parent.path / group_import_name(directory)
    import_file = require_file(import_path, parent.files, "missing group entry")
    readme = require_file(path / README, directory.files, "missing group entry")
    topics, support = decode_children(directory, (README,), make_group)
    if not topics:
        raise LayoutError(path, "group has no child topics")
    first, *rest = topics
    return Group(path, import_file, readme, (first, *rest), support)


def make_exploration(directory: Directory) -> Exploration:
    path = directory.path
    main = require_file(path / MAIN, directory.files, "missing exploration entry")
    companion = require_file(path / COMPANION, directory.files, "missing exploration entry")
    notes = path / NOTES if NOTES in directory.files else None
    topics, support = decode_children(directory, EXPLORATION_FILES, reject_group_in_exploration)
    return Exploration(path, main, companion, notes, topics, support)


def reject_group_in_exploration(_parent: Directory, directory: Directory) -> Never:
    raise LayoutError(directory.path, "an exploration's follow-ups must be explorations")


def exploration_entry(directory: Directory) -> str | None:
    return next((name for name in EXPLORATION_FILES if directory.contains(name)), None)


def topic_markers(parent: Directory, directory: Directory) -> tuple[bool, bool]:
    # One marker identifies a topic even when its other required file is missing.
    group = parent.contains(group_import_name(directory)) or directory.contains(README)
    return group, exploration_entry(directory) is not None


def check_support(directory: Directory) -> None:
    # A topic needs an unbroken path of groups or explorations up to Ex/.
    for child in directory.directories:
        if any(topic_markers(directory, child)):
            raise LayoutError(child.path, "topic inside a support directory")
        check_support(child)


def decode_topic[G: Group](
    parent: Directory,
    directory: Directory,
    decode_group: Callable[[Directory, Directory], G],
) -> G | Exploration | Support:
    match topic_markers(parent, directory):
        case True, False:
            return decode_group(parent, directory)
        case False, True:
            return make_exploration(directory)
        case True, True:
            raise LayoutError(directory.path, "has both group and exploration entry files")
        case False, False:
            check_support(directory)
            return Support(directory)


def decode_children[G: Group](
    directory: Directory,
    reserved: tuple[str, ...],
    decode_group: Callable[[Directory, Directory], G],
) -> tuple[tuple[G | Exploration, ...], tuple[Support, ...]]:
    children = tuple(decode_topic(directory, child, decode_group) for child in directory.directories)
    return (
        tuple(child for child in children if not isinstance(child, Support)),
        (
            *(child for child in children if isinstance(child, Support)),
            *(Support(path) for path in remaining_files(directory, reserved)),
        ),
    )


def make_top_level_group(library: Directory, directory: Directory) -> Group:
    if (entry := exploration_entry(directory)) is not None:
        raise LayoutError(directory.path / entry, f"only groups belong directly under {LIBRARY}/")
    return make_group(library, directory)


def make_project(paths: ProjectPaths) -> Project:
    readme = require_file(Path(README), paths.files, "missing root file")
    import_file = require_file(Path(LIBRARY_IMPORT), paths.files, "missing root file")
    if paths.root_exploration_files:
        entry = Path(paths.root_exploration_files[0])
        raise LayoutError(entry, MISPLACED_EXPLORATION)
    library = paths.library
    if library is None:
        raise LayoutError(Path(LIBRARY), "missing library directory")
    if (entry := exploration_entry(library)) is not None:
        raise LayoutError(library.path / entry, MISPLACED_EXPLORATION)

    groups = tuple(make_top_level_group(library, child) for child in library.directories)
    for path in remaining_files(library):
        if path.suffix == ".lean":
            raise LayoutError(path, "group import file has no sibling directory")
    return Project(readme, import_file, groups)


def main() -> int:
    try:
        _ = make_project(walk_project(Path.cwd()))
    except LayoutError as error:
        print(error, file=sys.stderr)
        return 1
    except OSError as error:
        print(f"Layout check incomplete: {error}", file=sys.stderr)
        return 2
    print("Repository layout check passed.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
