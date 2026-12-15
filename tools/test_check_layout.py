"""Valid and invalid repository trees for the layout checker."""

from collections.abc import Generator
from contextlib import contextmanager
from os import environ
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
from unittest import TestCase

from tools.check_layout import (
    Directory,
    Exploration,
    Group,
    LayoutError,
    Project,
    Support,
    make_project,
    walk_project,
)


def make_files(root: Path, *names: str) -> None:
    for name in names:
        path = root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        # Deliberately invalid contents. The check only needs the paths.
        _ = path.write_text("File contents are outside the layout check.\n", encoding="utf-8")


@contextmanager
def valid_tree() -> Generator[Path]:
    with TemporaryDirectory() as directory:
        root = Path(directory)
        make_files(
            root,
            "README.md",
            "Ex.lean",
            "Ex/Group.lean",
            "Ex/Group/README.md",
            "Ex/Group/Topic/Main.lean",
            "Ex/Group/Topic/COMPANION.md",
            "Ex/Group/Support/Defs.lean",
            "Ex/Group/Support/More/Helpers.lean",
            "Ex/Second.lean",
            "Ex/Second/README.md",
            "Ex/Second/Topic/Main.lean",
            "Ex/Second/Topic/COMPANION.md",
        )
        yield root


def run_check(root: Path) -> subprocess.CompletedProcess[str]:
    script = Path(__file__).resolve().with_name("check_layout.py")
    return subprocess.run(
        [sys.executable, str(script)],
        cwd=root,
        env=environ | {"PATH": ""},
        check=False,
        capture_output=True,
        text=True,
    )


class LayoutTests(TestCase):
    def test_library_can_start_without_groups(self) -> None:
        with TemporaryDirectory() as directory:
            root = Path(directory)
            make_files(root, "README.md", "Ex.lean")
            (root / "Ex").mkdir()
            self.assertEqual(make_project(walk_project(root)).groups, ())

    def test_complete_layout_passes_without_lean(self) -> None:
        with valid_tree() as root:
            result = run_check(root)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("Repository layout check passed.", result.stdout)

    def test_project_models_nested_explorations_and_shared_support(self) -> None:
        with valid_tree() as root:
            make_files(
                root,
                "Ex/Group/Shared.lean",
                "Ex/Group/Topic/NOTES.md",
                "Ex/Group/Topic/Followup/Main.lean",
                "Ex/Group/Topic/Followup/COMPANION.md",
            )
            paths = walk_project(root)
        project = make_project(paths)
        match project:
            case Project(groups=(
                Group(
                    topics=(Exploration(notes=notes, topics=(Exploration(path=followup),)),),
                    support=(Support(Directory()), Support(Path() as shared)),
                ),
                Group(topics=(Exploration(),)),
            )):
                self.assertEqual(notes, Path("Ex/Group/Topic/NOTES.md"))
                self.assertEqual(followup, Path("Ex/Group/Topic/Followup"))
                self.assertEqual(shared, Path("Ex/Group/Shared.lean"))
            case _:
                self.fail(f"Unexpected project hierarchy: {project}")

    def test_missing_entries_fail(self) -> None:
        for path, message in (
            ("Ex/Group.lean", "missing group entry"),
            ("Ex/Group/README.md", "missing group entry"),
            ("Ex/Group/Topic/COMPANION.md", "missing exploration entry"),
            ("Ex/Second/Topic/Main.lean", "missing exploration entry"),
            ("Ex/Second.lean", "missing group entry"),
        ):
            with self.subTest(path=path), valid_tree() as root:
                (root / path).unlink()
                result = run_check(root)
                self.assertEqual(result.returncode, 1)
                self.assertEqual(result.stderr.strip(), f"{path}: {message}")

    def test_exploration_cannot_sit_directly_under_ex(self) -> None:
        for directory, files in (
            ("Standalone", ("Main.lean", "COMPANION.md")),
            ("Standalone", ("NOTES.md",)),
            ("Group", ("Main.lean",)),
            ("Group", ("COMPANION.md",)),
        ):
            with self.subTest(directory=directory, files=files), valid_tree() as root:
                make_files(root, *(f"Ex/{directory}/{name}" for name in files))
                result = run_check(root)
                self.assertEqual(result.returncode, 1)
                self.assertEqual(
                    result.stderr.strip(), f"Ex/{directory}/{files[0]}: only groups belong directly under Ex/"
                )

    def test_support_cannot_sit_directly_under_ex(self) -> None:
        with valid_tree() as root:
            make_files(root, "Ex/Support/Helpers.lean")
            result = run_check(root)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stderr.strip(), "Ex/Support.lean: missing group entry")

    def test_reports_first_problem(self) -> None:
        with valid_tree() as root:
            (root / "Ex/Group/README.md").unlink()
            (root / "Ex/Group/Topic/COMPANION.md").unlink()
            result = run_check(root)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(result.stderr.strip(), "Ex/Group/README.md: missing group entry")

    def test_misplaced_entry_files(self) -> None:
        misplaced = "explorations belong inside a group under Ex/"
        for path, message in (
            ("Main.lean", misplaced),
            ("COMPANION.md", misplaced),
            ("Ex/COMPANION.md", misplaced),
            ("Ex/NOTES.md", misplaced),
            ("Ex/Basic.lean", "group import file has no sibling directory"),
        ):
            with self.subTest(path=path), valid_tree() as root:
                make_files(root, path)
                with self.assertRaises(LayoutError) as error:
                    _ = make_project(walk_project(root))
                self.assertEqual(str(error.exception), f"{path}: {message}")

    def test_support_cannot_hide_a_topic(self) -> None:
        for files in (
            ("Main.lean",),
            ("Main.lean", "COMPANION.md"),
            ("README.md",),
        ):
            with self.subTest(files=files), valid_tree() as root:
                make_files(root, *(f"Ex/Group/Support/More/Hidden/{name}" for name in files))
                with self.assertRaises(LayoutError) as error:
                    _ = make_project(walk_project(root))
                self.assertEqual(
                    str(error.exception),
                    "Ex/Group/Support/More/Hidden: topic inside a support directory",
                )

    def test_group_and_exploration_markers_conflict(self) -> None:
        with valid_tree() as root:
            make_files(root, "Ex/Group/Topic/README.md")
            with self.assertRaises(LayoutError) as error:
                _ = make_project(walk_project(root))
        self.assertEqual(str(error.exception), "Ex/Group/Topic: has both group and exploration entry files")

    def test_group_requires_a_topic(self) -> None:
        with valid_tree() as root:
            make_files(root, "Ex/Empty.lean", "Ex/Empty/README.md", "Ex/Empty/Support.lean")
            with self.assertRaises(LayoutError) as error:
                _ = make_project(walk_project(root))
        self.assertEqual(str(error.exception), "Ex/Empty: group has no child topics")

    def test_group_can_contain_another_group(self) -> None:
        with valid_tree() as root:
            make_files(
                root,
                "Ex/Group/Nested.lean",
                "Ex/Group/Nested/README.md",
                "Ex/Group/Nested/Topic/Main.lean",
                "Ex/Group/Nested/Topic/COMPANION.md",
            )
            result = run_check(root)
        self.assertEqual(result.returncode, 0, result.stderr)

    def test_exploration_rejects_a_group(self) -> None:
        with valid_tree() as root:
            make_files(root, "Ex/Group/Topic/Nested/README.md")
            result = run_check(root)
        self.assertEqual(result.returncode, 1)
        self.assertEqual(
            result.stderr.strip(),
            "Ex/Group/Topic/Nested: an exploration's follow-ups must be explorations",
        )
