# Static tooling

*Written by Codex (AI).*

## Checks we run

| Check | Command | What it catches |
|---|---|---|
| Strict Lean build | `lake build --wfail --iofail` | Type and proof errors, warnings such as `sorry`, and unexpected build output. |
| Axiom dependency guards | Included in the strict build | Changes to the axioms a headline theorem depends on, via `#guard_msgs in #print axioms`. |
| Staged patch | `git diff --cached --check` | Whitespace errors and conflict markers introduced by the staged changes. |
| Repository layout | `uv run --locked python -m tools.check_layout` | Missing or misplaced group and exploration entry files in the working tree. |
| Python tooling diagnostics | `uv run --locked basedpyright` | Type errors and other diagnostics from basedpyright's `all` profile in `tools/`. |

Use a current uv and `uv sync --locked` to set up the pinned Python environment.
The lockfile also pins the Node executable that basedpyright launches from the Python environment.

The Lean build can pass with a missing companion or group README.
The [layout check](README.md#layout) reads only file and directory names and stops at the first error.
It requires each directory directly under `Ex/` to be a group
and catches topics hidden inside support directories.
Run the layout checker's fixtures with `uv run --locked python -m unittest tools.test_check_layout`.

## Checks to add

- **Local documentation links.** Check that links to files and headings resolve.
  Also check that a reader can reach each companion from the root README through Markdown links.
  All the links in a catalog can work while entire topics are missing.

## Lean source formatting

A formatter would keep generated and handwritten proofs in a consistent style
and reduce mechanical edits during review.
Our [Lean pin](lean-toolchain) predates the
[first-party formatter](https://github.com/leanprover/lean4/pull/15218).
The initial implementation integrated with the language server and had no command-line check.

Revisit when there’s a version we can pin and run as a check on our proof files.
A fork of the first-party formatter is an option if we have specific rules
that justify maintaining one.

## Choosing tools

**Start with a failure worth catching.**
State which inputs a check covers and what a failure should report.
Prefer a diagnostic that names the file, the rule, and the offending input.
The command should distinguish a clean result, a rule violation, and an incomplete run.
A check that reads the working tree and a check that reads staged files can give different answers.
Record which snapshot the command examines.

**Require evidence that the check works.**
Run a small valid fixture and a deliberately broken one.
Assert the exit status and the expected diagnostic so a crash can't pass as detection.
Test representative project inputs and any edge cases the tool claims to support.
For a formatter, include a second run that produces identical output and run the relevant build on the formatted fixture.
Use expectations based on the rule itself. Tests generated from a tool's current output can preserve its mistakes.

**Judge maintenance by compatibility and a path to fixes.**
Prefer an identifiable source, a pin we can reproduce, and documented support for the versions and file formats we use.
Run the fixtures again when the tool, its dependencies, or the input format changes.
Consider how a defect would get fixed if upstream stopped responding.
A mature tool can stay useful for years. A stale tool that silently skips syntax we use can give a clean result on broken input.
AI-generated code and tests earn trust through the same evidence. A plausible description and a recent release say little about whether the tool catches our failures.

**Keep the default run predictable.**
Prefer checks that leave tracked inputs alone and run locally once dependencies are installed.
Make any fixing mode explicit.
Account for runtime, dependencies, and recurring false positives before making a check a gate.
Record the command and its scope here when it becomes part of the workflow.
