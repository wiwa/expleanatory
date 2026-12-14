# Static tooling

*Written by Codex (AI).*

This is an index of checks we run against the repository and the failures we want to catch next.
Each check should have a repeatable command, a stated scope, and a reason to run it.

## Checks we run

| Check | Command | What it catches |
|---|---|---|
| Strict Lean build | `lake build --wfail --iofail` | Type and proof errors, warnings such as `sorry`, and unexpected build output. |
| Axiom dependency guards | Included in the strict build | A headline theorem's reported axiom dependencies changing from the expected result in its `#guard_msgs in #print axioms` check. |
| Staged patch | `git diff --cached --check` | Whitespace errors and conflict markers introduced by the staged changes. |
| Repository layout | `uv run --locked python -m tools.check_layout` | Missing or misplaced group and exploration entry files in the working tree. |
| Python tooling diagnostics | `uv run --locked basedpyright` | Type errors and other diagnostics from basedpyright's `all` profile in `tools/`. |

Use a current uv and `uv sync --locked` to set up the pinned Python environment.
The lockfile also pins the Node executable that basedpyright launches from the Python environment.
The layout check uses directory and file names and stops at the first error.
It recognizes nested topics by their entry files. Unmarked nested directories count as support.
A Lean build can pass with a missing companion or group README.
[Directory layout](README.md#layout)

Run the layout checker's fixtures with `uv run --locked python -m unittest tools.test_check_layout`.

## Checks to add

- **Local documentation links.** Check that links to files and headings resolve.
  Moving an exploration or renaming its notes can leave the reader with a dead link.

## Lean source formatting

A formatter would keep generated and handwritten proofs in a consistent style
and reduce mechanical edits during review.
We’re deferring adoption because our Lean pin predates the first-party formatter
and upstream is still stabilizing its formatting rules.
[Upstream formatter](https://github.com/leanprover/lean4/pull/15218)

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
