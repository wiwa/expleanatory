# expleanatory

Exploratory Lean-verified ramblings.

A personal collection of mostly AI-generated Lean 4 formalizations.
Start with the [formalizations](#formalizations) below.
Each exploration has a short English companion explaining the question,
what the proof establishes and where the assumptions matter.

## Layout

The Lean library lives under `Ex/`, with public imports in [`Ex.lean`](Ex.lean).
A group brings related explorations together. An exploration can have follow-up questions of its own.

```text
Project/
├── README.md         Project overview, build, license, then topic catalog
├── Ex.lean           Public imports for the library
└── Ex/
    └── Topic*

Topic<Name> = Group<Name> | Exploration<Name>

Group<Name>
├── <Name>.lean        Public imports for the group
└── <Name>/
    ├── README.md      Why the group exists and how its questions relate
    ├── Support*       Lean models shared by multiple topics in the group
    └── Topic+

Exploration<Name>
└── <Name>/
    ├── Main.lean      The question and its main Lean results
    ├── COMPANION.md   The question and takeaways in plain English
    ├── NOTES.md?      Technical detail and references
    ├── Support*       Supporting Lean files or directories
    └── Exploration*   Follow-up explorations with their own questions
```

`?` means optional, `*` means zero or more, and `+` means one or more.
Keep `Main.lean`, `COMPANION.md` and `NOTES.md` inside explorations.
Inside a topic, a directory with no entry files of its own and no sibling import file
counts as support. Support directories can nest, but they can't contain topics.
For example, [`Peres/`](Ex/FreeWillTheorem/Peres/) holds the geometry
and coloring proof used in the Free Will Theorem.

## Build

Use Git 2.30 or newer for the [SHA-256 history](https://docs.github.com/en/repositories/creating-and-managing-repositories/about-repositories#about-sha-256-repositories).
Install [Lean with Elan](https://lean-lang.org/install/manual/).
From the repository root, fetch the prebuilt Mathlib cache and run the strict build.

```sh
lake exe cache get
lake build --wfail --iofail
```

See [static tooling](statics.md) for the checks and [AGENTS.md](AGENTS.md) for the proof conventions.

## License

[Apache License 2.0](LICENSE)

## Formalizations

- [Free will](Ex/FreeWill/README.md) explores what it would take for a decision or an outcome to be up to the person.
- [The Conway–Kochen Free Will Theorem](Ex/FreeWillTheorem/COMPANION.md) asks whether the past can fix
  a particle's response when two distant experimenters can freely choose what to measure.
