# expleanatory

Exploratory Lean-verified ramblings.

This is a personal collection of mostly AI-generated Lean 4 formalizations.
[Pick a topic](#formalizations) to start with a short example in plain English.
The Lean proofs check what follows from the assumptions.
Often the interesting part is what happens when you change one.

## Layout

The immediate subdirectories of `Ex/` are groups of related explorations.
Start with the group's README.
In Lean, use `import Ex.FreeWillTheorem` for one group or [`import Ex`](Ex.lean) for the whole library.

```text
Project/
├── README.md         Project overview, build, license, then topic catalog
├── Ex.lean           Public imports for the library
└── Ex/
    └── Group*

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

- [Free will](Ex/FreeWill/README.md). If you decide to let a coin break a tie,
  what made the decision to use the coin yours?
- [The Conway–Kochen Free Will Theorem](Ex/FreeWillTheorem/README.md).
  If two experimenters can freely choose what to measure, can the past fix how a particle responds?
  Lean rules out a pair of fixed instruction sheets. Connecting that result to the whole past
  still takes additional assumptions.
