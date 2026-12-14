# expleanatory

Exploratory Lean-verified ramblings.

A personal collection of mostly AI-generated Lean 4 formalizations.

## Layout

The Lean library lives under `Ex/`, with public imports in `Ex.lean`.
A group explains why several questions belong together.
An exploration asks one question and pairs its Lean results with a short English writeup.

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

## Build

Install [Lean with Elan](https://lean-lang.org/install/manual/). From the repository root, fetch the
prebuilt Mathlib cache and run the strict build.

```sh
lake exe cache get
lake build --wfail --iofail
```

[Static tooling](statics.md) documents the checks and their scope.

## License

[Apache License 2.0](LICENSE)

## Formalizations

- [Free will](Ex/FreeWill/README.md) explores what it would take for a decision or an outcome to be up to the person.
- [The Conway–Kochen Free Will Theorem](Ex/FreeWillTheorem/COMPANION.md) explores whether earlier information can fix the results of two spin measurements.
