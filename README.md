# expleanatory

Exploratory Lean-verified ramblings.

A personal collection of small, mostly AI-generated Lean 4 formalizations. The initial example
checks that the Mathlib dependency works.

## Layout

- `Ex.lean`, `Ex/`: the library, namespace `Ex`. Depends on Mathlib.
- `Main.lean`: root of the `ex` executable.

## Build

Install [Lean with Elan](https://lean-lang.org/install/manual/). From the repository root, fetch the
prebuilt Mathlib cache and run the strict build.

```sh
lake exe cache get
lake build --wfail --iofail
```

Run the optional executable with `lake exe ex`.

## License

[Apache License 2.0](LICENSE)
