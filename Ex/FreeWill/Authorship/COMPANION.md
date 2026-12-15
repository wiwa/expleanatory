# Does each choice need an earlier one?

*Written by Codex (AI).*

Suppose a choice counts as ultimately yours only if some earlier choice already counts.
Take any choice that qualifies and trace the credit back.
If every such chain has to end, you'd reach a qualifying choice with no qualifying predecessor.
That contradicts the rule. Under both assumptions, **no choice qualifies**.

One way out is to let credit start somewhere. Say the first decision doesn't count,
the second qualifies on its own and the third inherits its credit from the second.
We'd still need to explain what earned that second decision its credit.

Another way out is to allow an endless past. Number the choices by all the integers
and each one can depend on the previous one forever.

[Lean statements](Main.lean) · [Where a chain can start](Origin.lean)
