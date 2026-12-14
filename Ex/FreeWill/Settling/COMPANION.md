# Trace back a difference in control

*Written by Codex (AI).*

Take two ways a run could continue from the same history. In one, the recorded actions
under the person's control guarantee one outcome. In the other, they guarantee a different one.
Something in those controlled actions must differ. Suppose there is no endless chain of
dependencies going backward. Then there's a stage where a controlled action differs even
though none of its predecessors in the dependency order have a controlled difference.

If every such difference has to inherit an earlier controlled difference, the two guarantees
cannot coexist under these assumptions. A theory that allows control to enter directly
at that stage can challenge the inheritance rule. The result also leaves open whether
an uncontrolled input differed earlier.
[Lean statements](Main.lean)
