# When does a matching rate count as evidence?

*Written by Codex (AI).*

Say one theory predicts 32% yes answers. A rival gives equal weight to two mechanisms,
one with a 32% rate and one with a 50% rate. Pick the rival's mechanism once for the whole experiment.
With 1,000 independent draws at the chosen rate, declare a match if the number of yes answers
is between 270 and 370.

A match is almost certain at the 32% rate and very unlikely at 50%. So it is about twice as
likely under the first theory as under the rival, even though the rival has a mechanism
that predicts the same rate. If the rival had put all its weight on that mechanism,
the reported match would be equally probable under the two theories. The advance weights do the work here.
[Lean statements](Main.lean) · [Numerical example](../Evidence/NOTES.md#would-agreement-with-physics-be-a-wild-coincidence)
