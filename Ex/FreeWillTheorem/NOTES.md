# The Free Will Theorem

*Formalization and analysis by Codex (AI). The Peres checker, data, and certificate are adapted from Zayn Blore with attribution in the source files.*

Conway and Kochen consider two separated experiments on twinned spin-1 particles.
Alice chooses an orthogonal triple of axes. Bob chooses one axis.
Alice observes exactly one zero and two ones (SPIN), and the results agree on a matching axis (TWIN).
MIN concerns which settings are available and how each reply depends on the distant choice.
Here “free” concerns what earlier information can fix.
[Conway–Kochen, *The Strong Free Will Theorem*, §§2–4](https://arxiv.org/pdf/0807.3286#page=4)

The formalization proves the finite obstruction and two results about earlier information.
The first uses a single jointly available pair of local histories.
The second rules out determination of Alice's response in any boost under explicit
assumptions about conditional possibilities and the content of her earlier data.
The interpretation of MIN needed for each result is stated below.

## From SPIN and TWIN to a forbidden coloring

Bob's settings are the 33 Peres rays.
Alice's are the 16 triads of the configuration and 24 triples that complete its other orthogonal pairs.
Take the cross product to complete each pair. The Lean proof checks these are nonzero orthogonal
directions and that each labeled match really is Bob's direction.
It also checks the converse, including that the third coordinate of a completed pair
has no physical match with a ray in Bob's menu. Opposite signs represent the same axis.
[Settings](Settings.lean) · [Real geometry](Peres/Geometry.lean) · [Complete matching](Peres/Matching.lean)

Represent Alice's answer by the index of the unique zero and mark zero by `true` on Bob's side.
This builds SPIN into the types. TWIN is agreement whenever Bob's ray is one of Alice's axes.
If Alice has a table indexed by triples and Bob a table indexed by rays, Bob's table would color the configuration.
Every listed triad must have exactly one zero. An orthogonal pair cannot both have zero,
because Alice can use a triple containing that pair.
The coloring contradicts the checked Peres certificate.
If Bob may use Alice's setting, he can simply agree with her on each match and the contradiction disappears.
[Local obstruction and its control case](Tables.lean)

The checker, certificate, coordinate identities and dot product proof are adapted from
Zayn Blore's Apache-2.0 development. The completed axes, matching proofs, and locality
arguments are added here. The source files retain Blore's notices.
[Pinned upstream source](https://github.com/zblore/kochen-specker-lean/tree/a9f552a11188809b15ba14ef2db5a2a8ecd3c83b) ·
[Checker](Peres/Checker.lean) · [Data](Peres/Data.lean)

## When do the tables exist?

**Two functional responses.** An admissible run specifies both settings and both responses.
Suppose each response is a function of its own setting and named earlier data.
Suppose that **one pair** of earlier data values can occur together at every matching setting pair.
Fix those values. TWIN on the admitted runs gives agreement across the two local tables.
This formalizes the contradiction at that pair of data values.
It needs coverage only on matching settings. [Hidden-state result](Experiment.lean)

It is insufficient to show that every setting pair is compatible with Alice's data
and that every setting pair is compatible with Bob's data, separately.
We give a model with both properties where every pair of data values also occurs somewhere.
Each response is already in its respective earlier data.
TWIN rules out some joint combinations of both data and settings.
This example identifies a premise of the table argument without claiming the histories could
be physically prepared that way.
[Separate-availability countermodel](Countermodels.lean)

Cator and Landsman make their shared-state requirement explicit by taking the settings and
the shared hidden state to be jointly surjective. In their formulation both parties measure triples.
We prove the finite restriction of that version too. Take Bob's value at a ray
from a chosen triple containing it, then use agreement to recover the single-ray table.
[Cator–Landsman, Theorem 4.2](https://arxiv.org/pdf/1402.1972#page=6) ·
[Two-triple proof](TwoTriples.lean)

**One functional response.** Fix an attained common background.
Require that varying the remote setting preserve each *possible* local response at that background.
This means any admitted run can be matched by a run with the new remote setting
and the same background, local setting, and local response.
In particular, changing both settings in succession supplies joint availability.
Suppose Alice's result is fixed by the background and the two settings.
Preservation under changing Bob's setting then makes Alice's result a function of her setting alone at this background.
For a fixed ray, any one of Bob's possible answers can be retained as Alice's setting varies.
Use TWIN to obtain the forbidden coloring from those retained answers.
The proof never assumes Bob is deterministic.
[Proof using conditional possibilities](Support.lean)

**A smaller condition on independence.** At a fixed background, suppose every matching
pair of settings occurs. Compare two setting pairs that each force a unique answer on
the same wing. If its local setting is the same, require those forced answers to agree.
Alice's determinism would fix an answer on every matching pair. TWIN would then fix
Bob's answer there, even if his answers off matches are open.
Comparing the forced values suffices to build both tables.
Preservation of all possible responses implies this condition.
[Proof using forced responses](Forced.lean)

## What the boosts give us

The spacing of the experiments permits a boost in which Alice's response event precedes
Bob's setting event and another in which Bob's response event precedes Alice's setting event.
We prove both orders for spacelike separation using the time component of a boost,
up to its positive scale factor. The recorded outcomes belong to the same runs in all boosts.
[Spacetime order](Spacetime.lean)

The order relation is a geometric fact.
For the frame-relative argument we supply the following separate causal premise.
If an earlier response has already occurred in a boost, changing the later remote setting
preserves every possible value of that response at the same common background.
The boosts supply the instances of this premise required by the one-particle proof.
The boost in which someone claims that Alice's earlier data determine her response can be any boost.
There is a second version using the smaller condition above and explicit coverage of the matches.
It applies the two locality premises for forced values in the two working frame orders.
[Frame-relative statement](Frames.lean)

If the response were determined in that candidate boost, two runs at the common background
would have to differ in their earlier data and their responses.
They share a setting pair, which may differ from the actual run's settings.
If the earlier data are fixed by the common background and settings, no such determination is possible.
A finite ordered window of records has a first differing item for the witness pair.
Suppose some finite prefix resolves the answer for every comparison at that background
where the two runs share a setting pair. There is a **least resolving prefix** for
those comparisons. Two runs agree up to its last item and differ there and in the answer.
[Difference before readout](Onset.lean)

The distinction between the onset of a response and its readout matters here.
A register can already contain the answer before the later detector record.
That makes the readout a function of earlier information.
The extra earlier information can still differ at fixed settings and background,
and our example admits both that behavior and the conditional preservation premise.
The schedule and the example's register have explicit spacetime positions.
The type of earlier data carries no time coordinates of its own.
The earliest resolving prefix gives an informational boundary in a supplied ordering.
The theorem gives no location or continuous first instant for the new information.
[Register example](Readout.lean)

## How this compares to the published Strong Free Will Theorem

Conway and Kochen state their conclusion about Alice and begin the proof with
functional hypotheses for both wings, in possibly different frames.
Their proof separates the settings from setting-independent data and invokes MIN and TWIN
to move to local tables. It treats an influencing new bit as part of the response at its onset.
The paired result here isolates the joint comparison needed when those two tables use different data.
The one-particle proof compares forced values on matching settings at a fixed background
and requires no global response function for Bob. The other proof assumes preservation
of possible local responses conditional on the background.
[Conway–Kochen, §3 proof and §4 on the onset](https://arxiv.org/pdf/0807.3286#page=5)

**Scope of the formal claim.** Both conditions above are explicit readings of the
independence used in the one-particle argument.
Conway and Kochen's appendix gives a functional reading of MIN in the presence
of the functional hypothesis. Even using the smaller condition, we must say why that
reading applies to cells at the specified common background where Bob's value is
forced by TWIN. The Lean result makes that application a premise.
It also does not infer joint setting accessibility merely from the failure of
settings to be functions of the past.
Claiming the published statement verbatim would require justifying those bridges,
and explaining how the modeled onset and background represent the paper's earlier properties.
The 2006 FIN formulation and Kochen's distinct 2022 proposal remain separate targets.
[Conway–Kochen, Appendix (ii)](https://arxiv.org/pdf/0807.3286#page=10) ·
[Original 2006 statement](https://arxiv.org/abs/quant-ph/0604079) ·
[Kochen's 2022 statement](https://arxiv.org/abs/2207.06295)

There is a concrete reason to be careful about independence.
In Goldstein, Tausk, Tumulka and Zanghì's third example, Alice's zero index has a uniform law.
Bob agrees on matches and uses an independent draw off matches.
The marginal probabilities stay the same under changes to the remote setting.
With the draws preassigned and held fixed, Bob's deterministic response depends on the remote setting.
Lean checks the marginal counts and the failure of the local functional condition.
The example concerns SPIN, TWIN and remote-setting invariance of the marginal probabilities.
The rest of the quantum predictions are outside this example.
[Goldstein et al., pp. 3–4](https://arxiv.org/pdf/0905.4641#page=3) ·
[Preassigned seed model](Seeds.lean)
