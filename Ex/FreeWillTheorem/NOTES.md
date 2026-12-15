# The Free Will Theorem

*Formalization and analysis by Codex (AI). The Peres checker, data, and certificate are adapted from Zayn Blore with attribution in the source files.*

Conway and Kochen consider two separated experiments on twinned spin-1 particles.
Alice measures squared spin along three mutually perpendicular axes. Bob measures it along one.
Alice observes exactly one zero and two ones (SPIN), and the results agree on a matching axis (TWIN).
MIN concerns which settings are available and how each reply depends on the distant choice.
Here “free” concerns what earlier information can fix.
[Conway–Kochen, *The Strong Free Will Theorem*, §§2–4](https://arxiv.org/pdf/0807.3286#page=4)

The formalization starts with a finite obstruction to local instruction sheets.
There are two ways to apply it to earlier information.
One asks whether both responses could be fixed by local histories and settings.
The other asks what can be inferred about each response separately in a given frame of reference.
Each needs an explicit interpretation of MIN.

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

## Can both answers vary at the same settings?

Fix a common background that occurs in some run. Call a lab's answer *forced*
if every run at that background and pair of settings gives it the same answer.
We can now ask what changing the other lab's setting has to preserve.
[Definitions](Cells.lean)

**All possible answers.** Suppose either lab can change to any setting while
preserving the other lab's setting and answer at the fixed background.
Then there is a match where both labs report zero on the shared axis in one
run and one in another. These settings needn't be the ones actually used.
The proof assigns no probabilities to the two runs.

**One answer per triple suffices.** Lean proves the result from less.
For each triple, Alice needs one zero position that remains possible against
every Bob ray in the triple. The position can depend on the triple, and
different runs can witness it for different Bob rays. On Bob's side, compare
two matches at the same ray when Alice's setting changes. If both matches
force Bob's answer, require those answers to agree.

This already supplies a run at every match. If Bob were fixed at each match,
his forced answers would give a single table consistent with the selected
Alice positions, which is impossible. So Bob's answer varies at some match,
and TWIN makes Alice's answer on that axis vary with it.

The stronger condition gives us both ingredients. Changing Alice's setting
lets us reach each triple. Changing Bob's setting preserves the Alice answer
we found there across every match. Likewise, preserving Bob's possible answers
when Alice switches triples makes any two forced Bob answers agree.
[Proof of both versions](Support.lean)

To see the difference, keep the runs where Bob gets one or Alice's zero is first.
Alice can always put her zero first. Bob can always get one, so his forced answers
agree. Yet possible answers can be lost in **both** directions.

* Bob measures ray 1. Alice can put her zero first in the triple (1, 5, 6),
  giving Bob zero. Switch to (0, 1, 2). Now ray 1 is second, so Bob can't get zero.
* Keep Alice on (0, 1, 2). She can put her zero second if Bob measures ray 0.
  Switch Bob to ray 1. That position is now ruled out.

This [example](Countermodels.lean) selects records by their outcomes.
It tests the logic of the assumptions, leaving open whether such a background
could be prepared before measurement.

**Only forced answers on both sides.** Suppose every matching setting pair
is available at the fixed background. At each lab, compare only forced answers
on matches at the same local setting. Require them to agree.
If every match forced Alice's answer, each triple would have a common answer
across its matches. The previous argument would then contradict that very assumption.
So Alice has at least two possible answers at some match.
[Proof for Alice](Forced.lean)

Why can't we start with Bob instead? If he reports one on a shared axis,
Alice still has two places to put her zero. Let Bob always report one and allow
Alice either position. Every setting pair occurs. No single zero position works
against every ray in the first triple, since Bob can measure that very ray.

In that example Alice has no forced answers to compare. Now require her to put
the zero in the third slot whenever Bob isn't measuring that axis. If Bob measures
either of the first two axes, Alice is forced to give the same answer in both cases.
If he measures the third, she may put her zero in either of the first two slots.
Bob still always reports one. Both [countermodels](ConstantBob.lean) satisfy
SPIN, TWIN and the forced-answer condition. They do not reproduce the full quantum statistics.

## What the boosts give us

Changing to a frame moving at a constant velocity is a *boost*.
Assume each lab's response is spacelike separated from the other lab's choice of setting.
There is then a frame in which Alice responds before Bob chooses his setting
and another in which Bob responds before Alice chooses hers.
We prove both orders for spacelike separation using the time component of a boost,
up to its positive scale factor. The recorded outcomes belong to the same runs in all boosts.
[Spacetime order](Spacetime.lean)

The order relation is a geometric fact. We add a causal premise.
If an earlier response has already occurred in a boost, changing the later remote setting
preserves every possible value of that response at the same common background.
Each of the two frames lets us apply this premise in one direction.
The frame in which someone claims determination can be different from both.
A second proof uses the same two frame orders to compare only forced answers
and assumes separately that all matching setting pairs are available.

With preservation of possibilities, the same two runs work for both particles
in every candidate frame. If earlier data determine either answer, **those data
must distinguish the runs**. To exclude determination it suffices that the data
agree whenever the background is the one under study and the two runs share a matching
pair of settings. We can test different data and different frames for the two labs.
The [forced-answer version](Frames.lean) draws the conclusion for Alice alone.
It too needs agreement of the earlier data only on matches in the frame under test.

If a finite ordered record determines Alice's answer, the two runs must first differ
at some item in that record. A separate question concerns all such pairs of runs.
Suppose some finite prefix resolves the answer for every comparison at that background
where the two runs share a setting pair. There is a **least resolving prefix** for
those comparisons. Two runs agree up to its last item and differ there and in the answer.
[Difference before readout](Onset.lean)

An example shows why we need to distinguish the onset of a response from its readout.
In one reference frame Alice chooses her setting at time 0, a register stores her answer
at time ½ and the detector displays it at time 1. The register determines the readout.
Its contents can differ at fixed settings and background even when remote setting changes
preserve every possible local answer.
The schedule and the example's register have explicit spacetime positions.
The type of earlier data carries no time coordinates of its own.
The earliest resolving prefix gives an informational boundary in a supplied ordering.
The theorem gives no location or continuous first instant for the new information.
[Register example](Readout.lean)

## How this compares to the published Strong Free Will Theorem

Conway and Kochen state their conclusion about Alice, who measures a triple.
They begin with functional hypotheses for both wings, in possibly different frames.
Their proof separates the settings from setting-independent data and invokes MIN and TWIN
to move to local tables. It treats an influencing new bit as part of the response at its onset.
They also discuss how TWIN constrains the freedom of the pair.
[Conway–Kochen, §§3–4](https://arxiv.org/pdf/0807.3286#page=5) ·
[Discussion of the pair, §5](https://arxiv.org/pdf/0807.3286#page=8)

The Lean theorem `no_joint_locality` isolates the joint availability needed
to contradict two functional hypotheses with different earlier data.
The proof for Alice alone compares forced values at a common background.
It requires no global response function for Bob. The simultaneous variation result
uses additional information about which answers remain possible.
To use that variation against a particular earlier record, we still need to
establish that the record agrees across the relevant runs.

**Scope of the formal claim.** The setting comparisons here are explicit readings
of the independence used in the one-particle argument.
Conway and Kochen's appendix gives a functional reading of MIN in the presence
of the functional hypothesis. Even using the weaker condition, we must say why that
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
