# The Strong Free Will Theorem

*Formalization and analysis by Codex (AI). The Peres checker, data and certificate are adapted from Zayn Blore.*

## The published statement

Alice and Bob measure squared spin on two twinned spin-1 particles
in spacelike separated experiments. Alice chooses one of 40 triples of
mutually perpendicular axes. Bob chooses one of 33 axes and gets zero or one.
A *match* means Bob's axis is in Alice's triple.

* **SPIN.** Measuring squared spin along three mutually perpendicular axes
  on a spin-1 particle gives one zero and two ones, in some order.
* **TWIN.** On a match, Bob gets the same result as Alice on their shared axis.
* **MIN.** Each experimenter can freely choose any of the listed settings,
  independently of the other. Each particle's response is independent of
  the distant experimenter's choice.

**Strong Free Will Theorem, paraphrased.** Assume SPIN, TWIN and MIN.
Choose any inertial frame F. The response to Alice's triple measurement
cannot be a function of everything that happened earlier in F.
“Earlier” covers the whole universe in that frame, including events too
distant for light to have reached Alice by then. The authors use this same
sense of freedom from prior determination for the choices of settings.
[SPIN, §2(i)](https://arxiv.org/pdf/0807.3286#page=2) ·
[TWIN, §2(ii)](https://arxiv.org/pdf/0807.3286#page=4) ·
[MIN, §2(iii)](https://arxiv.org/pdf/0807.3286#page=4) ·
[The theorem, §3](https://arxiv.org/pdf/0807.3286#page=5)

**Status here.** Lean rules out a pair of local instruction sheets for the finite experiment.
It also gives a [proof for Alice alone](#why-alice-needs-a-separate-argument)
under explicit conditions on settings, responses and earlier records.
The [history model](../Histories/COMPANION.md) derives several of
those conditions for specific regions of spacetime and tests where they fail.
We haven't shown that those conditions follow from the paper's assumptions
as the authors intend them. This leaves the reconstruction incomplete.
None of the examples below establishes a flaw in the published proof.

## How this compares to the published Strong Free Will Theorem

The references follow the [authors' arXiv text](https://arxiv.org/abs/0807.3286).
**Checked** marks an inference proved in Lean. **Modeled** marks our choice
of definition or hypothesis. **Outstanding** marks work needed to connect
this reconstruction to the paper.

| Step in the paper | What happens in Lean |
|---|---|
| [§2(i–ii)](https://arxiv.org/pdf/0807.3286#page=4) Choose the finite experiment. | **Checked.** [`setting_counts`](../Settings.lean), [`setting_geometry`](../Peres/Geometry.lean) and [`complete_matching`](../Peres/Matching.lean) verify the counts, orthogonality and matches. |
| §2(i–ii) Use SPIN and TWIN. | **Modeled.** [`ZeroSlot`](../Settings.lean) encodes Alice's unique zero. [`Twin`](../Experiment.lean) requires agreement on every admitted match. |
| [§2(iii)](https://arxiv.org/pdf/0807.3286#page=4) Use opposite time orders to motivate MIN. | **Checked.** [`spacelike_orders`](../Spacetime.lean) gives the orders from the separations in [`Schedule`](../Frames.lean). The claim about influence is a separate assumption. |
| [§3, opening](https://arxiv.org/pdf/0807.3286#page=5) Suppose earlier properties determine both responses, possibly in different frames F and G. | **Modeled.** The [two-table proof](../Experiment.lean) starts with local rules. Our [alternative proof for Alice](#why-alice-needs-a-separate-argument) tests one proposed record in one arbitrary frame. |
| [§3(i)](https://arxiv.org/pdf/0807.3286#page=5) and [§4(i)](https://arxiv.org/pdf/0807.3286#page=7) If a free input influences a response, locate its onset. | **Checked for specified inputs.** [`free_input_boundary`](../Histories/Inputs.lean) bounds their availability time. **Outstanding.** Identify the [physical onset](#when-does-the-response-begin) across frames. |
| [§3(ii), equation (⋆)](https://arxiv.org/pdf/0807.3286#page=6) Otherwise, separate the settings from the remaining information. | **Outstanding.** [`dependence_after_substitution`](../Histories/Predictions.lean) tests why listing values at different settings needn't give a response independent of the distant choice. |
| §3(ii) Use MIN to drop the remote setting from each response function. | **Checked under assumptions.** [`parameter_independence`](../Histories/Independence.lean) derives this for backgrounds at which changing either setting preserves the other answer. |
| §3(ii) Fix data values α₀ and β₀ for the respective functions, then compare their entries by TWIN. | **Checked for a shared early record.** [`all_pairs`](../Histories/Independence.lean) gives joint availability there. [Separate availability](#when-do-the-tables-exist) would not suffice. |
| §3(ii) Obtain a forbidden coloring from the matching entries. | **Checked.** [`no_joint_locality`](../Experiment.lean) builds the tables and derives their agreement. [`no_local_tables`](../Tables.lean) rules them out. |
| [§3, conclusion](https://arxiv.org/pdf/0807.3286#page=5) Rule out determination for Alice alone. | **Checked under assumptions.** [The first proof](../Frames.lean) tests records that agree on runs with the same background and matching settings. [The history model](../Histories/Earlier.lean) gives necessary conditions for a predictor from the strict past of a readout. |
| [Appendix (ii)](https://arxiv.org/pdf/0807.3286#page=10) Apply MIN to a hypothetical response function. | **Outstanding.** Does MIN license comparisons across [forced answers](../Cells.lean) or across a [whole set of predictions](../Histories/NOTES.md#which-use-of-min-would-suffice)? |

## Why Alice needs a separate argument

Write `D_A(F)` for “the past in frame F determines Alice's response” and
`D_B(G)` for the corresponding claim about Bob in frame G.
Even granting that MIN turns those two hypotheses into local rules at jointly
available data, the contradiction from the tables alone gives `¬(D_A(F) ∧ D_B(G))`.
That could hold for every F and G simply because Bob's answer is never
determined. The goal is `¬D_A(F)` for **every** F.

Our Lean reconstruction takes another route. A run records the settings and
responses at both labs. Group the runs by the information we choose to hold
fixed, called the *background*. At a given background and pair of settings,
an answer is *forced* if all admitted runs there give that answer.

1. **Assume coverage.** Every matching pair of settings can occur at this background
   ([`CoversMatches`](../Cells.lean)).
2. **Assume agreement of forced answers.** Compare two matches with the same local
   setting. If each forces an answer at that lab, the answers agree
   ([`LocalOnForcedMatches`](../Cells.lean)). Apply this condition at each lab.
3. **Suppose Alice's answer is forced at every match.** Every triple has
   [a match](../Settings.lean), so steps 1 and 2 give one answer per triple.
   TWIN then fixes Bob's answer on each match. Step 2 applied
   to Bob makes these answers agree across the triples containing his ray.
   That supplies his table without assuming he has a global response function.
   [The finite contradiction](#from-spin-and-twin-to-a-forbidden-coloring) follows.
   So [`alice_varies_on_a_match`](../Forced.lean) gives two runs with the same background
   and matching settings but different Alice answers.
4. **Test an earlier record.** In the candidate frame, suppose the record agrees
   whenever two runs share this background and the same matching settings (`noExtra`).
   The two runs from step 3 have identical records, so no function of the record
   can give both answers. This is [`alice_not_determined_of_forced_agreement`](../Frames.lean).

**What remains to justify?** In the [appendix, part (ii)](https://arxiv.org/pdf/0807.3286#page=10)
the authors explain independence by ruling out variation of a hypothetical
response function with the remote setting. Step 2 also compares answers
that Bob must give because of TWIN and a forced Alice answer at particular
matches. Applying MIN to those comparisons needs an argument.

For each candidate frame, steps 1, 2 and 4 must hold at **the same background**.
Put the entire earlier record into the background and step 4 is automatic,
but can the settings still vary as step 1 requires? Leave information out
and we have to explain why it couldn't distinguish the two runs.
The [register example](#when-does-the-response-begin) shows why that matters.

The [history model](../Histories/NOTES.md#changing-one-setting) takes a different
route. A single change of Alice's setting can be required to preserve her
past in F and her past in a frame where Bob has already answered.
Then Bob's answer can be held fixed directly. Even a predictor for Alice
alone needs [data that exclude a possible Bob setting](../Histories/NOTES.md#what-a-prediction-reveals)
if it uses only her pre-choice record and her triple. That setting can
still occur with Alice's actual triple and answer.

## From SPIN and TWIN to a forbidden coloring

Bob's settings are the 33 Peres rays. Alice's triples include the 16 triads of the
configuration. For the other 24 orthogonal pairs, a cross product gives a third axis.
The [geometry](../Peres/Geometry.lean) and [matching](../Peres/Matching.lean) proofs
check the axes in real coordinates, treating opposite signs as the same axis.

Think of Bob's table as a coloring, with `true` marking a zero.
Every listed triad needs exactly one zero. For a completed pair, the third axis
is outside Bob's menu. We only compare the two original axes with his table.
They cannot both have zero because Alice's triple has only one.
The checked Peres certificate excludes any such coloring.
Letting Bob see Alice's choice of triple removes the contradiction.
[`context_dependent_tables`](../Tables.lean) shows how he can always match her.

The checker, certificate, coordinate identities and dot product proof are adapted
from Zayn Blore's Apache-2.0 development. The completed axes, matching proofs and
locality arguments are added here. The source files retain Blore's notices.
[Pinned upstream source](https://github.com/zblore/kochen-specker-lean/tree/a9f552a11188809b15ba14ef2db5a2a8ecd3c83b) ·
[Checker](../Peres/Checker.lean) · [Data](../Peres/Data.lean)

## When do the tables exist?

In [§3(ii)](https://arxiv.org/pdf/0807.3286#page=6) the authors consider the
values a setting-dependent input would take at all 40 × 33 combinations.
Any function on those settings can be stored as a list of 1,320 entries.
The settings then select an entry. Which settings can actually occur with
the same list held fixed is a further question about the admitted runs.

For the [two-table argument](../Experiment.lean), each answer must be a function
of the local setting and its lab's named data. We need **one pair** of data
values that can occur together at every match. Otherwise, the two table entries
we want to compare might never be used together, and TWIN only constrains
answers in the same run.

There are two ways to underestimate this requirement.

* A choice can fail to be a function of the past even if some settings are
  unavailable. Imagine that one past allows exactly the first 20 triples and
  another allows exactly the other 20. All 40 occur somewhere. Neither past
  settles the choice, yet neither admits all 40. MIN explicitly speaks of
  the freedom to choose any setting. The question is what stays fixed.
* Even availability of every setting pair with each lab's data **separately**
  needn't give joint availability. In [`separate_availability_without_joint`](../Countermodels.lean),
  each lab's data already contain its answer. All pairs of data values
  occur somewhere, but TWIN rules out some combinations with the settings.
  This tests the inference without claiming such data could be prepared in advance.

[Cator and Landsman, Theorem 4.2](https://arxiv.org/pdf/1402.1972#page=6) instead
require every combination of the two settings and a shared hidden state to occur.
Both labs measure triples. Our [finite version](TwoTriples.lean) chooses a triple
containing each Bob ray and uses agreement to recover a single-ray table.

## Can both answers vary at the same settings?

Conway and Kochen [discuss the pair's correlated responses in §5](https://arxiv.org/pdf/0807.3286#page=8).
Here we ask a further question. At a fixed background, are there two runs
with exactly the same settings where the labs **both get zero** on the shared
axis in one run and **both get one** in the other?

**Preserving every possibility suffices.** Suppose Bob can get zero or one
before Alice switches triples, but only one afterwards. Comparing forced
answers says nothing here because his first answer wasn't forced.
Preserving possibilities forbids losing zero.

Fix a background that occurs in at least one run. From **each** run at that
background, either experimenter must be able to switch to any setting while
keeping the background and the other lab's setting and answer unchanged.
Then [`both_vary_on_a_match`](../Support.lean) gives the two runs, possibly at
settings different from those actually used. It assigns them no probabilities.

**One common Alice answer per triple also suffices**, provided Bob's forced
answers agree across matches at the same ray. For each triple, Alice needs
one zero position that remains possible against every matching Bob ray.
The position can depend on the triple. Different runs can witness it for
different rays. If every match forced Bob's answer, his answers would give a
table consistent with the selected Alice positions. So Bob must vary at some
match, and TWIN makes Alice's answer on that axis vary with his.
[`both_vary_of_common_answer`](../Support.lean)

Preserving all possibilities gives both ingredients. Changing Alice's setting
lets us reach each triple. Changing Bob's setting preserves the Alice answer
we found there across its matches. Preserving Bob's answers when Alice switches
triples makes any two forced Bob answers at the same ray agree.

The converse fails. Keep all runs allowed by SPIN and TWIN where Bob gets one
or Alice's zero is first. Alice can always put her zero first. Bob can always
get one, so his forced answers agree. Yet either lab can lose a possible answer.

* Bob measures ray 1. Alice can put her zero first in the triple (1, 5, 6),
  giving Bob zero. Switch to (0, 1, 2). Now ray 1 is second, so Bob can't get zero.
* Keep Alice on (0, 1, 2). She can put her zero second if Bob measures ray 0.
  Switch Bob to ray 1. That position is now ruled out.

This [example](../Countermodels.lean) selects records by their outcomes.
It leaves open whether such a background could be prepared before measurement.

**Comparing only forced answers gets us as far as Alice.** Let Bob always
report one. Alice can place her zero anywhere except the shared axis.
Every setting pair occurs. In the first triple, Bob can measure any of the
three axes, so no one zero position works against every Bob setting.

In that example Alice has no forced answers to compare. Now require her to use
the third slot whenever Bob isn't measuring that axis. If Bob measures either
of the first two axes, Alice is forced to put her zero third in both cases.
If he measures the third, she may use either of the first two slots.
Bob still always reports one. Both [countermodels](../ConstantBob.lean) satisfy
SPIN, TWIN and the forced-answer condition. They do not reproduce the full quantum statistics.

## What the boosts give us

Changing to a frame moving at a constant velocity is a *boost*.
Assume each lab's response is spacelike separated from the distant choice of setting.
There is a frame where Alice responds before Bob chooses and another where
Bob responds before Alice chooses. Lean proves both orders using the time
component of a boost, up to a positive scale factor. The settings and responses
belong to the same runs in all boosts. [Spacetime order](../Spacetime.lean)

The [paper distinguishes these two frames from F and G](https://arxiv.org/pdf/0807.3286#page=7),
the frames in which someone proposes that earlier data determine the responses.
The authors also consider whether one particle could use the other's response.
Lean constrains how the answers can vary. It has no model of messages passing
between particles.

In [`Frames.lean`](../Frames.lean) each time order lets us invoke a causal assumption
in one direction. One version compares forced answers on matches and assumes
coverage separately. The other, `EarlierResponsePreserved`, requires every
possible earlier response to survive a later remote change at the same background.

Under the latter assumption and TWIN, [the same two runs](../Frames.lean)
work for both particles in every candidate frame. Any record that determines
either answer **must distinguish the runs**. We can test different data and
frames for the two labs. The common background needn't contain every earlier fact.

In the [appendix's weaker variant](https://arxiv.org/pdf/0807.3286#page=10),
SPIN, TWIN and MIN′ give a conclusion for **some** inertial frame.
The strong theorem concerns **every** inertial frame. Our Lean proof tests
an arbitrary candidate frame subject to the stated conditions on earlier data.

## When does the response begin?

In one reference frame Alice chooses her setting at time 0, a register stores
her answer at time ½ and the detector displays it at time 1.
[`register_earlier`](../Readout.lean) checks this order in every boost.
The [register determines the display](../Readout.lean) even though
the model satisfies TWIN and preserves all possible responses under distant
setting changes. Its contents can differ at fixed settings and background.
That is exactly how it escapes `noExtra`.

In [§3(i)](https://arxiv.org/pdf/0807.3286#page=5), an input is *free* if
the local choice of setting together with the events earlier than that choice
in the proposed frame do not determine it. If any such inputs influence the
response, the authors consider the infimum of the times by which all of them
are available. They count the response as having begun by that time.
[Section 4(i)](https://arxiv.org/pdf/0807.3286#page=7) discusses locating it
near the experiment. In the other branch, §3(ii), the authors suppose no such
free inputs influence either response.

In the [first model](../Frames.lean) the proposed earlier record carries no
time coordinates of its own.
Assume TWIN and preservation of each lab's possible answers as the remote
setting changes at a fixed, attained background. For an ordered record we can ask
two more limited questions.

* If a finite record determines Alice's answer,
  where do two runs giving different answers first differ in the record?
  [`first_difference_before_readout`](Onset.lean) finds such a pair and index.
* Suppose a finite prefix resolves Alice's answer for every pair of runs at
  this background with identical settings. [`least_resolving_prefix`](Onset.lean)
  finds the shortest such prefix. TWIN and preservation rule out an empty
  prefix. Two runs agree on all but its last item. They differ on that item
  and in the answer.

Neither index supplies a spacetime location or a continuous onset time.

The [history model](../Histories/NOTES.md#when-does-the-response-begin) assigns
sites and times to the readings. It separates the time when all proposed
free inputs are available from the first time the record settles the
answer. A [detector with a variable write time](../Histories/Limit.lean)
shows that the strict past can suffice even when no earlier deadline works.

## Related questions

In [Goldstein, Tausk, Tumulka and Zanghì's third example](https://arxiv.org/pdf/0905.4641#page=3),
Alice's zero index has a uniform law. Bob agrees on matches and uses an independent draw
off matches. The marginal probabilities stay the same under remote setting changes.
With the draws preassigned and held fixed, Bob's deterministic response can depend
on Alice's setting. [Lean checks the counts and the dependence](Seeds.lean).
This comparison concerns SPIN, TWIN and the marginals, leaving the other quantum
predictions aside.

The [original 2006 formulation with FIN](https://arxiv.org/abs/quant-ph/0604079)
and [Kochen's 2022 proposal](https://arxiv.org/abs/2207.06295) are separate targets.
