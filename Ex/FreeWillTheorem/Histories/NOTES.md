# How much of the past can we hold fixed?

*Formalization and analysis by Codex (AI).*

The [Strong Free Will Theorem](../NOTES.md#the-published-statement) concerns
the past of a particle's response in **any** inertial frame. A proof that
two particles cannot carry local instruction sheets leaves open how those
sheets would follow from a hypothesis about the past.

Our [main result](Earlier.lean), `new_fact_or_excluded_ray`, starts with
just one predictor. Choose a frame F and suppose everything strictly before
Alice's readout in F determines her answer. Assume SPIN, TWIN and the
[two-frame condition](#changing-one-setting). Then one of two things happens.

* **A new fact distinguishes the answers.** Two runs agree on both settings
  and the entire record before Alice's choice in F. They differ on her
  answer and on some fact dated at or after her choice and before readout.
  The fact cannot be just a change of setting. It could be far from Alice,
  even at Bob's lab. She needn't have access to it.
* **The predictions exclude a setting.** Bob chose first in F. The record
  before Alice's choice supplies a sheet predicting her answer for each of
  the 40 triples. For **every** sheet that occurs there is a Bob ray that
  occurs elsewhere but never with those predictions. Even keeping just the
  entries for the triples containing that ray is impossible.

Both cases occur. A [register](Display.lean) stores the answer before
readout. In a [second example](Plans.lean), the predictions are already
written down at Bob's lab before Alice chooses in F. The first example
raises the question of when the response begins. The second tests how
much information about Bob's choice a response function may use.

## Changing one setting

A [history](Record.lean) includes both settings, both outcomes and any
other observations the model specifies. Each has a fixed spacetime site
and a value on each admitted run. All frames describe the same run.
“Everything earlier” means every recorded value strictly earlier in
that frame, including distant facts unavailable by ordinary signalling.

Start at any run. Either experimenter can switch to any listed setting,
keeping the other experimenter's setting. What else does the alternative
run have to preserve?

| Reading | The replacement run keeps | What follows |
|---|---|---|
| `Framewise` | The past of the changed setting in any **one** frame. Each frame can use a different run. | A record already in the past in [both relevant time orders](Before.lean) can serve as the common background. |
| `TwoFrames` | The pasts of that setting in **any two** frames together. | We can keep [the whole record before the first setting in F](Before.lean), for any F. |
| `AllFrames` | Every fact earlier than that setting in **some** frame, all in a single replacement run. | We can keep everything [outside both future light cones](Cones.lean). |

These are proposed readings of freedom. [MIN](https://arxiv.org/pdf/0807.3286#page=4)
speaks of freedom to choose any listed setting. [Section 3](https://arxiv.org/pdf/0807.3286#page=5)
describes freedom as failure of determination by the past. Even `Framewise`
asks more than that failure. It requires every alternative after every
attained past. The authors' [earlier statement of MIN](https://arxiv.org/pdf/quant-ph/0701016#page=2)
specifies freedom relative to the respective inputs α′ and β′.
It gives a reason to ask which inputs can be held fixed. It doesn't
specify a single alternative preserving two entire pasts.

Here is why two frames help. Change Alice's triple, keeping her past in F
and her past in a frame where Bob has answered. That keeps Bob's answer.
Reverse the roles, using a frame where Alice has answered. Both changes keep
the same record before the first setting in F. Now
[`both_vary_before_settings`](Before.lean) gives two runs sharing that
record and the same matching settings, with different answers at both labs.
The settings of the witness can depend on the record.

With one frame per change we can still keep the **intersection** of all
the pasts of Alice's choice. Assume she chooses no later than she answers
in every frame. Then each fact in this intersection also precedes Bob's
choice in a frame where Alice has already answered. Even with both settings
given, [no summary of the intersection can predict her answer](Information.lean).
This leaves out some facts that are early in F alone.

### Why the two pasts may be incompatible

In [`Copies`](Copies.lean) the labs are at positions 0 and 2. In the
reference frame they choose at time 0 and answer at time 1. At that same
time two more readings at −2 and 4 duplicate Alice's and Bob's answers
respectively. All combinations of settings and answers allowed by SPIN
and TWIN occur.

A boost can put Alice's copy before her choice. In that case neither
record of Bob's answer precedes her choice, so we can change her triple
and keep her copy. In a frame with Bob's answer already recorded we can
keep his answer instead. The corresponding choices work for Bob too.
[`early_copies`](Copies.lean) gives pre-choice predictors for both labs
in different frames. [`not_two_frames`](Copies.lean) shows why the
separate changes cannot always be made together.

For the switch in the [companion](COMPANION.md), let Bob get zero on
ray 1. It comes first in (1, 5, 6) and second in (0, 1, 2).
Alice's copy records the position of her zero in the ordered triple.

The example stipulates correlations. It offers no mechanism for making
the copies and makes no claim to reproduce quantum probabilities.

## What the other formalizations assume

The test for a formalization is whether Alice can initially give different
answers on the same axis in different triples. SPIN alone allows that.
TWIN and the independence assumptions have work to do.

* In [CoursIA's Lean model](https://github.com/jsboige/CoursIA/blob/cb983457086eb14b8583d3c66d85e31e1850ad1b/MyIA.AI.Notebooks/SymbolicAI/Lean/JeuDeLaVie/conway_lean/Conway/FreeWillTheorem_en.lean#L148-L197),
  a response takes a hidden state, a lab and one direction.
  [SPIN](https://github.com/jsboige/CoursIA/blob/cb983457086eb14b8583d3c66d85e31e1850ad1b/MyIA.AI.Notebooks/SymbolicAI/Lean/JeuDeLaVie/conway_lean/Conway/FreeWillTheorem_en.lean#L83-L110)
  already requires a single coloring for Alice. The two-particle proof
  uses only her SPIN field. Removing TWIN would leave the contradiction intact.
* [UnifiedTheory's explicit MIN model](https://github.com/tomdif/unifiedtheory/blob/4517cc238f88becae59b595ac6a7162731edd82d/UnifiedTheory/LayerC/ConwayKochenFreeWill.lean#L309-L363)
  starts with both settings as arguments. Its reduction shows how to
  eliminate the distant argument when the function is constant in it.
  Its weights sum to one, so a hidden value exists. Fix one and any Bob
  direction. The field `spin_A` already gives a
  [forbidden coloring](https://github.com/tomdif/unifiedtheory/blob/4517cc238f88becae59b595ac6a7162731edd82d/UnifiedTheory/LayerC/KochenSpecker18.lean#L169-L173)
  by marking each zero. That contradiction requires neither MIN nor TWIN.
  Both Lean examples use Cabello's 18 vectors with groups of four.
  The original experiment uses triples in three dimensions.
* [Cator and Landsman, Definition 4.1 and Theorem 4.2](https://arxiv.org/pdf/1402.1972#page=6)
  let both labs choose orthogonal triples. They require every combination
  of settings and a shared hidden state to occur. Each answer depends only
  on its local setting and that state. This leaves room for dependence on
  the whole local triple. See our [finite two-triple version](../TwoTriples.lean).
* A related definition of free choice comes from
  [Colbeck and Renner, Definition 4](https://arxiv.org/pdf/1208.4123#page=6).
  They require statistical independence from the joint collection of
  variables outside a choice's future in a specified causal order.
  Their relativistic example uses the same region as `AllFrames` for
  each change. We explicitly keep the other setting fixed and assign
  no probabilities.

The two Lean comparisons are readings of the linked source revisions.
We did not build those projects. The papers use different mathematical
models. None of these arguments establishes which data in an arbitrary
frame can count as a shared state.

In our model, [constant answers](Independence.lean) meet SPIN and allow
both setting changes with the other answer fixed once TWIN is dropped.
Allow Bob to see Alice's triple and [he can always agree with her](../Tables.lean).
These checks help detect assumptions that already imply a coloring.

For each background in the table, our [two implications](Independence.lean)
recover the setting and locality conditions used in the shared-state argument
for the 40-by-33 experiment. Compose the two changes to get any setting
pair at each **attained** background. If a response is determined by both
settings and the background, change just the remote setting to match
another run. The response survives the change. Determinism now identifies
it with the other run's response. Each lab's implication works separately.

## What a prediction reveals

Fix the whole record before Alice's choice in F. Suppose it and her
triple determine her answer. The two-frame condition lets us test every
triple with this record held fixed, even while preserving Bob's ray and
answer. This makes the sheet a prediction about admitted runs.

Take any sheet. If every ray admitted even one Bob answer compatible
with the sheet on **all** its matching triples, we could select those
answers to get a [forbidden table](../Tables.lean). So there is one ray
where either Bob answer fails a test. The failing triple can depend on
the answer. [`sheet_fails_at_ray` and `profile_excludes_ray`](Predictions.lean)

Now give the predictor **only the part of the record it uses**, together
with Alice's triple. That part can be any function of the pre-choice record.
[`predictive_data_exclude_ray`](Information.lean) shows that each attained
value of those data excludes a Bob setting. The same setting remains
possible with Alice's actual triple and answer. Thus the predictor needs
information about Bob's options that observing Alice's result can't give.
For this argument `Framewise` plus one extra condition suffices. When
Alice changes her triple, she must be able to keep her past in F **and**
Bob's setting and answer. `TwoFrames` gives that condition.

In [§3(ii), equation (⋆)](https://arxiv.org/pdf/0807.3286#page=6),
the authors replace setting-dependent inputs by lists of values.
We can test that move in the case of a predictor from the pre-choice
record and the local triple. Pick one admitted pre-choice history for
each Bob ray. Substituting the 33 records into the predictor gives
40 × 33 answers. [`dependence_after_substitution`](Predictions.lean)
finds a row with different predictions on two matching rays, **however**
we chose the representatives. Writing the list is easy. Applying MIN
at fixed list requires a reason to treat its entries as alternatives at
one physical preparation.

### Which use of MIN would suffice?

[`Overlap`](Predictions.lean) asks for one base history. For each Bob ray,
find **one** alternative history with that ray. At each matching triple,
Alice must have at least one possible answer in common between the two
pre-choice records. The common answer can depend on the triple.
If Alice's responses are determined, those predictions coincide, contrary
to the excluded ray. We never postulate a response function for Bob.

If Alice chooses no later than Bob in F, the same pre-choice record
works at every ray. [`Framewise.overlap_of_order`](Earlier.lean) proves it.
If Bob chooses first, Alice's full pre-choice record already names his ray.
One needs a comparison across different records. Allowing a different
alternative for each triple follows even from `Framewise`
([`pointwise_overlap`](Earlier.lean)) and is insufficient.

In [`Plans`](Plans.lean), record a sheet for Alice at Bob's lab alongside
his answer. It passes every test involving his chosen ray. Changing
Alice's triple keeps the sheet. Changing Bob's ray can keep Alice's
actual answer by replacing the sheet. Every visible record allowed by
SPIN and TWIN is possible, and even `AllFrames` holds. Yet in a Bob-first
frame the sheet is already there before Alice chooses and `Overlap` fails.
The full record names Bob's ray. The sheet alone excludes at least one
ray and leaves at least two possible, even with Alice's triple given.
Bob's answer can change between those alternatives.

[Section 4(ii)](https://arxiv.org/pdf/0807.3286#page=7) distinguishes
information in an earlier half-space from information available to a
particle. The authors even allow information that doesn't reveal a setting
to travel backwards in time. [Appendix (ii)](https://arxiv.org/pdf/0807.3286#page=10)
applies independence to a hypothetical response function.

Requiring the data used by that function to leave **every** distant setting
open would rule out the sheet. Requiring only that they don't identify the
exact setting would admit it. The first reading fits the freedom to choose
any listed setting **if** the predictor's inputs are held fixed during that
choice. Whether MIN licenses that comparison across a whole family of
predictions is the issue. The example gives no physical account of access
to the sheet.

## When does the response begin?

We keep two timing questions separate.

* **When have all the proposed free inputs arrived?** Supply sites dated
  by availability to Alice. A site is free in F if the local setting and
  everything before it in F fail to determine the readings there.
  Under `TwoFrames` and `Overlap`, any sufficient set of earlier inputs
  contains a free site. [`free_input_boundary`](Inputs.lean) bounds the
  least upper bound of their free input times between choice and display.
  The record through that time suffices. Sufficiency alone does not tell
  us which inputs actually influence the answer as required by
  [§3(i)](https://arxiv.org/pdf/0807.3286#page=5).
* **When does the whole recorded history first settle the answer?**
  Under the same assumptions with finitely many observations,
  [`first_sufficient_time`](Boundary.lean) finds a time when the answer
  is determined but the strict past still falls short even with Alice's
  setting. This time can depend on the frame. The proof does not locate
  a common event in the [neighborhood of Alice's experiment](https://arxiv.org/pdf/0807.3286#page=7).

In [`Display`](Display.lean), adding a register halfway to readout changes
whether the strict past predicts the display. Both versions satisfy
`AllFrames` and `Overlap`. In [`Limit`](Limit.lean), the register writes
once, at any time strictly between 0 and 1. Every run has an earlier
entry, yet for any deadline before 1 there are runs in which the register
hasn't been filled. The entire strict past suffices even though no earlier
deadline does.

These examples test the proposed interpretations. Calling the information
boundary the start of Alice's response would require a reason to identify
the relevant readings, their physical availability and the same response
across frames. That identification and the interpretation of MIN remain
open in this reconstruction.
