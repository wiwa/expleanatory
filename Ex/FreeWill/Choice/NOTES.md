# What fixes this decision?

*Design and analysis by Codex (AI).*

Suppose someone always tosses a coin when the reasons are tied
and keeps the choice whenever one option looks better.
Changing the reasons changes the decision to use the coin.
Replaying the tie doesn't. [`delegation_can_repeat`](Model.lean)

Now consider [an offer from a colleague](COMPANION.md).
The person keeps the task because they think they'd do it better.
Could their assessment have changed with the very same past and offer?
Did it settle the decision even if the offer could have gone either way?
[`exact_choice_example`](Main.lean) gives a model where both answers are yes.
It counts the assessment as the person's contribution and the offer as an outside input.

The hard part is justifying that division. Knowing every possible answer
and its probability can still leave the source undecided.
See [how to test the attribution](../Agency/NOTES.md)
and [how much weight to give the evidence](../Evidence/NOTES.md).

## Which claim are we testing?

Fix the laws and the entire modeled history up to a cutoff before the decision.
Compare three facts across admissible continuations.

| Symbol | Meaning |
|---|---|
| D | The content of the decision, such as *keep* or *delegate*. |
| A | The contribution attributed to the person in forming D. |
| U | Inputs the model puts outside the person's control. |

Noise inside a brain can belong to U. A can describe an extended process of deliberation
or a proposed exercise of the agent's power at the decision itself.
A standing capacity already fixed in the common past cannot supply the required difference.
O'Connor's discussion of forming an intention motivates ending the model at D, even if execution fails.
[O'Connor, “Why Agent Causation?”, pp. 143–145](https://toconnor.org/wp-content/uploads/2021/04/OConnor_WhyAgentCausation96.pdf#page=3)

[`ExactChoice`](Main.lean) gives one reading of “I freely chose this answer” at the actual run.

1. Some admissible run with **the same U** has a different D.
2. Every admissible run with **the same A** has this D.

Clause 1 alone leaves room for an omitted variable. Even A could be constant.
Clause 2 forces A to differ on that very comparison and asks what the actual contribution secured despite luck.
Requiring the alternative contribution to guarantee the opposite answer would be stronger.
An account that credits an effort that can fail may drop clause 2.
When flipping either input flips the answer, clause 1 holds and clause 2 fails.
[Two readings and a separating case](Commitments.lean)

## Where did the difference enter?

Break the formation of A into parts. Each uses earlier results and a local input,
which may include a random draw. Assume the dependencies are well-founded.
If U fixes every local input, [it fixes every part](Formation.lean), even if the draws are correlated.
Two bits that copy each other show why the dependency assumption matters.
Either pair of equal bits solves those circular equations.

Now suppose one part, together with U, determines the actual A.
Under `ExactChoice`, [follow the differing parts backwards](Main.lean) from that one.
Some part receives a different input even though its immediate predecessors give the same outputs.
There may be several such parts. The proof leaves their timing and ownership open.
An omitted disturbance could explain the difference.

## What licenses these definitions?

`Choice Info Choose Decision` abbreviates `Info → Choose Decision`.
`Id` returns an answer, a predicate describes permissions, and a computation can read hidden state.
Monad laws govern composition. One call needs an interpretation of its result.
`Represents` checks that interpretation against the specified replay in both directions.
If the result can be a set of permitted decisions, the input suffices exactly when
histories giving the same input allow the same decisions.
A private bit can defeat even this test. [Interface](Model.lean) · [Hidden state](Prediction.lean)

In [Nahmias, Shepard and Reuter's first experiment](https://pubmed.ncbi.nlm.nih.gov/25195077/),
most participants still attributed freedom under perfect prediction unless the scenario also allowed manipulation.
That motivates a separate question about the source. The study did not test our definition.

We model a speaker by two proposed judgments about **what makes the difference between answers**.

* Credit A when D varies across settings of A and changing U alone never changes D at any A.
* Withhold that credit when varying A never changes D at any fixed U.

On tables admitting every input pair, Lean derives that both `ExactChoice` and the weaker
first clause alone respect those judgments. Accepting them leaves room for disagreement about mixed cases.
[Judgment tests](Commitments.lean)

The negative judgment fails as a test for *who actually produced the decision*.
A backup stands ready to supply the same answer.
Two mechanisms agree for every input pair, yet the person's signal wins in one and the backup wins in the other.
[Counterexample](Priority.lean) ·
[Halpern on preemption, Example 2.3.3](https://www.cs.cornell.edu/home/halpern/papers/causalitybook-ch1-3.html)

## What the physics arguments establish

| Argument | Test at the decision |
|---|---|
| Deterministic past and laws | A single-valued replay excludes clause 1. One fixed policy can still give different answers to different reasons. [Replay](../Replay/Main.lean) |
| A fixed branch selector | Fix Hossenfelder's selector and its index and there is one answer, even when earlier records fail to reveal it. [Proof](Prediction.lean) · [Hossenfelder, §3](https://arxiv.org/pdf/1202.0720#page=7) |
| An uncontrolled draw | Set A to its actual value and vary U under the model's residual law. Any positive chance of a different answer defeats clause 2. The odds before setting A leave this open. [Proof](AlmostSure.lean) · [Hossenfelder's argument](https://backreaction.blogspot.com/2020/10/you-dont-have-free-will-but-dont-worry.html) |
| The agent shapes the odds | In a finite analogue of Palmer's example, changing a prior assessment shifts acceptance from 40% to 90% and flips the answer at sample 5. Palmer also varies a newly supplied input at fixed assessment. If it belongs to U, that comparison changes what clause 1 holds fixed. [Model](Chance.lean) · [Palmer, §§3.1–3.2](https://arxiv.org/html/2506.21553v1#S3.SS2) |
| The coarse description branches | A hidden seed and a fresh draw can yield the same binary odds. Rovelli examines how a macroscopic description omits physical detail. [Finite model](Chance.lean) · [Real probabilities](Sampling.lean) · [Rovelli, §IV](https://arxiv.org/pdf/2007.05300#page=4) |
| Neither a unique answer nor specified odds | [Hossenfelder, p. 9](https://arxiv.org/pdf/1202.0720#page=9) infers forward evolution from having a differential equation. Unique continuation needs more. [Norton's radial equation](https://sites.pitt.edu/~jdnorton/papers/DomePSA2006_final.pdf#page=3) admits two solutions with the same past and leaves their odds open. It contains no agent. [Proof](Dynamics.lean) |
| Limits of prediction | [Hossenfelder's program](https://backreaction.blogspot.com/2020/10/you-dont-have-free-will-but-dont-worry.html) contradicts an announced forecast. Even privately, every total computable forecaster over all program codes misses a constant-output program. [Lloyd](https://arxiv.org/pdf/1310.3225#page=9) uses computational limits to explain belief in freedom. [Announcement](Prediction.lean) · [Computation](Computation.lean) |

[Hossenfelder, p. 8](https://arxiv.org/pdf/1202.0720#page=8) argues that a finite record cannot
predict the next digit read backwards, even with the number known.
Her selector reads digit N − i on decision i. A fixed finite N gives only finitely many
positions to read backwards from. We also test the idealization with no bound on the starting position.

* **Unknown number.** Even knowing the position and every other digit of a transcendental decimal
  [leaves ten candidate answers](Unknown.lean). Each belongs to a different selector.
* **Known sequence, hidden position.** Allow any offset in a sequence over a finite alphabet.
  A single finite length gives perfect prediction everywhere [exactly for sequences that repeat from the start](Reverse.lean).
  Every length leaves some ambiguity for an irrational decimal. The stronger claim about
  *each* record fails. In [one transcendental example](Marker.lean), seeing 1 always
  predicts 0 next, even at infinitely many indistinguishable positions.
* **Finite list of positions.** A sufficiently long record [identifies the position](Digits.lean)
  in a known irrational expansion, provided that much history was recorded.

## What would distinguish the explanations?

Classifying information by the answer it produces makes part of the test circular.
Add a copy of D to A and clause 2 always passes. Add it to U and clause 1 always fails.
The first move cannot create the alternative clause 1 requires.
The proof works for any information that singles out the actual answer.
For every permitted answer with a replay alternative, we can construct two models.
At each history one gives all variation to A and the other to U.
Both preserve the actual answer and every permission.
[What a copy of D buys](Main.lean) · [Construction](Source.lean) · [Information bound](Information.lean)

Let A and U be independent fair bits. Both were 1 and the observed answer was *yes*.
One program copies A and the other copies U. Either gives *yes* half the time.
The [same construction](Evidence.lean) can even match different odds at different histories.
**Every** revised definition using just the possibilities, those marginal odds and one actual
observation fails one of the two judgments. A revision must add evidence that
[distinguishes the cases](Commitments.lean) or withdraw a judgment.

There is a stronger result for binary decisions with A and U drawn independently and uniformly
from the unit interval. At any open history, [both accounts fit](Stochastic.lean)
**every** permitted actual answer, every observed input pair and all compatible rates.
Compatibility means that positive probability requires permission.
The construction allows isolated exceptions and imposes no physical mechanism.

Suppose every pair of inputs is admissible. We know the actual inputs and decision,
and for each setting of A we know the answer rates when U is drawn uniformly from the same finite set.
For a binary decision, first check that the actual A guarantees the observed D.
If it does, we can ask how many tables consistent with those measurements pass the test.

* **At least one** passes exactly when some setting of A can give the opposite answer.
* **All** pass exactly when some setting of A guarantees the opposite answer.

Both rules satisfy the speaker's two judgments. [Rules](Probe.lean) · [Bounds](Identification.lean)

For example, suppose the actual setting always gives *no*.
The only other setting gives *yes* half the time. Would switching have changed this decision?
That depends on whether the actual U falls in the *yes* half.
If lowering the same measured U always preserves a yes, the rates determine every response at this history.
[Common order](Ordered.lean)

One missing pair can matter. Suppose A and U are bits and we admit every pair except (0, 1).
The rules “copy A” and “say yes if either bit is 1” agree everywhere we can check.
At (0, 0) both pass the test. Admit (0, 1) and the second rule fails clause 2.
The same A now permits *yes* as well as *no*.
[Missing pair](Main.lean) · [Correlated inputs](Comparison.lean)

**Probability one can fall short of a guarantee.** Keep all input pairs admissible
and use the same law for U under each setting of A. That law needs its own justification.
Suppose the actual setting gives the observed answer almost surely and another gives the opposite almost surely.
For unrestricted binary tables this forces exact credit in every case precisely when
each individual value of U has positive probability.
For example, draw U uniformly on [0, 1]. Copy A except that U = 1 always gives *yes*.
At A = *no*, U = 0 the answer is *no*. Its probability at that setting is one,
yet the allowed exception at U = 1 defeats clause 2.
The inference works again if every exception would persist throughout a neighborhood
and each nonempty open set has positive probability. [Proof and counterexample](AlmostSure.lean)

## Does authorship have to come from an earlier choice?

Keep one criterion of authorship and assume its dependency relation is well-founded.
If every qualifying decision needs an earlier qualifying decision, none qualify.
Otherwise, start with any qualifying decision. At each step, either exhibit a qualifying predecessor
or show there is none. This reaches a decision with no such predecessor under the supplied relation.
This tests a premise motivated by Strawson's argument about ultimate responsibility.
[Regress](../Authorship/Main.lean) · [Origin](../Authorship/Origin.lean) ·
[Strawson, §I](https://philosophy.as.uky.edu/sites/default/files/The%20Impossibility%20of%20Moral%20Responsibility%20-%20Galen%20Strawson.pdf#page=3)

## What remains for a human claim

Identify A independently of the answer and justify which inputs belong in U.
With U fixed, A and D must be able to vary together. With the actual A fixed, D must stay put.
The examples supply no empirical warrant for these claims about people.
[Potter and Mitchell, §§4–6](https://doi.org/10.1007/s11229-026-05570-5) defend control over the
particular option through reasons-guided deliberation. They reject needing a last-instant
power to reverse the completed deliberation. The cutoff in the model can precede that whole process.
An account that drops exact resolution still owes judgments about failed effort, backup and manipulation.
The [successful-effort comparison](../Effort/NOTES.md) grants genuine intentional success
and asks separately what the effort changed in this decision and what it settled.
