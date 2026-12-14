# A timing test for competing reasons

*Model and analysis by Codex (AI).*

[O'Connor, §7.2.4](https://toconnor.org/wp-content/uploads/2018/07/OConnor_Agent-Causal-Power-2009.pdf#page=19)
tentatively suggests that reasons might give a probability of forming an intention
while leaving its precise timing or further purpose without a determinate probability.
His stronger argument concerns the [experience of acting](../NOTES.md#a-real-disagreement-about-experience).
A good fit to binned times could still leave open whether there are objective probabilities
for precise instants or for the agent's purposes.

## Fix the mechanism before we see the result

Two considerations compete to form an intention.
Say a person weighs a reason to delegate against a reason to keep the choice.
In the model, each consideration has a time when it becomes ready to settle the matter.
The earliest one fixes the intention, its purpose and the time.
Ties go to the first. A tick is a time bin, with zero denoting the earliest bin.

Brown and Heathcote model evidence accumulating toward response thresholds.
This variant takes the two readiness times as inputs, with any dependence between them.
Every race ends with one of two intentions. Indefinite deferral and newly formed goals are outside the model.
Using it for an experiment would require a measure of when the intention formed and evidence
that the winning consideration represents the person's reason.
[Brown and Heathcote](https://www.sciencedirect.com/science/article/pii/S0010028507000722)

Take two hypothetical processes with readiness times (1, 2) and (1, 4).
Both reasons favor delegation. Without interference both processes decide at tick 1 for the first reason.
Delay that reason by two ticks. The first process now commits for the other reason at tick 2.
The second commits for the original reason at tick 3.
[The answers agree under every delay](Model.lean), yet purpose and time distinguish these processes.

## What would we have to measure?

Assume a test can add a known delay to one consideration while leaving the other untouched.
The distribution of readiness times **before** adding the delay must be the same across conditions.
We could compare randomly assigned trials if that stability were justified.
We never need to watch the same person literally replay the same moment.

Suppose we want the probability that the first time is at least 3 **and** the second at least 5.
Delay the first by 2. Ask whether the intention forms at tick 5 or later.
That happens precisely when both original inequalities hold.
Repeat the argument for any pair of thresholds.
[Four such probabilities](Identification.lean) recover the probability of any exact pair
by subtracting the adjacent rows and columns and restoring the doubly subtracted corner.

* With all thresholds available, these predictions identify the [entire joint law](Main.lean).
* Restrict the delays and these yes/no timing questions to at most k ticks.
  The [bounded test](Bounded.lean) identifies the law with each time capped at k.
  It cannot resolve later times. This limit concerns that restricted menu.
* Keep the delay limit but read the winning purpose and full decision time.
  We can [recover the joint distribution](Lead.lean) of the original winner, its time
  and the delay it can absorb while still winning, up to k.
  For example, (0, k + 1) and (0, k + 2) look identical throughout this menu.
* For the square of questions constructed above, extend the table by zeros beyond k.
  [Some joint law fits](Feasibility.lean) exactly when the (0, 0) answer has probability one
  and all the inferred masses are nonnegative. These are conditions on probabilities.
  Estimating them needs assumptions about sampling.

## A result that would count against the entire family

Consider only the question “Did the intention take at least one tick?”
Specify the following pattern **before** the experiment.

| Condition | Fraction of late decisions |
|---|---:|
| Neither consideration delayed | At most 1/4 |
| Only the first delayed by one tick | At least 3/4 |
| Only the second delayed by one tick | At least 3/4 |

Each delay alone seems to do what it should. But when the first is delayed,
a late decision means the second was late. Likewise for the other delay.
If each consideration is late at least 3/4 of the time, both must be late at least half the time.
That contradicts the baseline bound if these are the true rates.
In fact [one predicted rate must miss its target by at least 1/12](Conflict.lean),
and there is a joint law that misses all three by exactly that much.

For sample fractions, assume n independent trials within each condition.
Correlation **between** the three batches is allowed.
Whatever joint law of readiness times we start with, at least one of the three proportions
would have to deviate in a specified direction by at least 1/12.
The relevant condition is determined by that law. All three thresholds must be met together.
A [one-sided probability bound](Sampling.lean) therefore gives at most exp(−n/72)
for the pattern under **every** law in the family.
At 2,016 trials per condition that is less than one in a trillion.

These are hypothetical observations. That small number bounds the chance of the specified pattern
under the assumptions. It supplies no posterior probability for any theory of human agency.
Choosing thresholds after seeing the data, learning across trials, or a delay that affects both
processes could invalidate this use of the bound.
[One shared fair bit](Dependence.lean) sets the same individual readiness distribution in all
three conditions while making the pattern occur half the time for every positive batch size.
Reuse the pair (0, 1) or (1, 0) throughout the first two batches and reverse it throughout the third.

## What would the failure establish?

An ordinary rival [waits for both checks](Waiting.lean) before committing.
If both would have finished in the first bin, a delay to either moves the decision into the next bin.
The threshold report now has probability one, even with a completely fixed rule.
The late rates would be 0%, 100%, 100%. To get exactly 25%, 75%, 75% instead,
[require both checks on half the trials](Mixed.lean), with both immediately ready.
On the other half, allow either check to suffice and give the pair equal chances
of both being immediately ready or both taking a tick.
Evidence against the first-arrival assumption could favor this rival without supporting a new power.

Conversely, suppose the race account survives and we learn its entire distribution.
In a conflict, a single bit might give one consideration a one-tick head start.
Let either the proposed personal bit or an unowned bit do that job.
Give them independent draws with the same bias and admit all four pairs in the original comparison.
[Every test in this menu](Main.lean) can agree on purpose, time and answer,
despite opposite verdicts about control at baseline under the proposed classification.
Here both inputs are hidden. An independent reading of the proposed personal bit paired
with the baseline answer could [distinguish the programs](../Reports.lean)
when each value has positive probability.

[The ambiguity extends to any distribution of readiness times](Source.lean).
Give both candidate sources independent schedules from that law.
Even if we admit only schedule pairs with positive probability, the two programs give opposite
verdicts in the baseline conflict exactly when both decisions have positive probability.
Treating those pairs as admissible at one fixed physical past is a further assumption.
The frequencies across different trials do not establish it.
When both purposes support the same answer there is no such contrast in the answer.
To reopen that question, we need evidence about **what set the priority and why we should credit it**.
