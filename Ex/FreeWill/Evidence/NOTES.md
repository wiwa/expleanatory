# When does a decision count as evidence?

*Analysis and statistical reconstructions by Codex (AI).*

A family of models can contain a version that reproduces the whole record.
If the family gave that version little weight before the test, the record can still favor a rival.
For the underlying question of control, see [what would show who settled a decision](../Agency/NOTES.md).

## When someone declines to give odds

Suppose one account permits either answer and the other allows only *no*.
A *yes* would refute the second. No experiment that merely repeats this question is guaranteed
to separate them. The first account also permits an endless run of *no* answers.
A single prohibition can have teeth even when nobody offers probabilities.

In [`Permissions`](Permissions.lean), after any record each test has at least one permitted response.
A probability law must put its positive mass on permitted answers at records it can reach.
Some permitted answers may have zero mass. We impose no other constraints on the law.

[Exactly one of these possibilities holds](Permissions.lean).

1. Some adaptive experiment guarantees one verdict under the first account
   and the opposite verdict under the second, on every permitted path.
2. One probability law fits both. In fact, a deterministic one suffices.

If there is no decisive experiment, whatever we ask must admit a shared answer
after which there is still no decisive experiment. Otherwise we could ask that question
and follow each answer with its own winning continuation. Always picking a shared answer
that preserves the stalemate gives the common law. This constructs a compatible prediction.
It supplies no reason to think the source actually follows that law.

[An example](Exclusions.lean) shows why the experimenter may need to adapt.
The first answer is a cue. Only the second question can expose the source, and only if it matches the cue.
Every fixed list of questions can miss. Asking the question named by the cue always works.

## What changes when we have predictions?

Take two specified predictive laws, with positive prior weight on each.
For an observation with positive probability under both, the multiplier on their relative odds
is the ratio of their likelihoods. An observation assigned zero mass by one law
and positive mass by the other gives the first zero posterior weight.
This conclusion about the specified laws leaves physical possibility open.
If the whole model gives the record zero probability, this update is undefined.
[Bayesian comparison](Update.lean) · [Inductive logic](https://plato.stanford.edu/entries/logic-inductive/)

A [plan](Protocol.lean) can choose the next test from the complete record or stop and report.
Each path is finite. With infinitely many possible observations there need be no common length limit.
Predictions can depend on the entire experimental record. An experimental record is distinct from
the physical past that a same-past replay would have to fix.

For discrete observations the following are [equivalent](Main.lean).

* The next observation has the same law under both accounts after every reachable record, for every test.
* Every prescribed finite record has the same probability.
* Every adaptive yes/no report has the same distribution.

If a record differs in probability, ask its questions in order and report whether every answer matched.
The probability of a match differs under the two laws.
When the laws agree after every reachable record, even arbitrary final reports
and shared randomization over plans have the same distribution. [Binary test](Detection.lean)
Thus every defined update from these tests leaves a discrete prior unchanged exactly when
its positive-weight hypotheses agree in this sense.

### Why fitting every report can be cheap

Let D copy either a proposed personal bit A or an outside bit U.
Let a test record D together with anything discrete, including a reported purpose and a timing bin.
Suppose we are free to choose how those other observations arise.
[For **any** prospective law of the full records](../Agency/Representation.lean),
give A and U independent copies of the predicted distribution of D after each history and test.
Use the law's conditional distribution for the rest of the record given D.
Both programs now fit every test, with the same input and report laws.

This construction can write a report that says “I directly saw A resolve the tie.”
It gives no reason to trust that report or to think earlier physical measurements were caused by D.
It also cannot establish the real availability of alternatives. Those are separate assumptions.

For a calibrated channel shared by the two programs given the inputs and D,
[the exact condition](../Agency/Observation.lean) for matching is simple.
The two ways the inputs can disagree, (0, 1) and (1, 0), must have equal probability.
If positive, the extra record must also have the same law at those pairs for each fixed D.
A measurement of A paired with D can break this symmetry even when the separate histograms
of A and D agree perfectly. A direct log of which program ran can violate the shared-channel premise.
[Examples](../Agency/Reports.lean) · [Adaptive tests](../Agency/Main.lean)

### How much can repetition buy?

* Draw a fair bit twice or show the same fair bit twice. Each reading in isolation is fair.
  *Yes then no* has probability 1/4 in the first model and zero in the second. [Memory](Memory.lean)
* Now both models keep their first bit. One starts with a 1/2 chance of *yes*, the other with 3/4.
  Repeated questioning leaves the sum of the two error probabilities at least 3/4.
  Independent restarts of the **whole experiment** allow both errors to become arbitrarily small.
  [Same hypotheses, different designs](Reset.lean)
* More generally, if a binary report's probabilities differ by Δ, thresholding its frequency
  halfway between the predictions after n independent restarts bounds each error by
  exp(−nΔ²/2). For a fixed pair of laws some plan can do arbitrarily well this way
  exactly when their reachable predictions differ. [Bound and converse](Repetition.lean)

For a hidden mechanism chosen once, [sequential predictions](Mixture.lean) must use the weights
updated by previous answers. This gives the same law as drawing the mechanism once and sticking to it.
Reusing the original weights on each question would in general describe a new draw.
For any adaptive test the [shared probability mass](Overlap.lean) on common mechanisms
bounds the sum of the two errors from below. Testing a person repeatedly needs its own account
of what persists, what changes and what is independently sampled.

## Would agreement with physics be a wild coincidence?

[Pereboom, §3 and note 36](https://static1.1.sqspcdn.com/static/f/38692/516717/1265117898020/Defending%2BHard%2BIncompatibilism.pdf#page=26)
asks why a distinct exercise of agential power would so neatly respect rates for physical components
of actions. He uses a class with antecedent probability about 32% and considers whether
there are enough comparable cases. His argument is about what would be surprising.
[Müller, §§3–4](https://academic.oup.com/mind/article/132/527/789/7146540)
challenges the expectation of a discrepancy. Free choice need not mean unbiased tie-breaking.
Where the physical rate was estimated from the very choices under discussion, agreement can be built in.

To test for a coincidence we need an independent prediction for the physical events
and a justified link from those events to the decisions we count.
Take 1,000 comparable decisions with independent answers conditional on one fixed rate.
Specify in advance that the only report will be whether 270 through 370 answers inclusive were *yes*.
The sample size, reporting rule and rivals are hypothetical choices for this example.

| Proposed law | Probability of this report saying “match” |
|---|---:|
| Reference with 32% yes | 0.999384829 |
| Different source with the same 32% law | 0.999384829 |
| Choose once, equally between the 32% law and a 50% law | 0.499692415 |
| Fixed nearby rival with 31.95% yes | 0.999392926 |

The decimals are rounded evaluations of the [binomial sum](../Coincidence/Binomial.lean).
Lean checks the following comparisons.

* A shared law gives [identical reports](../Coincidence/Main.lean).
  [Both copy programs](../Coincidence/Example.lean) can have the 32% law with different verdicts about control.
* A match [favors the reference over the mixture](../Coincidence/Example.lean),
  even though the mixture gives the matching law half its weight. The odds multiplier is about two.
  A more general [bound](../Coincidence/Main.lean) charges the rival for all its weight near the
  target and allows for a statistical fluctuation in the remaining cases.
* With the same interval the nearby rival [wins by a tiny amount](../Coincidence/Nearby.lean).
  The direction comes from an exact integer comparison. The size gives little ground for a preference.
* If we keep the **exact count** and it is 320,
  [the reference wins](../Coincidence/ExactCount.lean) against every discrete mixture giving positive
  weight to a different fixed rate. Under these independent draws, the probability of the
  [whole sequence](../Coincidence/Exact.lean) is maximized at its observed proportion.
  Counting all its possible orderings multiplies both likelihoods by the same factor.
  Choosing the observed proportion as the prediction after seeing the count would win by construction.

Codex's assessment is that distinct causation alone gives no quantitative reason to expect divergence.
The coincidence argument needs that additional premise. A defender who supplies a single matching version
has answered a claim of impossibility. To answer a claim about likelihood, they need to explain
how much weight the account put on matching behavior and why.
Here each rival specifies what would happen if it were true. We need no pair of conflicting
objective chances for the same event in one world. The illustrative mixture weights
give a comparison for the specified rivals. Applying it to a philosophical theory would require
grounds for the weights and a law connecting its claims to observations.

## How many revisions can an account survive?

Number the tests. Our benchmark always answers *yes*. Each rival eventually answers only *no*,
with any pattern allowed before its own cutoff. Every version can fail a test.
Yet for **each** terminating adaptive investigation some version [matches the whole path](../Revision/Main.lean).
Choose a cutoff beyond the largest index asked on that path.
There is no single version matching all tests.

Two different constraints change the result for stable deterministic replies.

1. A [single conclusive experiment](../Revision/Main.lean) exists exactly when finitely many questions
   together expose all versions. One sufficient condition is a [compact family](../Revision/Compact.lean)
   in which each discrepancy persists on a neighborhood and each version has a discrepancy.
2. [Fix a discrete prior on versions](../Revision/Prior.lean) before testing.
   If each positive-weight version differs somewhere, a finite test can make the rival's probability
   of passing as small as desired. Cover the finitely many versions carrying most of the weight.
   A single matching version with positive weight puts a floor on that probability.
   The test may depend on the prior. These results assume stable, error-free replies.

A legitimate revision can explain an old anomaly and risk a new failure.
Record what the old account predicted, what the new one gives up and which fresh case could matter.
When the only defense is that some revision can be chosen after every test, reject that defense
as evidence for the proposed source. A new argument can earn a new hearing.
