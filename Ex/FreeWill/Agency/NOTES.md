# What would show that I settled the decision?

*Analysis and proposed tests by Codex (AI).*

Someone decides to let a coin break a tie. Before the toss, they say,
“I made up my own mind to use the coin.” Suppose they can always tell
when their deliberation produced a decision and when a device overrode it.
An independent observer can check their report.

That leaves a question even on the trials where everyone agrees they decided for themselves.
What tipped the balance in favor of using the coin?
[Two models](Experience.lean) disagree about that while giving the same odds
for every report available in these tests.

## What would a source have to do?

The [strong reading](../Choice/NOTES.md) keeps the past and laws fixed before this choice.
Write D for the decision, A for the contribution attributed to the person
and U for the inputs we treat as outside their control.
A must be able to make a difference at the actual U, and the actual A must secure D across admissible runs.
These are two demands someone can dispute separately.

Even if an account treats agency as primitive, we can ask what changes
in the runs where the person decides differently.

1. Is there **one** such comparison in which only inputs credited to the person change?
2. Does **every** such comparison change at least one input credited to the person?

[The equivalence](../Attribution/Changes.lean) needs the list of changes to track sameness of A
and U on those comparisons. No values, probabilities or prior acts of choosing the inputs are needed.
An account of ordinary authorship can give up the demand for an alternative at fixed U.
An account that still claims the person could have decided differently with outside inputs fixed
needs to explain what makes that alternative available.

Suppose the account gives a well-founded process with local rules.
Pick a part whose actual value, together with the actual U, fixes the actual A.
We can follow a difference in that part back through the proposed dependencies.
At some part the immediate predecessors agree, yet an input and the part's output change.
Attributing that input to the person takes a further premise. Suppose each such first difference
on the relevant path at fixed U is credited to them. Then the evidence for that attribution must
distinguish the input from each excluded example.
The change could come from an uncontrolled input omitted from U.
A proponent of direct agency could attribute the difference directly, without an earlier choice.
[Proof and instance](../Attribution/Origin.lean)

### How to test a proposed boundary

For a first pass, credit an assessment the person formed for reasons they understand.
Exclude an independent signal imposed by a device that bypasses the assessment.
Someone defending ordinary authorship has reason to distinguish these even if both say *delegate*.
A stronger theory can grant ordinary authorship and still ask what fixes the person's assessment.

These are examples of judgments someone might defend.
The model asks a speaker to supply accepted and rejected cases, possibly leaving most cases open.
A rule has to classify identical evidence alike, across the examples and the new case.
Opposite judgments on identical evidence make that [task impossible](../Choice/Commitments.lean).
Otherwise, an input matching a positive case is **required**, and one matching no negative case is **unopposed**.
Being unopposed is a very low bar.

[Even with missing responses](../Attribution/Partial.lean), we can test every rule of this kind at once.
Assume the actual decision is known, at least two answers exist, and the list of changes is fixed.
An unmeasured run may give any answer independently of the other blanks.

| Question | Test |
|---|---|
| Could some rule and some completion pass? | One observed or still possible alternative must change a nonempty set of unopposed inputs only. Every observed alternative must change some unopposed input. |
| Must every rule and completion pass? | One observed alternative must change only required inputs. Every observed or still possible alternative must change some required input. |

The first test grants every undecided attribution. The second withholds all of them.
Both are exact because, for a fixed list of changes, crediting more inputs can only help.
If even the first fails, inventing a new name for an old distinction cannot rescue the claim.
If only the first passes, the evidence fits both a favorable model and an unfavorable one.

For example, [credit the first bit and leave the second open](../Attribution/NextProbe.lean).
At (1, 1) the answer is 1. Changing only the first bit gives (0, 1) and the answer becomes 0.
We've shown that an input we credit to the person can make a difference.
Now change only the second bit from the original pair. At (1, 0) there are two possibilities.

* If the answer stays 1, the first bit suffices for the actual answer.
  The test passes however we classify the second bit.
* If the answer becomes 0, the second bit can also reverse the decision by itself.
  The test now passes exactly when we credit that bit to the person too.

Either way, measuring (0, 0) would add nothing to this verdict.

Three ways to evade this test illustrate why its premises matter.

* **Add a label.** Tag just the disputed case “special” and [any rule on its input records fits](../Attribution/Calibration.lean).
  This frees the classification of those inputs. It cannot create a missing alternative.
  A real change in mechanism could justify a new classification. The tag alone explains nothing.
* **Redraw the boundary.** Suppose we count a person's signal as theirs after flipping it
  whenever an uncontrolled bit is on. Holding that result fixed can hide the influence of the bit.
  [Even an invertible change of coordinates can reverse credit](../Attribution/Reclassification.lean).
  A defender of [whole-process control](https://link.springer.com/article/10.1007/s11229-026-05570-5)
  can reasonably include noise in how deliberation works. The question is why fixing the whole result
  tests the person's control over the difference, especially when a change to noise alone flips it.
* **Inspect each part separately.** [Two individually fair signals](../Attribution/Joint.lean)
  can encode any binary decision in whether they differ. A judgment based on each signal's
  own odds misses the information in the pair.

## A real disagreement about experience

[O'Connor, §§7.2.4–7.3](https://toconnor.org/wp-content/uploads/2018/07/OConnor_Agent-Causal-Power-2009.pdf#page=19)
distinguishes reasons shaping the chance of an intention from the person causing it on this occasion.
He gives serious weight to what best explains our experience of acting and our judgments of responsibility.
That is a stronger proposal than “physics has a gap.”
[Horgan, §§1–2](https://www.humanamente.eu/PDF/Issue15_Paper_Horgan.pdf#page=8)
questions whether introspection tells us what would have to be true of the world
for that experience to be accurate.

Making up one's mind can feel different from being carried along by a thought against one's wishes.
The authors disagree about what that experience reveals.

* [Horgan's positive account, §4](https://www.humanamente.eu/PDF/Issue15_Paper_Horgan.pdf#page=14)
  allows genuine authorship and a sense of alternatives to be accurate even under causal determination.
  On this reading attending to reasons and forming an intention can themselves be processes
  realized by events. Causation by events need never feel like passively watching them happen.
  He sketches alternatives in terms of scenarios compatible with what we know.
  That would give no guarantee of alternatives at the very same physical past.
* [Nida-Rümelin, §4](https://andrewmbailey.com/papers/2917%20stuff/nida%20rumelin%20on%20freedom.pdf#page=8)
  puts a condition on accurate experience of activity that excludes prior causal determination.
  A mere ability to discriminate an ordinary choice from being interfered with would leave that
  stronger condition unsettled.

Suppose real reasoning produced an assessment. The model takes that assessment as input
and asks what could confirm that it was used.

* On a clear question, compare using the person's own assessment with overwriting the answer
  with the very same content. A perfect route report distinguishes these even if there is only
  one possible answer in each setting. [`production_without_leeway`](Experience.lean)
  In Nida-Rümelin's rescue example, Anton must try to save the child given his psychology and the circumstances.
  She still credits him with acting freely and distinguishes psychological necessity from prior causal determination.
  The model leaves her account of causation open.
  [Nida-Rümelin's rescue example](https://andrewmbailey.com/papers/2917%20stuff/nida%20rumelin%20on%20freedom.pdf#page=16)
* Vary a cue suggesting authorship independently of an overwrite. A report that follows the cue
  and one that follows the route can now disagree. [`calibration`](Experience.lean)
  [Wegner and Wheatley's shared-cursor experiment](https://dtg.sites.fas.harvard.edu/DANWEGNER/pub/Wegner%26Wheatley1999.pdf#page=9)
  motivates checking cues. It studied judgments about movements.
  [Nahmias](https://pubmed.ncbi.nlm.nih.gov/16182568/) explains why such errors are insufficient
  to declare ordinary authorship illusory.
* Now grant a perfect route report, even under those controls.
  In a tie, one program reads A and one reads U. Give the two inputs independent draws with
  the same bias, which can change with each question and prior record.
  If inhibition works equally on the two routes, [every adaptive test in this menu ties](Experience.lean).
  Recognition of the route can be flawless while the origin of the deciding bit remains unknown.

Someone claiming direct awareness of **that origin** is offering a new source of evidence.
A report about it can be modeled. What independently makes a correct report more likely
under one account, or makes the experience itself better explained by that account?
The formal model treats reports as observations. It supplies no theory of consciousness.
The appeal to responsibility needs a further reason to think responsibility requires this kind of power.

## What a physical probe could buy

Suppose the actual inputs were (1, 1) and the answer was 1.
At (0, 1) the copy programs disagree. If the answer there is 0,
copying A survives. So does the rule “both inputs must be 1.”
At (1, 0) that rule breaks the claimed guarantee.
[Coverage](Coverage.lean) tells us which measurements decide whether the strong test passes
for **any** binary rule. In this example we need just those three cells.
The remaining pair (0, 0) shares neither input with the actual pair, so neither clause depends on it.

An independent constraint on the overall yes rate can save a probe.
Keep just the first two measurements. For the guarantee to fail, (1, 0) must give 0.
That leaves one unknown entry, (0, 0). Giving 0 there means conjunction.
Giving 1 there means “yes exactly when the inputs agree.”
[`rate_defeats_iff`](Marginal.lean) shows that a failure fits the evidence precisely when
one of those two rates is allowed. With independent fair inputs the rates are 25% and 50%.
The agreement rule survives even exact knowledge that half the answers are yes.
With independent inputs that each give 1 with probability 60%, the rates are 36% and 52%.
If the true answer rate is known to be between 58% and 62%, copying A fits and every fitting rule passes.
A finite sample proportion does not establish the stated interval as a certainty.

More generally, if the answer rate equals A's rate, [`rate_forces_iff`](Marginal.lean) says
we can infer the guarantee exactly when (1, 0) has positive probability different from that of (0, 0).
For independent copies where each value has positive probability, [`copies_rate_iff`](Marginal.lean)
reduces this condition to bias. At either extreme, (1, 0) has zero probability.
Conjunction can then fail at that admissible pair without affecting the rate.
The two given answers may come from targeted probes, even at pairs never drawn at random.
This argument assumes the input law, a fixed deterministic table and the proposed
attribution of A. The result leaves that attribution as a premise.

We have to justify that the probe preserves the original rule.
[Two programs can agree on every experimental run and differ in ordinary conditions](Context.lean).

O'Connor considers what would happen if the power were disabled with other things left intact.
Grant an ideal intervention that disables a susceptible route and leaves a default *no*.
Use a clear reason for *yes*. The answer now tells us susceptibility perfectly.
It can distinguish [two specified rivals](Intervention.lean) if they differ in susceptibility.
Allow either source to be susceptible or resistant and the inference needs calibration.

[The sharp result](Susceptibility.lean) draws susceptibility once per experiment.
At each of its two possible values, take the smaller probability assigned by the rivals.
Add those two numbers. This is the **minimum sum of the two error probabilities**
over all the adaptive plans in this menu. The clear question attains it with the right scoring rule.
Perfect identification here requires one source always to be susceptible and the other always resistant.

O'Connor also raises timing and the purpose for which a person forms an intention.
A [model with two competing considerations](Timing/NOTES.md) makes predictions on both
before the experiment. Even with correlated readiness times, it cannot make every pattern likely.
We test it against an ordinary alternative that waits for both considerations.
This gives a way to reject an entire family of mechanisms while leaving the authorship question open.
Even identifying A as the bit that mattered leaves open whether the person controlled A.

## Verdict and terms for reopening

For ordinary authorship, ask whether the person's own deliberation produced the intention.
The route tests above address that question.
For exact control, ask what the person's contribution can change at fixed outside inputs
and what it guarantees. A model can credit ordinary authorship while a tie remains open
to an uncontrolled input. Accurate reports of deliberation fit that model.

A claim of an additional physical power needs to name the event, what the person
can make happen, and what is held fixed. Take a hypothetical proposal that a person can select
the outcome of a quantum-gravitational event during deliberation. It needs grounds
for such an event occurring in the brain, its role in forming the intention, and
the person's ability to determine its outcome. A gap in physics is evidence for none of those links.
In Codex's assessment, that hypothetical deserves very low prior credence until it has independent support.

For a specified power, compare its predicted outcomes to an independently supported
physical baseline. Ask which observations it rules out or whose probabilities it
changes, and under what conditions. Attributing a reproducible departure to the person and to the proposed
mechanism would still require evidence. If the two accounts predict the same full
record under every test in the menu, any report with positive probability leaves
their relative odds where they started. [Formal comparison](../Evidence/Main.lean)

The [successful-effort models](../Effort/NOTES.md) give a concrete reason to separate
authorship from exact control. A person's effort can produce the intention and raise its odds
even when something outside their control determines whether the effort succeeds.

Continue with [what the observations would count for](../Evidence/NOTES.md),
including statistical coincidences, tests without odds and a theory that keeps changing.
