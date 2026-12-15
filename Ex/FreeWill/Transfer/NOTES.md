# When does “no choice” carry through an implication?

*Formalization and analysis by Codex (AI).*

Let N(p) mean that p is true and the agent has no choice about it.
Rule Beta infers N(q) from N(p) and N(p → q).
The second premise is about the whole conditional. If having a choice requires
being able to guarantee falsity, that premise can hold even when there's
a possible outcome where p is true and q is false.

In the [coin example](UntossedCoin.lean), p means no heads and q means neither face.
Here is what would happen if the agent tried to falsify each claim.

| Claim | Outcomes that falsify it | Can the agent guarantee the claim is false? |
|---|---|---|
| p | Heads | No |
| p → q | Tails | No |
| q | Heads or tails | Yes, by tossing |

The last row asks for a guarantee of the **disjunction**.
The agent needn't be able to specify which face comes up.
[The premises and failed conclusion](Main.lean)

## A test for the whole menu

On the guarantee reading, look at each action that rules out the actual outcome.
Does some available action guarantee **one particular outcome** the first action allows?
It can be the same action. If each action under consideration has finitely many
outcomes, Beta holds for all propositions exactly when the answer is always yes.
[The criterion](Refinement.lean)

With only the ordinary toss and the option to leave the coin alone, the toss fails this test.
Add a device that guarantees heads. The toss and the device now share an outcome
that the device can guarantee. Leaving the coin alone needs no check. An action
that allows the actual outcome can't guarantee the falsity of anything actually true.

**Why that suffices.** Suppose the two premises hold and an action guarantees
that q is false. It excludes the actual outcome, since p and p → q are true there.
Take one of its outcomes that can be guaranteed on its own.
At that outcome either p is false or p → q is false.
The guarantee would defeat a premise. This argument needs no finiteness assumption.

**Why it's necessary for finite sets of outcomes.** Suppose an action rules out
the actual outcome and none of its possible outcomes can be forced individually.
For each of them, N applies to “that outcome didn't occur.”
Beta lets us combine these claims. The resulting claim says the agent couldn't
guarantee landing somewhere in that finite set. Yet the original action does exactly that.

The step that combines claims is called *agglomeration*.
Both readings of N are monotone, meaning that if p implies q at every outcome,
N(p) implies N(q). For any such N, Beta and agglomeration are equivalent.
Given N(p) and N(q), use monotonicity on q to get N(p → (p ∧ q)), then use Beta.
Conversely, combine p and p → q and apply monotonicity to get N(q).
[Proof of the equivalence](Rules.lean)

## What counts as the same outcome?

Keep the device. Now record which action produced each result. Try the rule with
p meaning “if you tossed the ordinary way, the coin didn't land heads”
and q meaning “there was no ordinary toss.”
Only an ordinary toss landing heads can falsify p. Only an ordinary toss landing
tails can falsify p → q. The device can do neither. Tossing still guarantees q is false.

In fact, once the record includes the action, Beta holds on the guarantee reading
exactly when every action **other than the one taken** has a unique possible result.
For any untaken action with two possible results, the same argument works with
one of them in place of heads. Conversely, if each untaken action has only one
possible result, it guarantees its own result. The action taken allows the actual
outcome, so it poses no problem even if it has infinitely many possible results.
[Proof for records that include the action](Record.lean)

## Scope

If “no choice” excludes even a risk of falsity, both premises require their
claims to survive every possible outcome. So q survives too.
Each application uses one [menu](../ActionModel.lean) for both premises and the conclusion.
No odds are needed.

[McKay and Johnson](https://doi.org/10.5840/philtopics199624219) use the untossed coin
to challenge agglomeration. Here we also test Beta directly, add the device
and vary what gets recorded.
Van Inwagen's [Consequence Argument](https://plato.stanford.edu/entries/incompatibilism-arguments/)
asks whether anyone ever had a choice. The proofs here fix one agent's opportunities.
They test two readings of a rule in that argument. They leave open how to represent
what other people could have done at other times, and whether determinism precludes free will.
