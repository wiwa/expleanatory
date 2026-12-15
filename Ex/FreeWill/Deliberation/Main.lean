module

public import Ex.FreeWill.Deliberation.Model

/-!
# Is the machine reading the cue or the verdict?

Normally the verdict copies the cue. To tell which one the machine reads,
force them to disagree. In the [drink example](COMPANION.md), `false`
means tea and `true` means coffee. Set the verdict to coffee while the cue
still says tea. The test assumes we can do this without changing the noise
that sometimes flips the order.

## Main statements

* `observations_agree` pairs every ordinary run with one in the other model
  by using the same noise in both.
* `verdict_intervention_changes_chance` and `cue_rule_intervention_chance_stays_fixed`
  separate the models when we override the verdict.
* `no_imposed_verdict_guarantees_an_order` shows that even the machine
  that reads the verdict can still give either drink.
* `observations_do_not_determine_verdict_effect` rules out inferring the
  effect of an override from the ordinary records alone.
-/

namespace Ex.FreeWill.Deliberation

/-- The observed triples agree even for each particular cue and each particular noise state. -/
public theorem observations_agree : observation verdictRule = observation cueRule := rfl

/-- The probability of `true` rises from one quarter to three quarters under the verdict intervention. -/
public theorem verdict_intervention_changes_chance :
    chance verdictRule false false = 1 / 4 ∧ chance verdictRule false true = 3 / 4 := by
  decide +kernel

/-- In the cue-driven model, either imposed verdict leaves the probability at one quarter. -/
public theorem cue_rule_intervention_chance_stays_fixed :
    chance cueRule false false = 1 / 4 ∧ chance cueRule false true = 1 / 4 := by
  decide +kernel

/-- At cue `false` in the verdict-driven model, either imposed verdict leaves both orders
possible even though the verdict changes their probabilities. -/
public theorem no_imposed_verdict_guarantees_an_order (verdict order : Bool) :
    ¬ ∀ noise, verdictRule false verdict noise = order := by
  intro guarantee
  have different : verdictRule false verdict 0 ≠ verdictRule false verdict 1 := by
    cases verdict <;> decide +kernel
  exact different ((guarantee 0).trans (guarantee 1).symm)

/-- Identical ordinary observations are consistent with opposite verdicts about the intervention
changing the probability of the order. -/
public theorem observations_do_not_determine_verdict_effect :
    ∃ first second : OrderRule,
      observation first = observation second ∧
        VerdictAffectsChance first ∧ ¬ VerdictAffectsChance second := by
  refine ⟨verdictRule, cueRule, observations_agree, ?_, ?_⟩
  · change chance verdictRule false false ≠ chance verdictRule false true
    rw [verdict_intervention_changes_chance.1, verdict_intervention_changes_chance.2]
    decide +kernel
  · change ¬ (chance cueRule false false ≠ chance cueRule false true)
    exact fun h => h (cue_rule_intervention_chance_stays_fixed.1.trans
      cue_rule_intervention_chance_stays_fixed.2.symm)

/-- info: 'Ex.FreeWill.Deliberation.observations_agree' does not depend on any axioms -/
#guard_msgs in
#print axioms observations_agree

/--
info: 'Ex.FreeWill.Deliberation.verdict_intervention_changes_chance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verdict_intervention_changes_chance

/--
info: 'Ex.FreeWill.Deliberation.cue_rule_intervention_chance_stays_fixed' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms cue_rule_intervention_chance_stays_fixed

/-- info: 'Ex.FreeWill.Deliberation.no_imposed_verdict_guarantees_an_order' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms no_imposed_verdict_guarantees_an_order

/--
info: 'Ex.FreeWill.Deliberation.observations_do_not_determine_verdict_effect' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms observations_do_not_determine_verdict_effect

end Ex.FreeWill.Deliberation
