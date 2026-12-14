module

public import Ex.FreeWill.Deliberation.Model

/-!
# Ordinary observations and verdict interventions

The two models give the same cue, verdict, and order for every normal run with coupled noise.
Setting the verdict to `true` at cue `false` raises the probability of the order `true` in one model.
The probability in the other model stays at its baseline.
This concerns the causal influence of the imposed verdict on the order distribution.
The source of the verdict is a separate question.

## Main statements

* `observations_agree`
* `verdict_intervention_changes_chance` and `cue_rule_intervention_chance_stays_fixed`
* `no_imposed_verdict_guarantees_an_order`
* `observations_do_not_determine_verdict_effect`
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
