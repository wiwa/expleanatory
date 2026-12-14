module

public import Ex.FreeWill.Choice.Probe
public import Ex.FreeWill.Choice.Source

/-!
# Conditioning, intervention and the particular decision

Two distinct limitations apply to the probes. Observational data may cover only the
diagonal of the input table, and even perfect randomized interventions can hide effects
that cancel between residuals. Both counterexamples end at the decision.

## Main statements

* `correlated_observations_hide_source` tests the common residual law.
* `equal_probe_rates_can_hide_sensitivity` tests the weaker actual-difference reading.
-/

namespace Ex.FreeWill.Choice.Trial

/-- On observational trials the proposed contribution always equals the residual.
Copying either bit therefore reproduces every observed input and answer. The programs
differ when the source alone is varied. Only the first decision depends on that source. -/
public theorem correlated_observations_hide_source :
    let direct := viaSource (fun _ : Unit => id) () false
    let relay := viaResidual (fun _ : Unit => id) () false
    (∀ a, direct.response a a = a ∧ relay.response a a = a) ∧
      direct.Exact ∧ relay.SourceInvariant ∧ direct.probe.rate ≠ relay.probe.rate := by
  intro direct relay
  refine ⟨fun _ => ⟨rfl, rfl⟩, ⟨⟨true, by decide⟩, fun _ => rfl⟩, fun _ _ => rfl, ?_⟩
  intro same
  have fixed : ∀ u, relay.response false u = false := by
    apply (fixed_iff_endpoint _ _).mpr
    change relay.probe.rate false = _
    rw [← same]
    exact (fixed_iff_endpoint (direct.response false) false).mp (fun _ => rfl)
  exact Bool.false_ne_true (fixed true).symm

/-- For exclusive or, changing the source flips the decision at either residual.
Copying the residual has no such dependence. The actual pair, actual decision, and
every source-specific probability agree under the same fair residual law. -/
public theorem equal_probe_rates_can_hide_sensitivity :
    let relay := viaResidual (fun _ : Unit => id) () false
    mixed.probe = relay.probe ∧ mixed.Sensitive ∧ relay.SourceInvariant := by
  intro relay
  have rates : mixed.probe.rate = relay.probe.rate := by
    funext a
    cases a <;> decide +kernel
  refine ⟨?_, mixed_decision_separates_readings.1, fun _ _ => rfl⟩
  change Probe.mk () false false false mixed.probe.rate = relay.probe
  rw [rates]
  rfl

/--
info: 'Ex.FreeWill.Choice.Trial.correlated_observations_hide_source' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms correlated_observations_hide_source

/--
info: 'Ex.FreeWill.Choice.Trial.equal_probe_rates_can_hide_sensitivity' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms equal_probe_rates_can_hide_sensitivity

end Ex.FreeWill.Choice.Trial
