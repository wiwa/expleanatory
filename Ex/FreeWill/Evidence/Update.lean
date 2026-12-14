module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Does the observation favor a hypothesis?

Fix a discrete prior and one predictive law under each hypothesis.
Use Bayes' rule only for observations with positive predictive probability.
The hypotheses can themselves average over competing mechanisms.

## Main statements

* `relative_gain_iff` compares posterior to prior odds by cross multiplication.
  It includes the case in which just one of the hypotheses rules out the observation.
* `no_update_iff` tests whether every possible update leaves the prior unchanged.
  Only hypotheses with positive prior mass matter.
-/

@[expose] public section

namespace Ex.FreeWill.Evidence

open scoped ENNReal

variable {H V : Type*} (prior : PMF H) (predict : H → PMF V) (v : V)

/-- Condition on an observed report by normalizing prior mass times likelihood.
A zero-probability report under the mixture supplies no update by this formula. -/
noncomputable def posterior (seen : v ∈ (prior.bind predict).support) : PMF H :=
  PMF.normalize (fun i => prior i * predict i v) seen ((prior.bind predict).apply_ne_top v)

private theorem posterior_mul (seen : v ∈ (prior.bind predict).support) (i : H) :
    posterior prior predict v seen i * (prior.bind predict) v = prior i * predict i v := by
  exact ENNReal.div_mul_cancel seen ((prior.bind predict).apply_ne_top v)

/-- Positive prior weights keep the comparison meaningful even if one posterior
weight vanishes. A third hypothesis can make the observation possible. -/
theorem relative_gain_iff (seen : v ∈ (prior.bind predict).support)
    {i j : H} (hi : i ∈ prior.support) (hj : j ∈ prior.support) :
    posterior prior predict v seen j * prior i < posterior prior predict v seen i * prior j ↔
      predict j v < predict i v := by
  rw [← ENNReal.mul_lt_mul_iff_left seen ((prior.bind predict).apply_ne_top v),
    mul_right_comm _ (prior i), mul_right_comm _ (prior j), posterior_mul, posterior_mul,
    mul_right_comm (prior j), mul_right_comm (prior i), mul_comm (prior j) (prior i)]
  exact ENNReal.mul_lt_mul_iff_right (mul_ne_zero hi hj)
    (ENNReal.mul_ne_top (prior.apply_ne_top _) (prior.apply_ne_top _))

/-- Every defined update preserves the full prior exactly when every two hypotheses
in its support predict the same distribution of the report. -/
theorem no_update_iff :
    (∀ y (seen : y ∈ (prior.bind predict).support), posterior prior predict y seen = prior) ↔
      ∀ i ∈ prior.support, ∀ j ∈ prior.support, predict i = predict j := by
  constructor
  · intro unchanged i hi j hj
    refine PMF.ext fun y => ?_
    by_cases seen : y ∈ (prior.bind predict).support
    · have same (k : H) (hk : k ∈ prior.support) :
          (prior.bind predict) y = predict k y := by
        have eq := posterior_mul prior predict y seen k
        rw [unchanged y seen] at eq
        exact (ENNReal.mul_right_inj hk (prior.apply_ne_top k)).mp eq
      exact (same i hi).symm.trans (same j hj)
    · have zero (k : H) (hk : k ∈ prior.support) : predict k y = 0 :=
        (PMF.apply_eq_zero_iff _ _).mpr fun hy =>
          seen ((PMF.mem_support_bind_iff _ _ _).mpr ⟨k, hk, hy⟩)
      exact (zero i hi).trans (zero j hj).symm
  · intro equal y seen
    refine PMF.ext fun i => ?_
    by_cases hi : i ∈ prior.support
    · have common : prior.bind predict = predict i := by
        refine Eq.trans ?_ (PMF.bind_const prior (predict i))
        refine PMF.ext fun z => tsum_congr fun j => ?_
        by_cases hj : j ∈ prior.support
        · rw [equal j hj i hi]
        · rw [(PMF.apply_eq_zero_iff _ _).mpr hj, zero_mul, zero_mul]
      apply (ENNReal.mul_left_inj seen ((prior.bind predict).apply_ne_top y)).mp
      rw [posterior_mul, common]
    · apply (ENNReal.mul_left_inj seen ((prior.bind predict).apply_ne_top y)).mp
      rw [posterior_mul, (PMF.apply_eq_zero_iff _ _).mpr hi, zero_mul, zero_mul]

/--
info: 'Ex.FreeWill.Evidence.relative_gain_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms relative_gain_iff

/--
info: 'Ex.FreeWill.Evidence.no_update_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_update_iff

end Ex.FreeWill.Evidence
