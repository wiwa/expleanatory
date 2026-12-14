module

public import Ex.FreeWill.Evidence.Main
public import Ex.FreeWill.Evidence.Overlap

/-!
# One hidden mechanism throughout an experiment

A hypothesis can put weight on several possible sources. Draw the detailed model once.
The answer to the next probe must average over the models using their weights *after*
the previous observations. Reusing the original weights would generally change the model.

## Main statements

* `mixture_likelihood` identifies the probability of each prescribed record.
* `mixture_run` equates sequential prediction with drawing the model once, for any plan.
* `mixture_error_floor` transfers the shared mass bound to adaptive experiments.
-/

@[expose] public section

namespace Ex.FreeWill.Evidence

open scoped ENNReal Classical

variable {H T O V : Type*} (prior : PMF H) (laws : H → Law T O)

/-- Average likelihood of the previous record. -/
noncomputable def marginal (h : Record T O) : ℝ≥0∞ :=
  ∑' i, prior i * likelihood (laws i) h

/-- Condition on the record via the experiment that confirms it.
The prior is an arbitrary fallback at a record with zero predictive probability. -/
noncomputable def weights (h : Record T O) : PMF H :=
  let predict := fun i => (confirm h).run (laws i) []
  if seen : true ∈ (prior.bind predict).support then posterior prior predict true seen else prior

/-- Next-observation predictions conditioned on every test and response in the record. -/
noncomputable def mixture : Law T O :=
  fun h t => (weights prior laws h).bind fun i => laws i h t

private theorem weighted (h : Record T O) (i : H) :
    marginal prior laws h * weights prior laws h i = prior i * likelihood (laws i) h := by
  let predict := fun i => (confirm h).run (laws i) []
  have prob : (prior.bind predict) true = marginal prior laws h := by
    simp only [predict, PMF.bind_apply, marginal, confirm_probability]
  by_cases pos : true ∈ (prior.bind predict).support
  · have eq : weights prior laws h = posterior prior predict true pos := dite_eq_left pos
    rw [eq, ← prob, mul_comm, ← confirm_probability]
    exact ENNReal.div_mul_cancel pos ((prior.bind predict).apply_ne_top true)
  · have zero : marginal prior laws h = 0 := prob.symm.trans ((PMF.apply_eq_zero_iff _ _).mpr pos)
    rw [zero, zero_mul]
    exact ((tsum_eq_zero_iff.mp zero) i).symm

/-- The probability of a record is the prior-weighted mean of its probabilities
under the detailed models. This also covers zero-probability branches. -/
theorem mixture_likelihood (h : Record T O) :
    likelihood (mixture prior laws) h = marginal prior laws h := by
  induction h with
  | nil => simp [likelihood, marginal]
  | cons e h ih =>
    rw [likelihood, ih, mixture, PMF.bind_apply, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [← mul_assoc, weighted, mul_assoc, likelihood]

private theorem joint (plan : Plan T O V) (v : V) (h : Record T O) :
    likelihood (mixture prior laws) h * plan.run (mixture prior laws) h v =
    ∑' i, prior i * (likelihood (laws i) h * plan.run (laws i) h v) := by
  induction plan generalizing h with
  | report result =>
    simp only [Plan.run, mixture_likelihood, marginal, ← mul_assoc, ENNReal.tsum_mul_right]
  | ask t next ih =>
    simp only [Plan.run, PMF.bind_apply, ← ENNReal.tsum_mul_left, ← mul_assoc]
    rw [tsum_comm (f := fun i o =>
      prior i * likelihood (laws i) h * laws i h t o * (next o).run (laws i) ((t, o) :: h) v)]
    refine tsum_congr fun o => ?_
    simpa only [likelihood, ← mul_assoc] using ih o ((t, o) :: h)

/-- The full experiment, including adaptive stopping, gives exactly the distribution
obtained by sampling the underlying model once and using it throughout. -/
theorem mixture_run (plan : Plan T O V) :
    plan.run (mixture prior laws) [] = prior.bind fun i => plan.run (laws i) [] := by
  refine PMF.ext fun v => ?_
  simpa only [likelihood, one_mul, PMF.bind_apply] using joint prior laws plan v []

/-- A common hidden mechanism limits every plan, regardless of how many
observations it can take before reporting. -/
theorem mixture_error_floor (other : PMF H) (plan : Plan T O Bool) :
    overlap prior other ≤ plan.run (mixture prior laws) [] true +
      plan.run (mixture other laws) [] false := by
  rw [mixture_run, mixture_run]
  exact overlap_le_errors _ _ (fun i => plan.run (laws i) [])

/--
info: 'Ex.FreeWill.Evidence.mixture_likelihood' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixture_likelihood

/--
info: 'Ex.FreeWill.Evidence.mixture_run' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixture_run

/--
info: 'Ex.FreeWill.Evidence.mixture_error_floor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixture_error_floor

end Ex.FreeWill.Evidence
