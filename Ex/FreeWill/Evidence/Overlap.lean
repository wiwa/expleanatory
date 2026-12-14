module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# A shared mechanism can limit every test

Two composite hypotheses assign different weights to the same menu of detailed models.
Choose a model once. A test, including all repetitions, has a single conditional
distribution of its final verdict under that model. Positive weight on a common
model puts a lower bound on the sum of both error probabilities.
The bound need not apply if the model is independently redrawn on every repetition.

## Main statements

* `overlap_le_errors` applies to every such binary test, including randomized reports.
* `overlap_attained` is the ideal case in which the chosen model is revealed.
-/

namespace Ex.FreeWill.Evidence

open scoped ENNReal Classical

variable {H : Type*}

/-- Total common probability mass, computed before the test. -/
@[expose] public noncomputable def overlap (p q : PMF H) : ℝ≥0∞ :=
  ∑' i, min (p i) (q i)

/-- Reporting true favors q. Even an arbitrarily detailed observation and an adaptive
strategy induce just one report distribution for each fixed common mechanism. -/
public theorem overlap_le_errors (p q : PMF H) (report : H → PMF Bool) :
    overlap p q ≤ (p.bind report) true + (q.bind report) false := by
  rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun i => ?_
  have total : report i true + report i false = 1 := by
    simpa only [tsum_fintype, Fintype.sum_bool] using (report i).tsum_coe
  calc
    min (p i) (q i) = min (p i) (q i) * (report i true + report i false) := by rw [total, mul_one]
    _ ≤ _ := by rw [mul_add]; gcongr; exacts [min_le_left _ _, min_le_right _ _]

/-- If the mechanism itself is revealed, favoring the hypothesis putting more mass
on it attains the bound. The comparison is allowed to break ties in favor of p. -/
public theorem overlap_attained (p q : PMF H) :
    let report := fun i => PMF.pure (decide (p i < q i))
    overlap p q = (p.bind report) true + (q.bind report) false := by
  intro report
  rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_congr fun i => ?_
  by_cases h : p i < q i
  · simp [report, h, min_eq_left h.le]
  · simp [report, h, min_eq_right (le_of_not_gt h)]

/--
info: 'Ex.FreeWill.Evidence.overlap_le_errors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms overlap_le_errors

/--
info: 'Ex.FreeWill.Evidence.overlap_attained' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms overlap_attained

end Ex.FreeWill.Evidence
