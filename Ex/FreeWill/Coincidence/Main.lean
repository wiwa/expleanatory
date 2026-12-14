module

public import Ex.FreeWill.Coincidence.Counts

/-!
# When is a statistical match evidence against a rival?

The reference predicts a binary rate. The rival gives advance weights to possible
mechanisms, each with its own binary rate. A mechanism is drawn once and the trials
are independent conditional on that draw. The evidence considered here is one bit,
whether the observed frequency matches the reference within a fixed tolerance.

## Main statements

* `mixture_bound` bounds the rival's match probability by its prior weight on nearby
  rates plus a sampling error. It allows arbitrarily many discrete mechanisms.
* `match_favors_reference` gives a sufficient condition for a match to move the odds
  toward the reference. It does not require an unbiased rival.
* `matching_rates` tests the other extreme. When every mechanism shares the same
  binary law, the match has identical probability under both hypotheses.

These are conditional tests of a statistical argument. Separate evidence is needed for
the reference prediction, the competing weights and the sampling assumptions.
-/

@[expose] public section

namespace Ex.FreeWill.Coincidence

open Evidence
open scoped ENNReal

variable {H : Type*} {n : ℕ} {δ g : ℝ} (p : PMF Bool) (weights : PMF H) (rival : H → PMF Bool)

/-- Prior probability that the rival's rate lies within the expanded band.
The weight is fixed before the frequency is observed. -/
noncomputable def nearby (radius : ℝ) : ℝ :=
  (weights.toOuterMeasure {i | |rate (rival i) - rate p| < radius}).toReal

/-- Select one hypothesis within the rival family, then collect all n observations
under it. The output records whether the frequency is in the band around p. -/
noncomputable def alternative (n : ℕ) (δ : ℝ) : PMF Bool :=
  weights.bind fun i => agreement n (rate p) δ (rival i)

/-- A match can come either from the nearby mechanisms or from a fluctuation
under a more distant one. This union bound deliberately charges all nearby mass. -/
theorem mixture_bound (hn : 0 < n) (hg : 0 ≤ g) (δ : ℝ) :
    rate (alternative p weights rival n δ) ≤ nearby p weights rival (δ + g) + tail n g := by
  let close := {i | |rate (rival i) - rate p| < δ + g}
  let error := ENNReal.ofReal (tail n g)
  have small : 0 ≤ tail n g := (Real.exp_pos _).le
  have bound : alternative p weights rival n δ true ≤ weights.toOuterMeasure close + error := by
    have total : ∑' i, weights i * error = error := by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    rw [alternative, PMF.bind_apply, PMF.toOuterMeasure_apply, ← total, ← tsum_add]
    refine tsum_le_tsum fun i => ?_
    by_cases near : i ∈ close
    · rw [Set.indicator_of_mem near]
      exact le_add_right (mul_le_of_le_one_right' (PMF.coe_le_one _ _))
    · rw [Set.indicator_of_notMem near, zero_add]
      have low := match_unlikely (rival i) (rate p) hn hg (le_of_not_gt near)
      exact mul_le_mul_right ((ENNReal.le_ofReal_iff_toReal_le
        (PMF.apply_ne_top _ _) small).mpr low) _
  have finite : weights.toOuterMeasure close ≠ ∞ := by
    rw [PMF.toOuterMeasure_apply]
    exact weights.tsum_coe_indicator_ne_top _
  have finiteError : error ≠ ∞ := ENNReal.ofReal_ne_top
  have realBound := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨finite, finiteError⟩) bound
  rw [ENNReal.toReal_add finite finiteError, show error.toReal = tail n g from
    ENNReal.toReal_ofReal small] at realBound
  exact realBound

/-- The match is strictly likelier under the reference when the rival places little
enough weight near the target. See `Evidence.relative_gain_iff` for the odds comparison. -/
theorem match_favors_reference (hn : 0 < n) (hd : 0 ≤ δ) (hg : 0 ≤ g)
    (separated : nearby p weights rival (δ + g) + tail n g < 1 - 2 * tail n δ) :
    alternative p weights rival n δ true < agreement n (rate p) δ p true := by
  rw [← ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  exact ((mixture_bound p weights rival hn hg δ).trans_lt separated).trans_le
    (match_likely p hn hd)

/-- If all mechanisms predict the reference law, the entire distribution of the
match report is the same. This imposes no uniformity across the two decisions. -/
theorem matching_rates (same : ∀ i, rival i = p) (n : ℕ) (δ : ℝ) :
    alternative p weights rival n δ = agreement n (rate p) δ p := by
  simp only [alternative, same, PMF.bind_const]

/--
info: 'Ex.FreeWill.Coincidence.mixture_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixture_bound

/--
info: 'Ex.FreeWill.Coincidence.match_favors_reference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms match_favors_reference

/--
info: 'Ex.FreeWill.Coincidence.matching_rates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matching_rates

end Ex.FreeWill.Coincidence
