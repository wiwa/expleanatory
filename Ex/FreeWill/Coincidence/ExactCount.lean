module

public import Ex.FreeWill.Coincidence.Exact
public import Ex.FreeWill.Coincidence.Binomial
public import Ex.FreeWill.Coincidence.Example

/-!
# Keeping the exact count suffices

In a record of independent binary draws at a fixed rate, each ordering with
the same count has the same probability. The number of those orderings is
independent of the model. It cancels even against a mixture of fixed rates.

## Main statements

* `exact_count_iff` transfers the comparison to the event of matching the count.
* `at_320` shows what learning exactly 320 yes answers in 1000 trials buys
  against the nearby rival and every other mixture of fixed binary rates.
-/

namespace Ex.FreeWill.Coincidence

open Evidence
open scoped ENNReal

private theorem complement (h : Record Unit Bool) :
    h.length - h.count ((), true) = h.count ((), false) := by
  have total : h.count ((), true) + h.count ((), false) = h.length := by
    induction h with
    | nil => rfl
    | cons e h ih =>
      rcases e with ⟨_, _ | _⟩ <;> simp <;> omega
  omega

private theorem factor {p : PMF Bool} {h : Record Unit Bool}
    (fit : ExactMatch p h) (q : PMF Bool) :
    agreement h.length (rate p) 0 q true =
      (h.length.choose (h.count ((), true)) : ℝ≥0∞) * likelihood (fresh q) h := by
  have yes := fit.2 true
  have accepted (k : ℕ) (_ : k ≤ h.length) :
      k ∈ ({h.count ((), true)} : Finset ℕ) ↔ |(k : ℝ) - h.length * rate p| ≤ h.length * 0 := by
    rw [mul_comm (h.length : ℝ), rate, yes]
    simp [sub_eq_zero]
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _)
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (likelihood_ne_top _ _))).mp ?_
  rw [← rate, band_probability _ _ _ _ _ accepted, Finset.sum_singleton, complement,
    record_prob, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_pow, mul_assoc]

/-- The exact count and the complete record have identical likelihood comparisons.
Zero tolerance is meaningful here because a record with the specified counts exists. -/
public theorem exact_count_iff {p : PMF Bool} {h : Record Unit Bool}
    (full : ∀ b, 0 < (p b).toReal) (fit : ExactMatch p h) {H : Type*}
    (weights : PMF H) (rival : H → PMF Bool) :
    alternative p weights rival h.length 0 true < agreement h.length (rate p) 0 p true ↔
      ∃ i ∈ weights.support, rival i ≠ p := by
  let size : ℝ≥0∞ := h.length.choose (h.count ((), true))
  have pos : size ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos List.count_le_length).ne'
  have finite : size ≠ ∞ := ENNReal.natCast_ne_top _
  have mixed : alternative p weights rival h.length 0 true =
      size * likelihood (mixture weights (fresh ∘ rival)) h := by
    rw [alternative, PMF.bind_apply, mixture_likelihood, marginal, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun i => by rw [factor fit, mul_left_comm]; rfl
  rw [mixed, factor fit, ENNReal.mul_lt_mul_iff_right pos finite,
    exact_record_mixture_iff full fit]

/-- Example with the same sample size and reference as the tolerance test. -/
public theorem at_320 {H : Type*} (weights : PMF H) (rival : H → PMF Bool) :
    alternative reference weights rival 1000 0 true <
      agreement 1000 (rate reference) 0 reference true ↔
      ∃ i ∈ weights.support, rival i ≠ reference := by
  let h := List.replicate 320 ((), true) ++ List.replicate 680 ((), false)
  have prob : ∀ b, (reference b).toReal = if b then 8 / 25 else 17 / 25 := by
    intro b
    change (ENNReal.ofReal (if b then 8 / 25 else 17 / 25)).toReal = _
    cases b <;> norm_num
  have full (b) : 0 < (reference b).toReal := by
    rw [prob]
    cases b <;> norm_num
  have fit : ExactMatch reference h := by
    refine ⟨by simp only [h, List.length_append, List.length_replicate]; decide, fun b => ?_⟩
    simp only [h, List.length_append, List.length_replicate, List.count_append,
      List.count_replicate, prob]
    cases b <;> norm_num
  simpa only [h, List.length_append, List.length_replicate] using
    exact_count_iff full fit weights rival

/--
info: 'Ex.FreeWill.Coincidence.exact_count_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_count_iff

/--
info: 'Ex.FreeWill.Coincidence.at_320' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms at_320

end Ex.FreeWill.Coincidence
