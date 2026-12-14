module

public import Ex.FreeWill.Evidence.Memory
public import Ex.FreeWill.Evidence.Mixture
import Mathlib.Analysis.MeanInequalities

/-!
# An exact frequency match in a record of independent answers

Compare a fixed binary rate with a family of rival rates, each held constant
for the whole experiment. Suppose both answers have positive reference probability.
The observed proportions agree **exactly** with the reference.

## Main statements

* `exact_record_max` gives strictly higher likelihood to this entire record under
  the reference than under any different fixed rate.
* `exact_record_mixture_iff` characterizes the improvement over a mixture.
  Some different rate must have positive prior mass within the rival.

The proof applies weighted arithmetic and geometric means to likelihood ratios.
It works even for a rate fitted to the data. To interpret that improvement as
predictive evidence, the rate must have independent justification.
A report of approximate agreement discards information.
-/

@[expose] public section

namespace Ex.FreeWill.Coincidence

open Evidence
open scoped ENNReal

/-- The predicted proportions equal the observed ones, with a nonempty record. -/
def ExactMatch (p : PMF Bool) (h : Record Unit Bool) : Prop :=
  h.length ≠ 0 ∧ ∀ b, (p b).toReal * h.length = h.count ((), b)

/-- The likelihood depends on the two counts, even when the order was recorded. -/
theorem record_prob (p : PMF Bool) (h : Record Unit Bool) :
    likelihood (fresh p) h = p true ^ h.count ((), true) * p false ^ h.count ((), false) := by
  induction h with
  | nil => simp [likelihood]
  | cons e h ih =>
    rcases e with ⟨_, _ | _⟩ <;>
      simp [likelihood, ih, fresh, pow_succ, mul_assoc, mul_comm, mul_left_comm]

private theorem total (p : PMF Bool) : (p true).toReal + (p false).toReal = 1 := by
  rw [← ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _)]
  have one : p true + p false = 1 := by
    simpa only [tsum_fintype, Fintype.sum_bool] using p.tsum_coe
  rw [one, ENNReal.toReal_one]

variable {p : PMF Bool} {h : Record Unit Bool}
  (full : ∀ b, 0 < (p b).toReal) (fit : ExactMatch p h)

include full fit

/-- Any different fixed bias gives the observed ordered record lower probability.
Each draw is independent given the bias. -/
theorem exact_record_max (q : PMF Bool) (diff : q ≠ p) :
    likelihood (fresh q) h < likelihood (fresh p) h := by
  let ratio := fun b => (q b).toReal / (p b).toReal
  have pos (b) : 0 ≤ ratio b := div_nonneg ENNReal.toReal_nonneg (full b).le
  have part (b) : (p b).toReal * ratio b = (q b).toReal := mul_div_cancel₀ _ (full b).ne'
  have avg : (p true).toReal * ratio true + (p false).toReal * ratio false = 1 := by
    rw [part, part, total]
  have varies : ratio true ≠ ratio false := by
    intro same
    rw [same, ← add_mul, total, one_mul] at avg
    apply diff
    refine PMF.ext fun b => ?_
    have unit : ratio b = 1 := by cases b <;> simp [same, avg]
    have eq := part b
    rw [unit, mul_one] at eq
    exact (ENNReal.toReal_eq_toReal_iff' (q.apply_ne_top b) (p.apply_ne_top b)).mp eq.symm
  have gm := (Real.geom_mean_lt_arith_mean2_weighted_iff_of_pos
    (full true) (full false) (pos true) (pos false) (total p)).mpr varies
  rw [avg] at gm
  have raised := pow_lt_one₀ (mul_nonneg (Real.rpow_nonneg (pos true) _)
    (Real.rpow_nonneg (pos false) _)) gm fit.1
  rw [mul_pow, ← Real.rpow_mul_natCast (pos true), ← Real.rpow_mul_natCast (pos false),
    fit.2, fit.2, Real.rpow_natCast, Real.rpow_natCast] at raised
  rw [← ENNReal.toReal_lt_toReal (likelihood_ne_top _ _) (likelihood_ne_top _ _),
    record_prob, record_prob, ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp only [ENNReal.toReal_pow]
  simp only [ratio, div_pow, ← mul_div_mul_comm] at raised
  exact (div_lt_one (mul_pos (pow_pos (full true) _) (pow_pos (full false) _))).mp raised

/-- The mechanism is drawn once before the experiment. A component giving an
exact match need not prevent the record from favoring the reference. -/
theorem exact_record_mixture_iff {H : Type*} (weights : PMF H) (rival : H → PMF Bool) :
    likelihood (mixture weights (fresh ∘ rival)) h < likelihood (fresh p) h ↔
      ∃ i ∈ weights.support, rival i ≠ p := by
  rw [mixture_likelihood]
  have totalWeight : (∑' i, weights i * likelihood (fresh p) h) = likelihood (fresh p) h := by
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  constructor
  · contrapose!
    intro same
    apply le_of_eq
    refine totalWeight.symm.trans (tsum_congr fun i => ?_)
    by_cases pos : i ∈ weights.support
    · simp [same i pos]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr pos]
  · rintro ⟨i, hi, diff⟩
    refine lt_of_lt_of_eq ?_ totalWeight
    have finite : marginal weights (fresh ∘ rival) h ≠ ∞ := by
      rw [← mixture_likelihood]
      exact likelihood_ne_top _ _
    refine ENNReal.tsum_lt_tsum finite (fun j => ?_) (i := i) ?_
    · by_cases same : rival j = p
      · simp [same]
      · exact mul_le_mul_right (exact_record_max full fit _ same).le _
    · exact (ENNReal.mul_lt_mul_iff_right hi (weights.apply_ne_top i)).mpr
        (exact_record_max full fit _ diff)

/--
info: 'Ex.FreeWill.Coincidence.exact_record_max' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_record_max

/--
info: 'Ex.FreeWill.Coincidence.exact_record_mixture_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_record_mixture_iff

end Ex.FreeWill.Coincidence
