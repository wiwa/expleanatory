module

public import Ex.FreeWill.Agency.Timing.Conflict
public import Ex.FreeWill.Evidence.Repetition
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A statistical test against every fixed readiness distribution

In each of three conditions take n independent observations of whether the
decision takes at least one tick. Use one underlying law of readiness times.
No independence between the three batches is needed. Before collecting data,
specify the event of at most 25 percent late decisions normally and at least
75 percent late decisions after either single delay.

## Main statements

* `batches_exist` realizes the assumptions by independent batches.
* `conflict_bound` bounds the chance of this event under every law in the family.
* `below_one_in_a_trillion` gives a numerical bound at 2016 trials per condition.

This tests the entire set of assumptions together. It makes no assertion about
actual decisions, measurement accuracy or posterior odds on original agency.
-/

@[expose] public section

namespace Ex.FreeWill.Agency.Timing

open MeasureTheory Evidence

/-- First the baseline, then a delay of the second consideration, then of the first. -/
abbrev Batches (n : ℕ) := (Fin n → Bool) × (Fin n → Bool) × (Fin n → Bool)

variable {n : ℕ}

/-- Each batch has its own independent trials under the specified treatment. -/
def Samples (p : PMF Times) (μ : Measure (Batches n)) : Prop :=
  μ.fst = repeats (p.map (late (0, 0) 1)) n ∧
  μ.snd.fst = repeats (p.map (late (0, 1) 1)) n ∧
  μ.snd.snd = repeats (p.map (late (1, 0) 1)) n

/-- Sampling with all trials independent is one admissible design. -/
theorem batches_exist (p : PMF Times) (n : ℕ) :
    ∃ μ : Measure (Batches n), IsProbabilityMeasure μ ∧ Samples p μ := by
  let draw := fun d => repeats (p.map (late d 1)) n
  refine ⟨(draw (0, 0)).prod ((draw (0, 1)).prod (draw (1, 0))), inferInstance, ?_⟩
  simp [Samples, draw]

/-- All three thresholds must be met at once. -/
def conflict (n : ℕ) : Set (Batches n) :=
  {x | count x.1 ≤ n / 4 ∧ 3 * (n : ℝ) / 4 ≤ count x.2.1 ∧ 3 * (n : ℝ) / 4 ≤ count x.2.2}

private theorem high_tail (p : PMF Bool) (hn : 0 < n) (small : rate p ≤ 2 / 3) :
    (repeats p n).real {x | 3 * (n : ℝ) / 4 ≤ count x} ≤ Real.exp (-(n : ℝ) / 72) := by
  have tail := (count_tails p hn (by norm_num : (0 : ℝ) ≤ 1 / 12)).1
  rw [show -2 * (n : ℝ) * (1 / 12) ^ 2 = -(n : ℝ) / 72 by ring] at tail
  refine le_trans (measureReal_mono ?_) tail
  intro x hx
  change 3 * (n : ℝ) / 4 ≤ count x at hx
  change (n : ℝ) * (1 / 12) ≤ count x - n * rate p
  linarith [mul_le_mul_of_nonneg_left small (Nat.cast_nonneg n)]

/-- Whatever the latent law, at least one specified deviation must occur.
Choose the relevant tail from the law before bounding the probability of the joint event. -/
theorem conflict_bound {p : PMF Times} {μ : Measure (Batches n)} [IsProbabilityMeasure μ]
    (samples : Samples p μ) (hn : 0 < n) :
    μ.real (conflict n) ≤ Real.exp (-(n : ℝ) / 72) := by
  obtain ⟨base, left, right⟩ := samples
  let high := {x : Fin n → Bool | 3 * (n : ℝ) / 4 ≤ count x}
  rcases one_must_miss p with large | small | small
  · let law := p.map (late (0, 0) 1)
    have large' : 1 / 3 ≤ rate law := large
    have tail := (count_tails law hn (by norm_num : (0 : ℝ) ≤ 1 / 12)).2
    rw [show -2 * (n : ℝ) * (1 / 12) ^ 2 = -(n : ℝ) / 72 by ring] at tail
    unfold law at tail
    rw [← base, measureReal_def, Measure.fst_apply MeasurableSet.of_discrete,
      ← measureReal_def] at tail
    refine le_trans (measureReal_mono ?_) tail
    intro x hx
    change (n : ℝ) * (1 / 12) ≤ -(count x.1 - n * rate law)
    linarith [hx.1, mul_le_mul_of_nonneg_left large' (Nat.cast_nonneg n)]
  · have bound : μ.snd.fst.real high ≤ _ := left.symm ▸ high_tail (p.map (late (0, 1) 1)) hn small
    rw [measureReal_def, Measure.fst_apply MeasurableSet.of_discrete,
      Measure.snd_apply MeasurableSet.of_discrete, ← measureReal_def] at bound
    exact (measureReal_mono (fun _ h => h.2.1 : conflict n ⊆ _)).trans bound
  · have bound : μ.snd.snd.real high ≤ _ := right.symm ▸ high_tail (p.map (late (1, 0) 1)) hn small
    rw [measureReal_def, Measure.snd_apply MeasurableSet.of_discrete,
      Measure.snd_apply MeasurableSet.of_discrete, ← measureReal_def] at bound
    exact (measureReal_mono (fun _ h => h.2.2 : conflict n ⊆ _)).trans bound

/-- This is a probability under each specified model. No trial results are assumed. -/
theorem below_one_in_a_trillion {p : PMF Times} {μ : Measure (Batches 2016)}
    [IsProbabilityMeasure μ] (samples : Samples p μ) :
    μ.real (conflict 2016) < 1 / 10 ^ 12 := by
  apply (conflict_bound samples (by decide)).trans_lt
  rw [show -((2016 : ℕ) : ℝ) / 72 = -((28 : ℕ) * (1 : ℝ)) by norm_num, Real.exp_neg,
    Real.exp_nat_mul, ← one_div]
  apply one_div_lt_one_div_of_lt (by norm_num)
  have e : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  exact (show (10 : ℝ) ^ 12 < 2.7 ^ 28 by norm_num).trans
    (pow_lt_pow_left₀ e (by norm_num) (by decide))

/--
info: 'Ex.FreeWill.Agency.Timing.batches_exist' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms batches_exist

/--
info: 'Ex.FreeWill.Agency.Timing.conflict_bound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms conflict_bound

/--
info: 'Ex.FreeWill.Agency.Timing.below_one_in_a_trillion' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms below_one_in_a_trillion

end Ex.FreeWill.Agency.Timing
