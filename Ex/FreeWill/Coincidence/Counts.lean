module

public import Ex.FreeWill.Evidence.Repetition
import Mathlib.Tactic.Linarith

/-!
# How often would a proposed rate be matched?

Before observing n independent binary answers, specify a target probability and a
tolerance. Report whether the fraction of yes answers is within that tolerance.
These bounds concern the coarsened report alone. Independence and a common rate
within each hypothesis are substantive assumptions.

## Main statements

* `match_likely` bounds the probability of a match from below at the predicted rate.
* `match_unlikely` bounds it from above at a rate beyond the stated margin.
-/

@[expose] public section

namespace Ex.FreeWill.Coincidence

open Evidence MeasureTheory

/-- A tolerance δ around a target c expressed as a condition on the count. -/
noncomputable def band (n : ℕ) (c δ : ℝ) : Set (Fin n → Bool) :=
  {x | |count x - n * c| ≤ n * δ}

/-- The distribution of a single bit reporting whether the count was in range.
All n draws are independent given p. -/
noncomputable def agreement (n : ℕ) (c δ : ℝ) (p : PMF Bool) : PMF Bool :=
  PMF.ofFintype (fun b => if b then repeats p n (band n c δ) else repeats p n (band n c δ)ᶜ)
    (by
      rw [Fintype.sum_bool, ite_eq_left rfl, ite_eq_right (by decide),
        measure_add_measure_compl (band n c δ).toFinite.measurableSet, measure_univ])

/-- Hoeffding bound on one tail, for a gap of g in the proportion of yes answers. -/
noncomputable def tail (n : ℕ) (g : ℝ) : ℝ := Real.exp (-2 * n * g ^ 2)

variable {n : ℕ} {δ g : ℝ}

/-- When the target probability is correct, a miss requires a deviation in one of
two tails. This is a bound on an interval of frequencies, not one exact count. -/
theorem match_likely (p : PMF Bool) (hn : 0 < n) (hd : 0 ≤ δ) :
    1 - 2 * tail n δ ≤ rate (agreement n (rate p) δ p) := by
  let s := band n (rate p) δ
  let upper := {x : Fin n → Bool | n * δ ≤ count x - n * rate p}
  let lower := {x : Fin n → Bool | n * δ ≤ -(count x - n * rate p)}
  have missed : sᶜ ⊆ upper ∪ lower := by
    intro x h
    have large : n * δ < |count x - n * rate p| := lt_of_not_ge h
    exact le_abs.mp large.le
  have total := measureReal_add_measureReal_compl (μ := repeats p n) s.toFinite.measurableSet
  rw [probReal_univ] at total
  have missBound : (repeats p n).real sᶜ ≤ tail n δ + tail n δ :=
    (measureReal_mono missed).trans ((measureReal_union_le _ _).trans
      (add_le_add (count_tails p hn hd).1 (count_tails p hn hd).2))
  change _ ≤ (repeats p n).real s
  linarith

/-- A rate at least g beyond either end of the band must overcome a one-sided
deviation of at least g to land inside it. -/
theorem match_unlikely (q : PMF Bool) (c : ℝ) (hn : 0 < n) (hg : 0 ≤ g)
    (far : δ + g ≤ |rate q - c|) :
    rate (agreement n c δ q) ≤ tail n g := by
  change (repeats q n).real (band n c δ) ≤ _
  have nonneg : 0 ≤ (n : ℝ) := by positivity
  rcases le_abs.mp far with high | low
  · refine le_trans (measureReal_mono ?_) (count_tails q hn hg).2
    intro x hx
    have h := (abs_le.mp (show |count x - n * c| ≤ n * δ from hx)).2
    change n * g ≤ -(count x - n * rate q)
    linarith [mul_le_mul_of_nonneg_left high nonneg]
  · refine le_trans (measureReal_mono ?_) (count_tails q hn hg).1
    intro x hx
    have h := (abs_le.mp (show |count x - n * c| ≤ n * δ from hx)).1
    change n * g ≤ count x - n * rate q
    linarith [mul_le_mul_of_nonneg_left low nonneg]

/--
info: 'Ex.FreeWill.Coincidence.match_likely' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms match_likely

/--
info: 'Ex.FreeWill.Coincidence.match_unlikely' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms match_unlikely

end Ex.FreeWill.Coincidence
