module

public import Ex.FreeWill.Coincidence.Example
public import Ex.FreeWill.Coincidence.Binomial
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# The same approximate match can favor a nearby rival

Keep the 32 percent reference and the same report of 270 to 370 yes answers
in 1000 independent trials. Change the rival to a single rate of 31.95 percent.
Both rates use denominator 2000, so the two probabilities can be compared exactly
by their integer numerators.

## Main statements

* `nearby_wins` proves the report favors the nearby rival.
  This does not contradict `exact_record_max`, which retains the full record
  and requires the observed fraction to equal the predicted one.
-/

namespace Ex.FreeWill.Coincidence

open Evidence
open scoped ENNReal

/-- A fixed rival rate 0.05 percentage points below the reference. -/
@[expose] public noncomputable def closeRival : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then 639 / 2000 else 1361 / 2000)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

private def bins := (Finset.range 101).image (270 + ·)

private theorem in_bins (k : ℕ) :
    k ∈ bins ↔ |(k : ℝ) - 1000 * (8 / 25)| ≤ 1000 * (1 / 20) := by
  have interval : k ∈ bins ↔ 270 ≤ k ∧ k ≤ 370 := by
    simp only [bins, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨i, hi, eq⟩
      omega
    · rintro ⟨lo, hi⟩
      exact ⟨k - 270, by omega, by omega⟩
  rw [interval, abs_le]
  constructor
  · rintro ⟨lo, hi⟩
    have a : (270 : ℝ) ≤ k := by exact_mod_cast lo
    have b : (k : ℝ) ≤ 370 := by exact_mod_cast hi
    constructor <;> linarith
  · rintro ⟨lo, hi⟩
    have a : (270 : ℝ) ≤ k := by linarith
    have b : (k : ℝ) ≤ 370 := by linarith
    exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩

/-- Numerator over the common denominator 2000^1000. Use factorials to avoid
evaluating the recursive definition of the binomial coefficient. -/
private def numerator (a : ℕ) :=
  ((List.range 101).map fun i =>
    (1000).factorial / ((270 + i).factorial * (1000 - (270 + i)).factorial) *
    a ^ (270 + i) * (2000 - a) ^ (1000 - (270 + i))).sum

private theorem scale (p : PMF Bool) (a : ℕ)
    (yes : (p true).toReal = a / 2000) (no : (p false).toReal = (↑(2000 - a : ℕ) : ℝ) / 2000) :
    rate (agreement 1000 (rate reference) (1 / 20) p) =
      (numerator a : ℝ) / 2000 ^ 1000 := by
  rw [rate_reference, band_probability _ _ _ _ bins (by
    intro k _
    simpa only [Nat.cast_ofNat] using in_bins k), bins,
    Finset.sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]
  unfold numerator
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have le : 270 + i ≤ 1000 := by
    rw [Finset.mem_range] at hi
    omega
  rw [Nat.choose_eq_factorial_div_factorial le, yes, no, div_pow, div_pow,
    mul_assoc, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le le, ← mul_div_assoc]
  simp only [Nat.cast_mul, Nat.cast_pow, mul_assoc]

/-- Learning only that the count matched favors 31.95 percent over 32 percent.
The direction is certified by a kernel reduction of the exact integer comparison. -/
public theorem nearby_wins :
    rate closeRival = 639 / 2000 ∧
    prediction false true < agreement 1000 (rate reference) (1 / 20) closeRival true := by
  have ref := scale reference 640 (by rw [← rate, rate_reference]; norm_num) (by
    change (ENNReal.ofReal (17 / 25)).toReal = _
    norm_num)
  have pos : rate closeRival = 639 / 2000 := by
    change (ENNReal.ofReal (639 / 2000)).toReal = _
    norm_num
  have rival := scale closeRival 639 (by rw [← rate, pos]; norm_num) (by
    change (ENNReal.ofReal (1361 / 2000)).toReal = _
    norm_num)
  refine ⟨pos, ?_⟩
  rw [← ENNReal.toReal_lt_toReal (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  change rate (agreement 1000 (rate reference) (1 / 20) reference) <
    rate (agreement 1000 (rate reference) (1 / 20) closeRival)
  rw [ref, rival]
  apply div_lt_div_of_pos_right _ (by positivity)
  exact Nat.cast_lt.mpr (by decide +kernel : numerator 640 < numerator 639)

/--
info: 'Ex.FreeWill.Coincidence.nearby_wins' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms nearby_wins

end Ex.FreeWill.Coincidence
