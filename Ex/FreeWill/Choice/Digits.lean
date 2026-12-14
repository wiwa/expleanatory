module

public import Ex.FreeWill.Choice.Reverse
public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Data.Fintype.Order

/-!
# Finite observations of an irrational selector

Read a base-`b` fractional expansion in reverse order at an unknown natural index.
If its value is irrational, any fixed observation length leaves at least one ambiguous
record. This is an existential conclusion about records. It does not assign probabilities
to offsets or guarantee that a particular observer faces ambiguity.

## Main statements

* `ambiguous_of_irrational` gives two indistinguishable indices with different next digits.
* `infinite_record_injective` shows that the idealized entire tail determines the offset.
* `identify_positions_iff_finite` changes the observer's information by specifying a set
  of candidate indices. A finite such set can always be distinguished with enough observations.
-/

namespace Ex.FreeWill.Choice.Reverse

open Function

private theorem periodic_rational {b p : ℕ} (base : 1 < b) (positive : 0 < p)
    (digits : ℕ → Fin b) (periodic : Periodic digits p) : ¬ Irrational (Real.ofDigits digits) := by
  intro irrational
  -- The tail is a scaled copy of the entire expansion.
  have split := Real.ofDigits_eq_sum_add_ofDigits digits p
  rw [show (fun i => digits (i + p)) = digits from funext periodic] at split
  have small : ((b : ℝ) ^ p)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by exact_mod_cast base) positive.ne')
  let block := ∑ i ∈ Finset.range p, (digits i).val * ((b : ℚ) ^ (i + 1))⁻¹
  apply irrational.ne_rat (block / (1 - ((b : ℚ) ^ p)⁻¹))
  unfold block
  push_cast
  apply (eq_div_iff (sub_pos.mpr small).ne').mpr
  rw [mul_sub, mul_one, mul_comm _ ((b : ℝ) ^ p)⁻¹]
  exact sub_eq_of_eq_add split

/-- Even knowing the irrational expansion and the last `k` decisions fails to settle the
next decision uniformly across all offsets. Each individual index has a fixed answer. -/
public theorem ambiguous_of_irrational {b : ℕ} (base : 1 < b) (digits : ℕ → Fin b)
    (irrational : Irrational (Real.ofDigits digits)) (k : ℕ) :
    ∃ i j, window digits k i = window digits k j ∧ digits i ≠ digits j := by
  by_contra none
  have enough : FactorsThrough digits (window digits k) :=
    fun i j same => by_contra fun different => none ⟨i, j, same, different⟩
  let _ : Nonempty (Fin b) := ⟨digits 0⟩
  obtain ⟨forecast, spec⟩ := (factorsThrough_iff digits).mp enough
  have perfect : Forecastable digits :=
    ⟨k, forecast, fun i _ h => Eq.trans h (congrFun spec i)⟩
  obtain ⟨p, positive, periodic⟩ := (forecast_iff_periodic digits).mp perfect
  exact periodic_rational base positive digits periodic irrational

private theorem tails_differ {b : ℕ} (base : 1 < b) (digits : ℕ → Fin b)
    (irrational : Irrational (Real.ofDigits digits)) {i j : ℕ} (lt : i < j) :
    ∃ n, digits (i + 1 + n) ≠ digits (j + 1 + n) := by
  -- Equal tails would give a periodic expansion after a finite prefix.
  by_contra none
  let tail := fun n => digits (n + (i + 1))
  have period : Periodic tail (j - i) := by
    intro n
    have eq : digits (i + 1 + n) = digits (j + 1 + n) :=
      by_contra fun different => none ⟨n, different⟩
    unfold tail
    rw [show n + (j - i) + (i + 1) = j + 1 + n by omega, ← eq, Nat.add_comm n (i + 1)]
  apply periodic_rational base (Nat.sub_pos_of_lt lt) tail period
  rintro ⟨q, hq⟩
  let block := ∑ k ∈ Finset.range (i + 1), (digits k).val * ((b : ℚ) ^ (k + 1))⁻¹
  apply irrational.ne_rat (block + ((b : ℚ) ^ (i + 1))⁻¹ * q)
  rw [Real.ofDigits_eq_sum_add_ofDigits digits (i + 1)]
  unfold block
  push_cast
  rw [hq]
  rfl

/-- Knowing the sequence and the entire tail after the target position identifies the
position. A finite starting offset in a physical model cannot supply this infinite record. -/
public theorem infinite_record_injective {b : ℕ} (base : 1 < b) (digits : ℕ → Fin b)
    (irrational : Irrational (Real.ofDigits digits)) :
    Injective (fun i n : ℕ => digits (i + 1 + n)) := by
  intro i j same
  rcases lt_trichotomy i j with lt | eq | gt
  · obtain ⟨n, different⟩ := tails_differ base digits irrational lt
    exact (different (congrFun same n)).elim
  · exact eq
  · obtain ⟨n, different⟩ := tails_differ base digits irrational gt
    exact (different (congrFun same.symm n)).elim

/-- A single finite record length identifies the position among the given candidates
exactly when there are finitely many candidates. This assumes the required record exists.
Predicting only the next digit can require less information than identifying the position. -/
public theorem identify_positions_iff_finite {b : ℕ} (base : 1 < b) (digits : ℕ → Fin b)
    (irrational : Irrational (Real.ofDigits digits)) (candidates : Set ℕ) :
    (∃ k, Set.InjOn (window digits k) candidates) ↔ candidates.Finite := by
  constructor
  · rintro ⟨_, identifies⟩
    exact Set.Finite.of_injOn (fun _ _ => Set.mem_univ _) identifies Set.finite_univ
  · intro finite
    let _ := finite.fintype
    have separate (pair : candidates × candidates) :
        ∃ n, digits (pair.1.val + 1 + n) = digits (pair.2.val + 1 + n) →
          pair.1.val = pair.2.val := by
      by_cases same : pair.1.val = pair.2.val
      · exact ⟨0, fun _ => same⟩
      · obtain ⟨n, different⟩ :=
          Function.ne_iff.mp ((infinite_record_injective base digits irrational).ne same)
        exact ⟨n, fun eq => (different eq).elim⟩
    obtain ⟨index, identifies⟩ := Classical.axiomOfChoice separate
    obtain ⟨bound, large⟩ := Finite.bddAbove_range index
    refine ⟨bound + 1, fun i hi j hj same => ?_⟩
    let pair : candidates × candidates := (⟨i, hi⟩, ⟨j, hj⟩)
    have fits : index pair < bound + 1 := Nat.lt_succ_of_le (large (Set.mem_range_self _))
    exact identifies pair (congrFun same ⟨_, fits⟩)

/--
info: 'Ex.FreeWill.Choice.Reverse.ambiguous_of_irrational' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ambiguous_of_irrational

/--
info: 'Ex.FreeWill.Choice.Reverse.infinite_record_injective' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms infinite_record_injective

/--
info: 'Ex.FreeWill.Choice.Reverse.identify_positions_iff_finite' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms identify_positions_iff_finite

end Ex.FreeWill.Choice.Reverse
