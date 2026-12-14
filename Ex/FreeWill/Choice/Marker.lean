module

public import Ex.FreeWill.Choice.Digits
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

import Mathlib.Tactic.NormNum

/-!
# A predictable observation in a transcendental sequence

The decimal expansion of the Liouville number for base 100 starts with 0, 2, 0, 1.
The digit 2 occurs only once. Reading backwards, seeing either 2 or 1 predicts 0 next.
At every positive record length some record with 1 as its most recent digit occurs
arbitrarily far from the end. Some records of the same length leave the next digit open.
The sequence is known to the observer. Its current position is hidden.

## Main statements

* `marked_decimal_value` identifies the explicit digit algorithm with Liouville's series.
* `transcendental_with_predictable_record` separates the individual and uniform claims.
* `predictable_at_unbounded_positions` keeps even the index ambiguous.
-/

namespace Ex.FreeWill.Choice.Reverse

open scoped Nat

/-- Zero-based positions of the nonzero decimal digits. The terms at 0! and 1! coincide. -/
@[expose] public def position (n : ℕ) : ℕ := 2 * (n + 1)! - 1

/-- A bounded search suffices since the `n`th listed position is at least `n`. -/
@[expose] public def markedDecimal (i : ℕ) : Fin 10 :=
  if i = 1 then 2 else if i ∈ (Finset.range (i + 1)).image position then 1 else 0

private theorem increasing : StrictMono position := by
  intro i j lt
  have h : (i + 1)! < (j + 1)! :=
    (Nat.factorial_lt (Nat.succ_pos i)).mpr (Nat.succ_lt_succ lt)
  unfold position
  omega

private theorem later (n : ℕ) : markedDecimal (position (n + 1)) = 1 := by
  have gt : 1 < position (n + 1) := increasing (Nat.succ_pos n)
  have bound : n + 1 < position (n + 1) + 1 := Nat.lt_succ_of_le (increasing.id_le _)
  exact (ite_eq_right gt.ne').trans (ite_eq_left (Finset.mem_image.mpr
    ⟨n + 1, Finset.mem_range.mpr bound, rfl⟩))

private theorem nonzero_position {i : ℕ} (nz : markedDecimal i ≠ 0) : i ∈ Set.range position := by
  by_contra outside
  have ne : i ≠ 1 := fun eq => outside ⟨0, eq.symm⟩
  have absent : i ∉ (Finset.range (i + 1)).image position := by
    intro member
    obtain ⟨n, _, eq⟩ := Finset.mem_image.mp member
    exact outside ⟨n, eq⟩
  exact nz (by simp [markedDecimal, ne, absent])

private theorem supported :
    Function.support (Real.ofDigitsTerm markedDecimal) ⊆ Set.range position := by
  intro i nz
  exact nonzero_position fun eq => nz (by simp [Real.ofDigitsTerm, eq])

private theorem preceding_zero {i : ℕ} (nz : markedDecimal (i + 1) ≠ 0) : markedDecimal i = 0 := by
  obtain ⟨n, hn⟩ := nonzero_position nz
  by_contra nonzero
  obtain ⟨m, hm⟩ := nonzero_position nonzero
  unfold position at hn hm
  have := Nat.factorial_pos (m + 1)
  omega

/-- The two initial hundredths give the only digit 2. Every later term occupies its
own decimal place since 100 to the power `n!` equals 10 to the power `2 * n!`. -/
public theorem marked_decimal_value : Real.ofDigits markedDecimal = liouvilleNumber 100 := by
  have series : Summable (fun n => Real.ofDigitsTerm markedDecimal (position n)) :=
    Real.summable_ofDigitsTerm.comp_injective increasing.injective
  rw [Real.ofDigits, ← increasing.injective.tsum_eq supported, series.tsum_eq_zero_add,
    ← LiouvilleNumber.partialSum_add_remainder (by norm_num : (1 : ℝ) < 100) 1]
  apply congrArg₂ (· + ·)
  · norm_num [Real.ofDigitsTerm, markedDecimal, position, LiouvilleNumber.partialSum,
      Finset.sum_range_succ]
  · unfold LiouvilleNumber.remainder
    apply tsum_congr
    intro n
    have index : position (n + 1) + 1 = 2 * (n + 2)! := by
      exact Nat.sub_add_cancel (Nat.mul_pos (by decide : 0 < 2) (Nat.factorial_pos (n + 2)))
    rw [Real.ofDigitsTerm, later, index, pow_mul]
    norm_num

/-- There is no fixed-length record that works everywhere. Yet a single recorded 2
forces the next decision at every index compatible with that observation. -/
public theorem transcendental_with_predictable_record :
    Transcendental ℤ (Real.ofDigits markedDecimal) ∧
      (∀ k, ∃ i j, window markedDecimal k i = window markedDecimal k j ∧
        markedDecimal i ≠ markedDecimal j) ∧
      window markedDecimal 1 0 0 = 2 ∧
      ∀ i, window markedDecimal 1 i 0 = 2 → markedDecimal i = 0 := by
  have value : Real.ofDigits markedDecimal = liouvilleNumber (↑(100 : ℕ)) := by
    simpa using marked_decimal_value
  refine ⟨value.symm ▸ transcendental_liouvilleNumber (by decide : 2 ≤ 100),
    ambiguous_of_irrational (by decide) markedDecimal ?_, rfl, ?_⟩
  · rw [value]
    exact (liouville_liouvilleNumber (by decide)).irrational
  · exact fun i observed => preceding_zero (observed.trans_ne (by decide))

private theorem gap (n : ℕ) : position n + n < position (n + 1) := by
  have large := Nat.self_le_factorial (n + 1)
  have grows : 2 * (n + 1)! ≤ (n + 1 + 1)! := by
    rw [Nat.factorial_succ (n + 1)]
    exact Nat.mul_le_mul_right _ (by omega)
  unfold position
  omega

/-- Reading a 1 forces 0 next. For any given number of earlier zeros, that same record
occurs arbitrarily far from index zero. Prediction need not reveal the hidden index. -/
public theorem predictable_at_unbounded_positions :
    (∀ i, markedDecimal (i + 1) = 1 → markedDecimal i = 0) ∧
      ∀ k bound : ℕ, ∃ i > bound, window markedDecimal (k + 1) i =
        (fun j => if j.val = 0 then 1 else 0) := by
  refine ⟨fun i one => preceding_zero (one.trans_ne one_ne_zero), ?_⟩
  intro k bound
  let n := k + bound + 1
  have far : n + 1 ≤ position (n + 1) := increasing.id_le _
  have step := gap (n + 1)
  refine ⟨position (n + 1) - 1, by omega, ?_⟩
  funext j
  rw [window, Nat.sub_add_cancel (by omega)]
  split
  · rename_i zero
    rw [zero, Nat.add_zero]
    exact later n
  · rename_i nz
    by_contra nonzero
    obtain ⟨m, atPosition⟩ := nonzero_position nonzero
    rcases le_or_gt m (n + 1) with before | after
    · have := increasing.monotone before
      omega
    · have := increasing.monotone (show n + 1 + 1 ≤ m from after)
      omega

/--
info: 'Ex.FreeWill.Choice.Reverse.marked_decimal_value' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms marked_decimal_value

/--
info: 'Ex.FreeWill.Choice.Reverse.transcendental_with_predictable_record' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms transcendental_with_predictable_record

/--
info: 'Ex.FreeWill.Choice.Reverse.predictable_at_unbounded_positions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms predictable_at_unbounded_positions

end Ex.FreeWill.Choice.Reverse
