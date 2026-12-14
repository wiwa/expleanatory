/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Codex (AI) adapted the dot product identity from Blore's Peres33.lean
at commit a9f552a11188809b15ba14ef2db5a2a8ecd3c83b and added the setting geometry.
-/
module

public import Ex.FreeWillTheorem.Settings
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.LinearCombination

/-!
# Orthogonal settings in real space

Interpret the certificate coordinates in the real numbers. Complete a pair
by its cross product. A triple of nonzero orthogonal vectors gives the
measurement axes, which depend on direction and can be normalized.
The real dot product proof adapts Blore's
[`inner_vec`](https://github.com/zblore/kochen-specker-lean/blob/a9f552a11188809b15ba14ef2db5a2a8ecd3c83b/KochenSpecker/Peres33.lean#L229).

## Main statements

* `setting_geometry` verifies nonzero orthogonal directions for all 40 settings.
* `matched_direction` verifies that a matching slot really represents Bob's ray.
-/

@[expose] public section

namespace Ex.FreeWillTheorem.Peres

open scoped Matrix

/-- Interpret an indexed direction as a real vector. -/
noncomputable def realVector (n : ℕ) : Fin 3 → ℝ :=
  fun i => (ray n i).1 + (ray n i).2 * Real.sqrt 2

/-- The real dot product evaluates the exact integer pair computed in the certificate data. -/
theorem dot_realVector (m n : ℕ) :
    realVector m ⬝ᵥ realVector n =
      (ipZ (ray m) (ray n)).1 + (ipZ (ray m) (ray n)).2 * Real.sqrt 2 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  simp only [dotProduct, Fin.sum_univ_three, realVector, ipZ]
  push_cast
  linear_combination
    (((ray m 0).2 : ℝ) * (ray n 0).2 + ((ray m 1).2 : ℝ) * (ray n 1).2 +
      ((ray m 2).2 : ℝ) * (ray n 2).2) * hs

private theorem dot_orthogonal {m n : ℕ} (h : ipZ (ray m) (ray n) = (0, 0)) :
    realVector m ⬝ᵥ realVector n = 0 := by simp [dot_realVector, h]

private theorem dot_positive {n : ℕ} (hn : n < 33) :
    0 < realVector n ⬝ᵥ realVector n := by
  rw [dot_realVector, (self_pos n hn).1]
  simpa using (show 0 < ((ipZ (ray n) (ray n)).1 : ℝ) by exact_mod_cast (self_pos n hn).2)

/-- Represent each original slot by its given ray, and a completion slot by
the cross product of that pair. -/
noncomputable def axes (ctx : Context) : Fin 3 → Fin 3 → ℝ :=
  match ctx with
  | .inl k =>
      let t := sys.triads.get k
      ![realVector t.1, realVector t.2.1, realVector t.2.2]
  | .inr k =>
      let p := extraPairs.get k
      ![realVector p.1, realVector p.2, realVector p.1 ⨯₃ realVector p.2]

private theorem original_pair (k : Fin extraPairs.length) : extraPairs.get k ∈ sys.pairs :=
  (List.mem_filter.mp (List.get_mem extraPairs k)).1

/-- All three vectors are nonzero and distinct coordinates are orthogonal.
Positivity of each squared length witnesses the nonzero condition. -/
theorem setting_geometry (ctx : Context) :
    (∀ i, 0 < axes ctx i ⬝ᵥ axes ctx i) ∧
      (∀ i j, i ≠ j → axes ctx i ⬝ᵥ axes ctx j = 0) := by
  rcases ctx with k | k
  · let t := sys.triads.get k
    have ht : t ∈ sys.triads := List.get_mem sys.triads k
    obtain ⟨h0, h1, h2⟩ := triad_lt t ht
    obtain ⟨h01, h02, h12⟩ := triad_orth t ht
    change (∀ i, 0 < (![realVector t.1, realVector t.2.1, realVector t.2.2] i) ⬝ᵥ
        (![realVector t.1, realVector t.2.1, realVector t.2.2] i)) ∧ _
    constructor
    · intro i
      fin_cases i <;> first | exact dot_positive h0 | exact dot_positive h1 |
        exact dot_positive h2
    · intro i j distinct
      have e01 := dot_orthogonal h01
      have e02 := dot_orthogonal h02
      have e12 := dot_orthogonal h12
      have e10 : realVector t.2.1 ⬝ᵥ realVector t.1 = 0 :=
        (dotProduct_comm _ _).trans e01
      have e20 : realVector t.2.2 ⬝ᵥ realVector t.1 = 0 :=
        (dotProduct_comm _ _).trans e02
      have e21 : realVector t.2.2 ⬝ᵥ realVector t.2.1 = 0 :=
        (dotProduct_comm _ _).trans e12
      fin_cases i <;> fin_cases j <;> simp_all [axes, t]
  · let p := extraPairs.get k
    have hp : p ∈ sys.pairs := original_pair k
    obtain ⟨h0, h1⟩ := pair_lt p hp
    let u := realVector p.1
    let v := realVector p.2
    have huv : u ⬝ᵥ v = 0 := dot_orthogonal (pair_orth p hp)
    have hvu : v ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans huv
    have hCross : 0 < (u ⨯₃ v) ⬝ᵥ (u ⨯₃ v) := by
      rw [cross_dot_cross, huv, hvu, zero_mul, sub_zero]
      exact mul_pos (dot_positive h0) (dot_positive h1)
    change (∀ i, 0 < (![u, v, u ⨯₃ v] i) ⬝ᵥ (![u, v, u ⨯₃ v] i)) ∧
      (∀ i j, i ≠ j → (![u, v, u ⨯₃ v] i) ⬝ᵥ (![u, v, u ⨯₃ v] j) = 0)
    constructor
    · intro i
      fin_cases i <;> first | exact dot_positive h0 | exact dot_positive h1 | exact hCross
    · intro i j distinct
      have hu : (u ⨯₃ v) ⬝ᵥ u = 0 := (dotProduct_comm _ _).trans (dot_self_cross u v)
      have hv : (u ⨯₃ v) ⬝ᵥ v = 0 := (dotProduct_comm _ _).trans (dot_cross_self u v)
      fin_cases i <;> fin_cases j <;> simp_all

/-- Slot labels point to the represented real vectors. -/
theorem matched_direction (ctx : Context) (i : Fin 3) (w : Ray)
    (matched : slot ctx i = some w) : axes ctx i = realVector w.val := by
  rcases ctx with k | k <;> fin_cases i <;>
    simp [slot, axisLabel, rayOfLabel, axes] at matched ⊢ <;>
    (obtain ⟨_, equal⟩ := matched
     exact congrArg realVector (congrArg Fin.val equal))

/--
info: 'Ex.FreeWillTheorem.Peres.dot_realVector'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms dot_realVector

/--
info: 'Ex.FreeWillTheorem.Peres.setting_geometry'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms setting_geometry

/--
info: 'Ex.FreeWillTheorem.Peres.matched_direction'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matched_direction

end Ex.FreeWillTheorem.Peres
