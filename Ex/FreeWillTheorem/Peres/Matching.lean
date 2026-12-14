module

public import Ex.FreeWillTheorem.Peres.Geometry

import Mathlib.NumberTheory.Real.Irrational

/-!
# No missing matches with the completion rays

Two directed representatives give the same physical axis when one is a nonzero
multiple of the other. In particular this treats opposite signs as the same axis.
Exact arithmetic distinguishes the 33 original rays and excludes an original ray
orthogonal to both vectors of a completed pair.

## Main statements

* `complete_matching` proves that the coded matches are exactly the physical
  matches with Bob's menu.
-/

namespace Ex.FreeWillTheorem.Peres

open scoped Matrix

/-- Proportionality by a nonzero real scalar. On the nonzero representatives
in this experiment it means the same unoriented measurement axis. -/
@[expose] public def SameAxis (u v : Fin 3 → ℝ) : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ u = c • v

private noncomputable def evaluate (z : ℤ × ℤ) : ℝ := z.1 + z.2 * Real.sqrt 2

private theorem evaluate_eq_zero {z : ℤ × ℤ} (eq : evaluate z = 0) : z = (0, 0) := by
  obtain ⟨a, b⟩ := z
  change (a : ℝ) + (b : ℝ) * Real.sqrt 2 = 0 at eq
  by_cases hb : b = 0
  · subst b
    have h : (a : ℝ) = 0 := by simpa using eq
    exact Prod.ext (by exact_mod_cast h) rfl
  · exfalso
    apply (irrational_iff_ne_rational _).mp irrational_sqrt_two (-a) b hb
    apply (eq_div_iff (show (b : ℝ) ≠ 0 by exact_mod_cast hb)).2
    push_cast
    linarith only [eq, mul_comm (Real.sqrt 2) (b : ℝ)]

private def mult (a b : ℤ × ℤ) : ℤ × ℤ :=
  (a.1 * b.1 + 2 * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

private def subtract (a b : ℤ × ℤ) : ℤ × ℤ := (a.1 - b.1, a.2 - b.2)

private theorem eval_mult (a b : ℤ × ℤ) :
    evaluate (mult a b) = evaluate a * evaluate b := by
  simp only [evaluate, mult]
  push_cast
  linear_combination
    -((a.2 : ℝ) * (b.2 : ℝ)) * Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem eval_subtract (a b : ℤ × ℤ) :
    evaluate (subtract a b) = evaluate a - evaluate b := by
  simp only [evaluate, subtract]
  push_cast
  ring

private def minor (m n : Ray) (i j : Fin 3) : ℤ × ℤ :=
  subtract (mult (ray m.val i) (ray n.val j)) (mult (ray m.val j) (ray n.val i))

private theorem nonzero_minor :
    ∀ m n : Ray, m ≠ n → ∃ i j, minor m n i j ≠ (0, 0) := by
  decide +kernel

private theorem original_axes_distinct {m n : Ray}
    (same : SameAxis (realVector m.val) (realVector n.val)) : m = n := by
  by_contra different
  obtain ⟨i, j, hn⟩ := nonzero_minor m n different
  obtain ⟨c, _, hc⟩ := same
  apply hn
  apply evaluate_eq_zero
  simp only [minor, eval_subtract, eval_mult]
  change realVector m.val i * realVector n.val j -
    realVector m.val j * realVector n.val i = 0
  rw [hc]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

private theorem missing_is_completion :
    ∀ ctx i, slot ctx i = none → ∃ k : Fin extraPairs.length, ctx = .inr k ∧ i = 2 := by
  decide +kernel

private theorem no_original_completion :
    ∀ (k : Fin extraPairs.length) (w : Ray),
      let p := extraPairs.get k
      ¬ (ipZ (ray p.1) (ray w.val) = (0, 0) ∧ ipZ (ray p.2) (ray w.val) = (0, 0)) := by
  decide +kernel

private theorem no_axis_in_completion (k : Fin extraPairs.length) (w : Ray) :
    ¬ SameAxis (axes (.inr k) 2) (realVector w.val) := by
  rintro ⟨c, ne, eq⟩
  let p := extraPairs.get k
  let a := realVector p.1
  let b := realVector p.2
  let v := realVector w.val
  change a ⨯₃ b = c • v at eq
  have e0 := dot_self_cross a b
  have e1 := dot_cross_self a b
  rw [eq, dotProduct_smul, smul_eq_mul] at e0 e1
  have av : a ⬝ᵥ v = 0 := (mul_eq_zero.mp e0).resolve_left ne
  have bv : b ⬝ᵥ v = 0 := (mul_eq_zero.mp e1).resolve_left ne
  have aCoeff : evaluate (ipZ (ray p.1) (ray w.val)) = 0 :=
    (dot_realVector p.1 w.val).symm.trans av
  have bCoeff : evaluate (ipZ (ray p.2) (ray w.val)) = 0 :=
    (dot_realVector p.2 w.val).symm.trans bv
  exact no_original_completion k w ⟨evaluate_eq_zero aCoeff, evaluate_eq_zero bCoeff⟩

/-- The 40-setting incidence relation omits no match with a setting of Bob.
Completion slots can therefore be left unmatched. -/
public theorem complete_matching (ctx : Context) (i : Fin 3) (w : Ray) :
    slot ctx i = some w ↔ SameAxis (axes ctx i) (realVector w.val) := by
  constructor
  · intro matched
    exact ⟨1, one_ne_zero, by simpa using matched_direction ctx i w matched⟩
  · intro same
    cases eq : slot ctx i with
    | none =>
      obtain ⟨k, rfl, rfl⟩ := missing_is_completion ctx i eq
      exact (no_axis_in_completion k w same).elim
    | some other =>
      rw [matched_direction ctx i other eq] at same
      exact congrArg some (original_axes_distinct same)

/--
info: 'Ex.FreeWillTheorem.Peres.complete_matching'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms complete_matching

end Ex.FreeWillTheorem.Peres
