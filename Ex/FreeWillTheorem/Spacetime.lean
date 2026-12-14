module

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Opposite time orders for spacelike events

Use coordinates with light speed equal to one. The time coordinate in a boost
of velocity `v`, up to an order-preserving positive factor, is
`t - ⟪v, x⟫`. The formal result uses this linear time coordinate.

## Main statements

* `spacelike_orders` supplies the two frame orders used by the physical argument.
  It establishes the order relations without making any assumption about influence.
-/

namespace Ex.FreeWillTheorem

/-- Spatial coordinates in an inertial frame. -/
public abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- A spacetime event, with the speed of light normalized to one. -/
public structure Event where
  time : ℝ
  position : Space

/-- Boost velocities strictly below light speed. -/
public abbrev Boost := {v : Space // ‖v‖ < 1}

open scoped InnerProductSpace

/-- Time order in the boost, dropping the common positive Lorentz factor. -/
@[expose] public noncomputable def boostTime (v : Boost) (p : Event) : ℝ :=
  p.time - ⟪v.val, p.position⟫_ℝ

/-- Space separation exceeds elapsed time in the given inertial coordinates. -/
@[expose] public def Spacelike (p q : Event) : Prop :=
  |q.time - p.time| < ‖q.position - p.position‖

private theorem earlier_in_some_boost (p q : Event) (separated : Spacelike p q) :
    ∃ v : Boost, boostTime v p < boostTime v q := by
  let x := q.position - p.position
  let d := q.time - p.time
  let r := ‖x‖
  have distance : |d| < r := separated
  have rPos : 0 < r := (abs_nonneg d).trans_lt distance
  have xNe : x ≠ 0 := norm_pos_iff.mp rPos
  -- The midpoint lies between the light-speed endpoint and the velocity for simultaneous events.
  let k := (d / r - 1) / 2
  have dl := (abs_lt.mp distance).1
  have du := (abs_lt.mp distance).2
  have kl : -1 < d / r := (lt_div_iff₀ rPos).2 (by simpa using dl)
  have ku : d / r < 1 := (div_lt_iff₀ rPos).2 (by simpa using du)
  have kAbs : |k| < 1 := abs_lt.mpr ⟨by dsimp [k]; linarith, by dsimp [k]; linarith⟩
  let v : Space := k • (r⁻¹ • x)
  have unitNorm : ‖r⁻¹ • x‖ = 1 := norm_smul_inv_norm xNe
  have sublight : ‖v‖ < 1 := by simpa [v, norm_smul, Real.norm_eq_abs, unitNorm] using kAbs
  refine ⟨⟨v, sublight⟩, ?_⟩
  have projection : ⟪v, x⟫_ℝ = (d - r) / 2 := by
    simp only [v, real_inner_smul_left, real_inner_self_eq_norm_sq]
    change k * (r⁻¹ * r ^ 2) = (d - r) / 2
    dsimp only [k]
    field_simp [rPos.ne']
  change ⟪v, q.position - p.position⟫_ℝ = (d - r) / 2 at projection
  rw [inner_sub_right] at projection
  change p.time - ⟪v, p.position⟫_ℝ < q.time - ⟪v, q.position⟫_ℝ
  dsimp [d] at du projection
  linarith

/-- Either event can be earlier than the other in the time coordinate of
an inertial boost. The witnessing boosts can differ. -/
public theorem spacelike_orders (p q : Event) (separated : Spacelike p q) :
    (∃ v : Boost, boostTime v p < boostTime v q) ∧
      (∃ v : Boost, boostTime v q < boostTime v p) := by
  have reverse : Spacelike q p := by
    simpa only [Spacelike, abs_sub_comm p.time q.time,
      norm_sub_rev p.position q.position] using separated
  exact ⟨earlier_in_some_boost p q separated, earlier_in_some_boost q p reverse⟩

/--
info: 'Ex.FreeWillTheorem.spacelike_orders'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms spacelike_orders

end Ex.FreeWillTheorem
