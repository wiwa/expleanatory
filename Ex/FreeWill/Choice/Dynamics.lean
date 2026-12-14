module

public import Ex.FreeWill.Choice.Chance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonunique continuation without a probability postulate

Norton's idealized radial equation `r″ = √r` admits rest and spontaneous departure after
the very same past. The binary variable says whether the radius is positive at time one.
This is a test of an inference about differential equations, with no human agent.
We use the radial equation alone, leaving out the physical construction of the dome.

## Main statements

* `radial_equation_permits_both` checks two global solutions including the join at zero.
* `radial_support_leaves_odds_open` shows two different probability assignments fit
  the same binary possibilities.

[John D. Norton, “The Dome”, section 2.1, equations (2)–(5)](https://sites.pitt.edu/~jdnorton/papers/DomePSA2006_final.pdf#page=3)
-/

namespace Ex.FreeWill.Choice.Dynamics

open Set

/-- Radius and velocity solve the equation for all real times and vanish through time zero. -/
@[expose] public def FromRest (r v : ℝ → ℝ) : Prop :=
  (∀ t, t ≤ 0 → r t = 0 ∧ v t = 0) ∧
    ∀ t, 0 ≤ r t ∧ HasDerivAt r (v t) t ∧ HasDerivAt v (Real.sqrt (r t)) t

/-- Does this class of continuations admit the specified answer at time one? -/
@[expose] public def Permits (moved : Bool) : Prop :=
  ∃ r v, FromRest r v ∧ (moved = true ↔ 0 < r 1)

private noncomputable def afterZero (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else f t

private theorem joined_derivative {f df : ℝ → ℝ} (zero : f 0 = 0) (flat : df 0 = 0)
    (derivative : ∀ t, HasDerivAt f (df t) t) (t : ℝ) :
    HasDerivAt (afterZero f) (afterZero df t) t := by
  have left (h : t ≤ 0) : HasDerivWithinAt (afterZero f) (afterZero df t) (Iic 0) t := by
    rw [show afterZero df t = 0 from ite_eq_left h]
    apply (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt.congr_of_mem _ h
    exact fun _ hx => ite_eq_left hx
  have right (h : 0 ≤ t) : HasDerivWithinAt (afterZero f) (afterZero df t) (Ici 0) t := by
    have agrees (g : ℝ → ℝ) (hg : g 0 = 0) (x : ℝ) (hx : 0 ≤ x) : afterZero g x = g x := by
      rcases hx.eq_or_lt with eq | pos
      · rw [← eq, afterZero, hg, ite_eq_left le_rfl]
      · exact ite_eq_right pos.not_ge
    rw [agrees df flat t h]
    exact (derivative t).hasDerivWithinAt.congr_of_mem (agrees f zero) h
  rcases lt_trichotomy t 0 with neg | eq | pos
  · exact (left neg.le).hasDerivAt (Iic_mem_nhds neg)
  · subst t
    simpa only [Iic_union_Ici, hasDerivWithinAt_univ] using (left le_rfl).union (right le_rfl)
  · exact (right pos.le).hasDerivAt (Ici_mem_nhds pos)

private theorem departure :
    FromRest (afterZero fun t => t ^ 4 / 144) (afterZero fun t => t ^ 3 / 36) := by
  have position := joined_derivative (f := fun t => t ^ 4 / 144) (df := fun t => t ^ 3 / 36)
    (by simp) (by simp) (fun t => ((hasDerivAt_pow 4 t).div_const 144).congr_deriv (by ring))
  have velocity := joined_derivative (f := fun t => t ^ 3 / 36) (df := fun t => t ^ 2 / 12)
    (by simp) (by simp) (fun t => ((hasDerivAt_pow 3 t).div_const 36).congr_deriv (by ring))
  refine ⟨fun _ h => ⟨ite_eq_left h, ite_eq_left h⟩, fun t => ⟨?_, position t, ?_⟩⟩
  · unfold afterZero
    split <;> positivity
  · apply (velocity t).congr_deriv
    unfold afterZero
    split
    · exact Real.sqrt_zero.symm
    · exact ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr (by ring)).symm

/-- The radial law and the entire past through zero are compatible with either answer. -/
public theorem radial_equation_permits_both (d : Bool) : Permits d := by
  cases d
  · refine ⟨fun _ => 0, fun _ => 0, ⟨fun _ _ => ⟨rfl, rfl⟩, fun t => ?_⟩, by simp⟩
    exact ⟨le_rfl, hasDerivAt_const _ _, by rw [Real.sqrt_zero]; exact hasDerivAt_const _ _⟩
  · refine ⟨_, _, departure, ?_⟩
    rw [afterZero, ite_eq_right (by exact one_pos.not_ge)]
    exact iff_of_true rfl (by positivity)

/-- The modeled history fixes the entire stationary past. -/
@[expose] public def radialReplay : Replay Unit Bool where
  possible _ := Permits
  hasChoice _ := ⟨false, radial_equation_permits_both false⟩

/-- Two different rates for departure reproduce all and only the permitted binary answers.
The added draws specify weights on the two answers, leaving other trajectory details open. -/
public theorem radial_support_leaves_odds_open :
    radialReplay.HasAlternatives () ∧
      (∀ i, (fromSamples assessed).possible i = radialReplay.possible ()) ∧
      chance (assessed false) ≠ chance (assessed true) := by
  obtain ⟨low, high, _, _⟩ := reasons_shift_open_decisions
  refine ⟨⟨false, true, radial_equation_permits_both _, radial_equation_permits_both _,
    Bool.false_ne_true⟩, fun i => ?_, ?_⟩
  · funext d
    apply propext
    refine ⟨fun _ => radial_equation_permits_both d, fun _ => ?_⟩
    cases d
    · exact ⟨9, by cases i <;> decide⟩
    · exact ⟨0, by cases i <;> decide⟩
  · rw [low, high]
    decide +kernel

/--
info: 'Ex.FreeWill.Choice.Dynamics.radial_equation_permits_both' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radial_equation_permits_both

/--
info: 'Ex.FreeWill.Choice.Dynamics.radial_support_leaves_odds_open' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms radial_support_leaves_odds_open

end Ex.FreeWill.Choice.Dynamics
