module

public import Ex.FreeWillTheorem.Histories.Before
import Mathlib.Tactic.Linarith

/-!
# Keeping everything outside a future light cone

An event precedes a setting in at least one boost precisely when it
lies outside the setting's closed future light cone. This identifies
the region held fixed by a single change that works in every frame.
It says nothing about the probabilities of such alternatives.

## Main statements

* `earlier_iff_outside_future` includes the lightlike boundary case.
* `History.AllFrames.outside_both` allows both remote changes with the
  record outside both future cones held fixed.
-/

namespace Ex.FreeWillTheorem

open scoped InnerProductSpace

/-- `p` lies outside the closed future light cone of `q`, with light speed one. -/
@[expose] public def OutsideFuture (p q : Event) : Prop :=
  p.time - q.time < ‖p.position - q.position‖

/-- Strict order excludes coincidence and the entire future light cone.
Either the reference frame already works or the points are spacelike. -/
public theorem earlier_iff_outside_future (p q : Event) :
    (∃ f : Boost, boostTime f p < boostTime f q) ↔ OutsideFuture p q := by
  constructor
  · rintro ⟨f, prior⟩
    unfold boostTime at prior
    have lt : p.time - q.time < ⟪f.val, p.position - q.position⟫_ℝ := by
      rw [inner_sub_right]
      linarith
    exact lt.trans_le ((real_inner_le_norm _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) f.property.le))
  · intro outside
    rcases lt_or_ge p.time q.time with early | later
    · exact ⟨⟨0, by simp⟩, by simpa [boostTime] using early⟩
    have separated : Spacelike q p := by
      rwa [Spacelike, abs_of_nonneg (sub_nonneg.mpr later)]
    exact (spacelike_orders _ _ separated).2

namespace History

variable {Run : Type*} {h : History Run}

/-- This background can include events after both settings in the reference
frame if they are sufficiently far away. -/
@[expose] public noncomputable def outsideBoth (h : History Run) :=
  h.snapshot fun p => OutsideFuture p h.schedule.settingA ∧ OutsideFuture p h.schedule.settingB

/-- The fixed facts need not all precede their settings in a common frame. -/
public theorem AllFrames.outside_both (free : h.AllFrames) :
    h.experiment.RemoteChanges h.outsideBoth := by
  obtain ⟨a, firstA⟩ := (spacelike_orders _ _ h.schedule.separatedA).1
  obtain ⟨b, firstB⟩ := (spacelike_orders _ _ h.schedule.separatedB).1
  intro actual
  exact ⟨FreeFor.keep_bob free ⟨b, firstB⟩
      (fun p hp => (earlier_iff_outside_future p _).mpr hp.1) actual,
    FreeFor.keep_alice free ⟨a, firstA⟩
      (fun p hp => (earlier_iff_outside_future p _).mpr hp.2) actual⟩

/--
info: 'Ex.FreeWillTheorem.earlier_iff_outside_future'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms earlier_iff_outside_future

/--
info: 'Ex.FreeWillTheorem.History.AllFrames.outside_both'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AllFrames.outside_both

end History
end Ex.FreeWillTheorem
