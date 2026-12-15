module

public import Ex.FreeWillTheorem.Histories.Record
public import Ex.FreeWillTheorem.Readout
import Mathlib.Tactic.Linarith

/-!
# Each frame separately can give the wrong answer

Keep all runs allowed by SPIN and TWIN. Two distant records duplicate the
two answers. In suitable, opposite boosts each record predates its lab's
choice. Changing that choice can preserve either the copy or the other
lab's answer, depending on the frame. We postulate correlations only.
There is no mechanism here for sending a signal to a copy.

## Main statements

* `framewise` permits every new setting at every run in every single frame.
* `early_copies` gives a pre-choice predictor for each lab in its own frame.
* `not_two_frames` shows that choosing the new run separately for each
  frame cannot justify using it for both.
-/

namespace Ex.FreeWillTheorem.Copies

open Countermodels Readout
open scoped InnerProductSpace

/-- With the labs at 0 and 2 these records are at −2 and 4 respectively. -/
public inductive Copy
  | alice
  | bob

/-- All four records of results are simultaneous in the reference frame.
The two extra records are spacelike separated from their own labs. -/
@[expose] public noncomputable def history : History Run where
  experiment := experiment
  schedule := schedule
  Index := Copy
  site
    | .alice => ⟨1, -positionB⟩
    | .bob => ⟨1, positionB + positionB⟩
  Value
    | .alice => ZeroSlot
    | .bob => Bool
  read
    | .alice => experiment.alice
    | .bob => experiment.bob

/-- If Alice's copy is already present when she chooses, neither record
of Bob's answer is. Otherwise we can keep his answer instead. The same
reasoning works with the laboratories interchanged. -/
public theorem framewise : history.Framewise := by
  intro f
  have timesA (r s : Run) (ray : experiment.ray s = experiment.ray r)
      (a : 1 + ⟪f.val, positionB⟫_ℝ < 0 → experiment.alice s = experiment.alice r)
      (b : 0 < ⟪f.val, positionB⟫_ℝ → experiment.bob s = experiment.bob r) :
      history.past f schedule.settingA s = history.past f schedule.settingA r := by
    apply history.snapshot_eq_iff.mpr
    refine ⟨fun lt => (lt_irrefl _ lt).elim, fun _ => ray, ?_, ?_, ?_⟩
    · simp [history, schedule, boostTime]
    · intro lt
      apply b
      simp only [history, schedule, boostTime, inner_zero_right] at lt
      linarith
    · rintro (_ | _) lt
      · apply a
        simpa [history, schedule, boostTime] using lt
      · apply b
        simp only [history, schedule, boostTime, inner_add_right, inner_zero_right] at lt
        linarith
  have timesB (r s : Run) (ctx : experiment.context s = experiment.context r)
      (b : 1 < ⟪f.val, positionB⟫_ℝ → experiment.bob s = experiment.bob r)
      (a : ⟪f.val, positionB⟫_ℝ < 0 → experiment.alice s = experiment.alice r) :
      history.past f schedule.settingB s = history.past f schedule.settingB r := by
    apply history.snapshot_eq_iff.mpr
    refine ⟨fun _ => ctx, fun lt => (lt_irrefl _ lt).elim, ?_, ?_, ?_⟩
    · intro lt
      apply a
      simp only [history, schedule, boostTime, inner_zero_right] at lt
      linarith
    · simp [history, schedule, boostTime]
    · rintro (_ | _) lt
      · apply a
        simp only [history, schedule, boostTime, inner_neg_right] at lt
        linarith
      · apply b
        simp only [history, schedule, boostTime, inner_add_right] at lt
        linarith
  constructor
  · intro r ctx
    by_cases positive : 0 < ⟪f.val, positionB⟫_ℝ
    · obtain ⟨s, sc, sw, sb⟩ := can_set_bob ctx (experiment.ray r) (experiment.bob r)
      exact ⟨s, sc, sw, timesA r s sw (by intro; linarith) (fun _ => sb)⟩
    · obtain ⟨s, sc, sw, sa⟩ := can_set_alice ctx (experiment.ray r) (experiment.alice r)
      exact ⟨s, sc, sw, timesA r s sw (fun _ => sa) (fun p => (positive p).elim)⟩
  · intro r w
    by_cases negative : ⟪f.val, positionB⟫_ℝ < 0
    · obtain ⟨s, sc, sw, sa⟩ := can_set_alice (experiment.context r) w (experiment.alice r)
      exact ⟨s, sw, sc, timesB r s sc (by intro; linarith) (fun _ => sa)⟩
    · obtain ⟨s, sc, sw, sb⟩ := can_set_bob (experiment.context r) w (experiment.bob r)
      exact ⟨s, sw, sc, timesB r s sc (fun _ => sb) (fun p => (negative p).elim)⟩

/-- Different frames put each copy before its own setting. Even the whole
pre-choice record alone then suffices for that lab, without its setting. -/
public theorem early_copies :
    ∃ f g, boostTime f schedule.settingA < boostTime f schedule.settingB ∧
      boostTime g schedule.settingB < boostTime g schedule.settingA ∧
      Function.FactorsThrough experiment.alice (history.past f schedule.settingA) ∧
      Function.FactorsThrough experiment.bob (history.past g schedule.settingB) := by
  obtain ⟨f, firstA⟩ := (spacelike_orders _ _ schedule.separatedA).1
  obtain ⟨g, firstB⟩ := (spacelike_orders _ _ schedule.separatedB).1
  simp only [schedule, boostTime, inner_zero_right] at firstA firstB
  refine ⟨f, g, ?_, ?_, ?_, ?_⟩
  · simp only [schedule, boostTime, inner_zero_right]
    linarith
  · simp only [schedule, boostTime, inner_zero_right]
    linarith
  · intro r s same
    apply (history.snapshot_eq_iff.mp same).extra Copy.alice
    simp only [history, schedule, boostTime, inner_zero_right, inner_neg_right]
    linarith
  · intro r s same
    apply (history.snapshot_eq_iff.mp same).extra Copy.bob
    simp only [history, schedule, boostTime, inner_add_right]
    linarith

/-- The switch in the companion. Bob gets zero on ray 1. It moves
from first place in (1, 5, 6) to second place in (0, 1, 2).
Keeping Alice's copy and Bob's answer would require two zeros. -/
public theorem not_two_frames : ¬ history.TwoFrames := by
  intro free
  obtain ⟨f, _, _, _, predicts, _⟩ := early_copies
  obtain ⟨g, prior⟩ := (spacelike_orders _ _ schedule.separatedB).1
  let oldTriple : Context := .inl ⟨4, by decide⟩
  let newTriple : Context := .inl ⟨0, by decide⟩
  let base : Run := ⟨(oldTriple, 1, 0, true), by unfold TwinAt; decide +kernel⟩
  obtain ⟨s, ctx, ray, kept⟩ := (free f g).1 base newTriple
  have first : experiment.alice s = 0 := predicts (history.restrict (fun _ t => Or.inl t) kept)
  have bob : experiment.bob s = true := (history.snapshot_eq_iff.mp kept).bob (.inr prior)
  have agree := twin s
  change experiment.context s = newTriple at ctx
  change experiment.ray s = 1 at ray
  rw [ctx, ray, first, bob] at agree
  exact (by unfold TwinAt; decide +kernel : ¬ TwinAt newTriple 1 0 true) agree

/--
info: 'Ex.FreeWillTheorem.Copies.framewise'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms framewise

/--
info: 'Ex.FreeWillTheorem.Copies.early_copies'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms early_copies

/--
info: 'Ex.FreeWillTheorem.Copies.not_two_frames'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms not_two_frames

end Ex.FreeWillTheorem.Copies
