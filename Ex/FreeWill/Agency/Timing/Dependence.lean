module

public import Ex.FreeWill.Agency.Timing.Sampling
public import Ex.FreeWill.Evidence.Memory
import Mathlib.Tactic.Linarith

/-!
# A common law for each trial is insufficient

One fair bit sets the readiness times for every trial of every condition.
The first two batches use one order of the times, the third reverses it.
Each individual pair has the same distribution and the delay acts only on
the specified time. Within each batch, all trials repeat the same draw.

## Main statements

* `reused_draw` gives the rejection event probability one half at every positive
  batch size, including 2016. This tests the independence premise of `conflict_bound`.
-/

@[expose] public section

namespace Ex.FreeWill.Agency.Timing

open Evidence MeasureTheory
open scoped ENNReal

/-- One consideration is immediately ready and the other takes a tick. -/
def pair (b : Bool) : Times := if b then (1, 0) else (0, 1)

/-- Draw one bit for the experiment. Reverse the order in the last batch. -/
def shared (n : ℕ) (b : Bool) : Batches n :=
  (fun _ => late (0, 0) 1 (pair b), fun _ => late (0, 1) 1 (pair b),
    fun _ => late (1, 0) 1 (pair (!b)))

/-- The same single-trial distribution in all three batches, but the rejection
probability stays high however often we take another reading of the same draw. -/
theorem reused_draw {n : ℕ} (hn : 0 < n) :
    fair.map pair = fair.map (fun b => pair (!b)) ∧
    (fair.map (shared n)).toMeasure (conflict n) = 2⁻¹ := by
  constructor
  · refine PMF.ext fun s => ?_
    simp [PMF.map_apply, fair_apply, add_comm]
    congr
  · have pos : 0 < (n : ℝ) := by exact_mod_cast hn
    have event : shared n ⁻¹' conflict n = {true} := by
      ext b
      cases b <;> simp [shared, late, pair, stop, conflict, count, score]
      · exact fun _ => hn
      · constructor <;> linarith
    rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
      PMF.toOuterMeasure_map_apply, event, PMF.toOuterMeasure_apply_singleton, fair_apply]

/--
info: 'Ex.FreeWill.Agency.Timing.reused_draw' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reused_draw

end Ex.FreeWill.Agency.Timing
