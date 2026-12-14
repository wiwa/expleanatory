module

public import Ex.FreeWill.Agency.Timing.Sampling
import Mathlib.Tactic.Linarith

/-!
# An ordinary rival that predicts the conflict

Two checks support the same decision. An alternative process waits for both
checks before committing. Give both initial readiness time zero, meaning they
finish within the first time bin. A delay to either check now delays the decision.

## Main statements

* `waiting_predicts_conflict` makes the prospective conflict certain.
  Every result is fixed by the two readiness times and the test setting.
  Rejecting the first-arrival model would leave this ordinary timing rival.
-/

@[expose] public section

namespace Ex.FreeWill.Agency.Timing

open MeasureTheory Evidence

/-- This process commits when the last required check is available. -/
def waits (d : Delay) (s : Times) : Bool := decide (1 ≤ max (s.1 + d.1) (s.2 + d.2))

/-- Repeat the fixed readiness pair under the three treatments. -/
def checkBoth (n : ℕ) : Batches n :=
  (fun _ => waits (0, 0) (0, 0), fun _ => waits (0, 1) (0, 0), fun _ => waits (1, 0) (0, 0))

/-- The stipulated waiting process always meets all three rejection thresholds.
The event alone does not require the exercise of any further power. -/
theorem waiting_predicts_conflict (n : ℕ) :
    (Measure.dirac (checkBoth n)).real (conflict n) = 1 := by
  have data : checkBoth n ∈ conflict n := by
    have nonneg := Nat.cast_nonneg (α := ℝ) n
    simp [conflict, checkBoth, waits, count, score]
    constructor <;> linarith
  rw [measureReal_def, Measure.dirac_apply_of_mem data, ENNReal.toReal_one]

/--
info: 'Ex.FreeWill.Agency.Timing.waiting_predicts_conflict' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms waiting_predicts_conflict

end Ex.FreeWill.Agency.Timing
