module

public import Ex.FreeWill.Agency.Timing.Waiting
public import Ex.FreeWill.Evidence.Memory
import Mathlib.Tactic.NormNum

/-!
# An ordinary rule that gives the exact rates too

Waiting for both checks in every trial meets the rejection thresholds with
certainty, with late rates 0, 1, 1. To match the proposed rates themselves,
suppose the decision sometimes requires both checks and sometimes either one.
Give the procedures the same weights under each treatment.

## Main statements

* `mixed_rates` predicts 1/4, 3/4, 3/4 before sampling. The procedure varies
  across trials. This lies outside the family that always commits on first arrival.
-/

@[expose] public section

namespace Ex.FreeWill.Agency.Timing

open Evidence
open scoped ENNReal

/-- Half the trials require both checks, initially ready at tick zero.
Otherwise either suffices and a second fair draw sets both times to one or zero.
Redraw the procedure and initial conditions on each trial. -/
noncomputable def mixed (d : Delay) : PMF Bool :=
  fair.bind fun both =>
    if both then PMF.pure (waits d (0, 0))
    else fair.map fun slow => late d 1 (if slow then (1, 1) else (0, 0))

/-- These are per-trial probabilities. The sample fractions may still fluctuate. -/
theorem mixed_rates :
    rate (mixed (0, 0)) = 1 / 4 ∧
    rate (mixed (0, 1)) = 3 / 4 ∧ rate (mixed (1, 0)) = 3 / 4 := by
  norm_num [mixed, rate, PMF.bind_apply, PMF.map_apply, fair_apply, waits, late, stop]
  rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num

/--
info: 'Ex.FreeWill.Agency.Timing.mixed_rates' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mixed_rates

end Ex.FreeWill.Agency.Timing
