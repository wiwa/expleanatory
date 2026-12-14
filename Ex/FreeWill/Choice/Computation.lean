module

public import Mathlib.Computability.PartrecCode

/-!
# No universal total computable forecaster of binary programs

The forecaster sees the code of a deterministic program. We ask it to return a bit
on every code, requiring accuracy only for programs that always return the same bit.
The recursion theorem produces such a program whose bit contradicts its own forecast.
The program receives no announcement. This is an unbounded computability result,
with no assumption that a human can execute arbitrary programs.

## Main statements

* `computable_forecaster_misses_constant_program`
-/

namespace Ex.FreeWill.Choice

open Nat.Partrec (Code)

/-- For every total computable forecast, a program returns the opposite bit on every input.
`false` is encoded by zero and `true` by one. -/
public theorem computable_forecaster_misses_constant_program (forecast : Code → Bool)
    (computable : Computable forecast) :
    ∃ program : Code, ∀ input, program.eval input = Part.some (!forecast program).toNat := by
  have invert : Computable (fun c => cond (forecast c) (Code.const 0) (Code.const 1)) :=
    computable.cond (Computable.const _) (Computable.const _)
  obtain ⟨program, same⟩ := Code.fixed_point invert
  refine ⟨program, fun input => ?_⟩
  rw [← same]
  cases forecast program <;> exact Code.eval_const _ _

/--
info: 'Ex.FreeWill.Choice.computable_forecaster_misses_constant_program' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms computable_forecaster_misses_constant_program

end Ex.FreeWill.Choice
