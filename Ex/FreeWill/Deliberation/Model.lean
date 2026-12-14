module

public import Mathlib.Data.Rat.Init

/-!
# Two models of how a verdict and a cue affect an order

The cue is fixed by the setting. The normal deliberative verdict copies the cue.
An intervention sets the verdict independently of that equation.
There are four equally likely noise states in either setting, and the noise bit flips the order
in exactly one of them. A probability here is the fraction of states producing the designated order.

## Main statements

[The comparison](Main.lean) proves `observations_do_not_determine_verdict_effect`
using the two rules below.
-/

@[expose] public section

namespace Ex.FreeWill.Deliberation

/-- The order as a function of the cue, verdict, and one of four noise states, in that order. -/
abbrev OrderRule := Bool → Bool → Fin 4 → Bool

/-- The verdict sets the order before the noise bit can flip it. -/
def verdictRule : OrderRule :=
  fun _ verdict noise => Bool.xor verdict (noise.val == 0)

/-- The cue sets the order before the same noise bit can flip it. -/
def cueRule : OrderRule :=
  fun cue _ noise => Bool.xor cue (noise.val == 0)

/-- In ordinary operation the observed triple is the cue, the copied verdict, and the order. -/
def observation (rule : OrderRule) (cue : Bool) (noise : Fin 4) : Bool × Bool × Bool :=
  (cue, cue, rule cue cue noise)

/-- The probability of the order `true` at the fixed cue and imposed verdict.
The four entries of the list correspond to the four equiprobable noise states. -/
def chance (rule : OrderRule) (cue verdict : Bool) : ℚ :=
  ((List.ofFn (rule cue verdict)).count true : ℚ) / 4

/-- At the cue `false`, changing the imposed verdict changes the probability of the order `true`. -/
def VerdictAffectsChance (rule : OrderRule) : Prop :=
  chance rule false false ≠ chance rule false true

end Ex.FreeWill.Deliberation
