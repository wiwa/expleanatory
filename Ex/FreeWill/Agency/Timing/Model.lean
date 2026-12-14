module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# An account that commits to timing and purpose before the answer

Two considerations compete to produce an intention. Each has a time of readiness
in whole ticks. A test can delay either consideration by a known amount.
The first ready consideration supplies the purpose and the answer it supports.
The first wins simultaneous arrivals. Neither time represents execution of the decision.

## Main statements

* `later_only` prohibits earlier decisions after a delay in this model.
* `hidden_loser` shows how a delay can reveal a difference in purpose and timing
  even when every decision has the same content.

The tests assume additive delays with no effect on the other consideration.
The model supplies one ordinary mechanism. A psychological account would also need
grounds for linking the winning consideration to the purpose experienced by the person.
-/

@[expose] public section

namespace Ex.FreeWill.Agency.Timing

/-- The two readiness times before adding experimental delays. -/
abbrev Times := ℕ × ℕ

/-- Delays to the first and second considerations, respectively. -/
abbrev Delay := ℕ × ℕ

/-- The intention, its proposed motivating consideration and when it formed. -/
structure Decision where
  answer : Bool
  purpose : Bool
  tick : ℕ
  deriving DecidableEq

/-- The test changes the time of readiness of each consideration by its specified delay. -/
def stop (d : Delay) (s : Times) : ℕ := min (s.1 + d.1) (s.2 + d.2)

/-- The two reasons are labeled false and true. Each may support either answer. -/
def commit (supports : Bool → Bool) (d : Delay) (s : Times) : Decision :=
  let winner := decide (s.2 + d.2 < s.1 + d.1)
  ⟨supports winner, winner, stop d s⟩

/-- One bit of the time observation. Was the commitment made at or after t? -/
def late (d : Delay) (t : ℕ) (s : Times) : Bool := decide (t ≤ stop d s)

/-- No delay can make the first arrival earlier.
This also restricts experiments with any common distribution of readiness times. -/
theorem later_only (p : PMF Times) (d : Delay) (t : ℕ) :
    (p.map (late (0, 0) t)) true ≤ (p.map (late d t)) true := by
  rw [← PMF.toOuterMeasure_apply_singleton, ← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  apply PMF.toOuterMeasure_mono
  rintro s ⟨yes, _⟩
  change late (0, 0) t s = true at yes
  change late d t s = true
  simp [late, stop] at yes ⊢
  omega

/-- The two reasons support the same answer. Delaying the original winner two
ticks uncovers the loser's earlier readiness in just one of the two models. -/
theorem hidden_loser :
    let observe := commit (fun _ => true)
    observe (0, 0) (1, 2) = observe (0, 0) (1, 4) ∧
    (∀ d, (observe d (1, 2)).answer = (observe d (1, 4)).answer) ∧
    observe (2, 0) (1, 2) = ⟨true, true, 2⟩ ∧
    observe (2, 0) (1, 4) = ⟨true, false, 3⟩ :=
  ⟨rfl, fun _ => rfl, rfl, rfl⟩

/--
info: 'Ex.FreeWill.Agency.Timing.later_only' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms later_only

/--
info: 'Ex.FreeWill.Agency.Timing.hidden_loser' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms hidden_loser

end Ex.FreeWill.Agency.Timing
