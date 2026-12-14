module

public import Ex.FreeWill.Attribution.Main

/-!
# When do examples constrain a new case?

Add one bit to a record saying whether it came from the case under dispute.
Any fitting rule can now be changed arbitrarily on that case without disturbing
its performance on the examples. To ignore this accident of labeling, require
the classification to be invariant under changing just the bit.

## Main statements

* `tag_allows_any_revision` tests an escape by adding an irrelevant identifier.
* `invariance_restores_test` shows what the proposed invariance buys.
  Whether actual differences of context can be ignored must be defended independently.
-/

namespace Ex.FreeWill.Attribution

open Choice

variable {Case E : Type*} {tests : Commitments Case} {observe : Case → E}

/-- Add a case identifier while retaining all previous evidence. -/
@[expose] public def tagged (observe : Case → E) (c : Case) : Bool × E := (false, observe c)

/-- An unrestricted rule can honor the old examples and give any desired answers
on the target records, even when those records otherwise match the examples. -/
public theorem tag_allows_any_revision (fits : ∃ rule, tests.Fits (rule ∘ observe))
    (desired : E → Prop) :
    ∃ revise : Bool × E → Prop, tests.Fits (revise ∘ tagged observe) ∧
      ∀ e, revise (true, e) ↔ desired e := by
  obtain ⟨rule, good⟩ := fits
  exact ⟨fun p => if p.1 then desired p.2 else rule p.2, good, fun _ => Iff.rfl⟩

/-- Ignoring the identifier recovers exactly the original constraint on the target.
This does not justify overlooking an actual change of mechanism between contexts. -/
public theorem invariance_restores_test (tests : Commitments Case) (observe : Case → E)
    (desired : E → Prop) :
    (∃ revise : Bool × E → Prop, tests.Fits (revise ∘ tagged observe) ∧
      (∀ e, revise (false, e) ↔ revise (true, e)) ∧ (∀ e, revise (true, e) ↔ desired e)) ↔
    tests.Fits (desired ∘ observe) := by
  constructor
  · rintro ⟨revise, good, stable, predicts⟩
    have eq : revise ∘ tagged observe = desired ∘ observe := by
      funext c
      exact propext ((stable _).trans (predicts _))
    exact eq ▸ good
  · exact fun good => ⟨desired ∘ Prod.snd, good, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/--
info: 'Ex.FreeWill.Attribution.tag_allows_any_revision' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms tag_allows_any_revision

/--
info: 'Ex.FreeWill.Attribution.invariance_restores_test' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms invariance_restores_test

end Ex.FreeWill.Attribution
