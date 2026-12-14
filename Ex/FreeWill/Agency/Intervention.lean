module

public import Ex.FreeWill.Agency.Experience

/-!
# Would disabling an alleged power change this decision?

On a clear question the deliberative route selects true. Inhibiting a susceptible
route leaves the false default. Thus a probe of susceptibility can discriminate
between the two sources exactly when it affects them differently in this model.
That selectivity requires independent justification.

## Main statements

* `inhibition_reads_susceptibility` works regardless of which tie breaker is in use.
* `intervention_iff` characterizes discrimination by the entire menu of experiments.
-/

@[expose] public section

namespace Ex.FreeWill.Agency

open Evidence

/-- The question would ordinarily be answered yes on the strength of a clear reason.
Return just the decision under attempted inhibition. -/
def inhibit : Plan Inquiry Reading Bool :=
  .ask { assessment := some true, inhibit := true } fun r => .report r.decision

variable (p : Record Inquiry Reading → Inquiry → PMF Bool)

/-- This ideal experiment measures susceptibility perfectly. The hypothesis connecting
susceptibility to the proposed source is left open. -/
theorem inhibition_reads_susceptibility (select : Inputs → Bool) (susceptible : Bool) :
    inhibit.run (observations p select susceptible) [] = PMF.pure (!susceptible) := by
  cases susceptible <;> simp [inhibit, Plan.run, observations, PMF.bind_map,
    Function.comp_def, readout, PMF.bind_const]

/-- In this family the menu distinguishes the sources iff the intervention
acts selectively. Changing both routes in the same way is uninformative. -/
theorem intervention_iff (first second : Bool) :
    (∃ plan : Plan Inquiry Reading Bool, plan.run (observations p Prod.fst first) [] ≠
      plan.run (observations p Prod.snd second) []) ↔ first ≠ second := by
  constructor
  · rintro ⟨plan, separates⟩ rfl
    exact separates ((route_accuracy_leaves_source_open p first).2.2.2 plan)
  · intro diff
    refine ⟨inhibit, ?_⟩
    rw [inhibition_reads_susceptibility, inhibition_reads_susceptibility]
    intro same
    have eq := congrArg (fun q : PMF Bool => q (!first)) same
    clear same
    cases first <;> cases second <;> simp_all

/--
info: 'Ex.FreeWill.Agency.inhibition_reads_susceptibility' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms inhibition_reads_susceptibility

/--
info: 'Ex.FreeWill.Agency.intervention_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms intervention_iff

end Ex.FreeWill.Agency
