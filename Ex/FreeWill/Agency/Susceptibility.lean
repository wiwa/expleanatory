module

public import Ex.FreeWill.Agency.Intervention
public import Ex.FreeWill.Evidence.Mixture

/-!
# Does the intervention identify the source or just susceptibility?

Let each candidate copy program have a distribution of susceptibility to inhibition.
Draw susceptibility once for the whole experiment. Either program can have any
weights, including zero. A connection to the source must come from those weights.

## Main statements

* `susceptibility_iff` gives equal evidence from every adaptive test exactly when
  the weights agree. A single clear question can recover susceptibility perfectly.
* `best_error` gives the least possible sum of the two error probabilities.
  It is exactly the probability mass the two susceptibility distributions share.
-/

@[expose] public section

namespace Ex.FreeWill.Agency

open Evidence
open scoped Classical

variable (p : Record Inquiry Reading → Inquiry → PMF Bool)
  (first second : PMF Bool)

/-- The two hypotheses disagree about which bit is copied at a tie.
Each also gives its own weights to the two possible effects of inhibition. -/
noncomputable def uncertain (select : Inputs → Bool) (weights : PMF Bool) : Law Inquiry Reading :=
  mixture weights (observations p select)

private def classify (favor : Bool → Bool) : Plan Inquiry Reading Bool :=
  .ask { assessment := some true, inhibit := true } fun r => .report (favor (!r.decision))

private theorem reads (favor : Bool → Bool) (select : Inputs → Bool) (s : Bool) :
    (classify favor).run (observations p select s) [] = PMF.pure (favor s) := by
  cases s <;> simp [classify, Plan.run, observations, PMF.bind_map,
    Function.comp_def, readout, PMF.bind_const]

/-- Even a perfect measurement of susceptibility cannot distinguish the two
programs if the same distribution of susceptibility is allowed for both. -/
theorem susceptibility_iff :
    Agree (uncertain p Prod.fst first) (uncertain p Prod.snd second) ↔ first = second := by
  rw [← adaptive_iff]
  constructor
  · intro same
    simpa only [uncertain, mixture_run, reads, id_eq, PMF.bind_pure] using same (classify id)
  · rintro rfl plan
    rw [uncertain, uncertain, mixture_run, mixture_run]
    exact congrArg first.bind (funext fun s => (route_accuracy_leaves_source_open p s).2.2.2 plan)

/-- True favors the second program. The optimal plan reads susceptibility
then picks the program that gave the measured value more weight. -/
theorem best_error :
    let errors := fun plan : Plan Inquiry Reading Bool =>
      plan.run (uncertain p Prod.fst first) [] true +
      plan.run (uncertain p Prod.snd second) [] false
    (∀ plan, overlap first second ≤ errors plan) ∧
      ∃ plan, errors plan = overlap first second := by
  intro errors
  constructor
  · intro plan
    have same := (adaptive_iff _ _).mpr ((susceptibility_iff p second second).mpr rfl) plan
    dsimp only [errors]
    rw [← same]
    exact mixture_error_floor first (observations p Prod.fst) second plan
  · refine ⟨classify (fun s => decide (first s < second s)), ?_⟩
    simp only [errors, uncertain, mixture_run, reads]
    exact (overlap_attained first second).symm

/--
info: 'Ex.FreeWill.Agency.susceptibility_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms susceptibility_iff

/--
info: 'Ex.FreeWill.Agency.best_error' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms best_error

end Ex.FreeWill.Agency
