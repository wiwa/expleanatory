module

public import Ex.FreeWill.Choice.Main

/-!
# Two successive efforts to form an intention

The person can try to commit to handling a decision themselves. If they remain
undecided, they can try to commit to delegating it. If neither effort succeeds
the matter remains open. We stop at the intention, before anyone acts on it.

Each effort has its own success condition. We allow all four combinations
and treat them as outside the person's control. Both conditions could be internal
to deliberation. Who controls them is an assumption of the model.

## Main statements

* `success_needs_effort` says that every intention came from an effort
  directed at that answer. Remove the effort and that intention no longer forms.
* `first_attempt_leaves_question_open` distinguishes the other option from the
  absence of a decision when the first effort could have succeeded.
* `opposite_answers_under_same_plan` gives opposite completed intentions with the
  same plan. `no_exact_choice_with_both_efforts` applies the strong test to that plan.
-/

@[expose] public section

namespace Ex.FreeWill.Effort.Sequence

/-- The choices of whether to attempt each of the two efforts, in order. -/
abbrev Plan := Bool × Bool

/-- Conditions under which each effort succeeds if attempted. -/
abbrev Conditions := Bool × Bool

/-- The plan with both efforts, each to be attempted only if the question is still open. -/
def both : Plan := (true, true)

/-- At the first stage the intention to keep either forms or remains open. -/
def afterFirst (plan : Plan) (conditions : Conditions) : Option Bool :=
  if plan.1 && conditions.1 then some false else none

/-- False is the intention to keep. True is the intention to delegate.
Neither result includes execution of the intention. -/
def answer (plan : Plan) (conditions : Conditions) : Option Bool :=
  match afterFirst plan conditions with
  | some d => some d
  | none => if plan.2 && conditions.2 then some true else none

/-- The effort directed toward this intention was attempted in the modeled run. -/
def attempted (plan : Plan) (conditions : Conditions) (d : Bool) : Bool :=
  if d then plan.2 && (afterFirst plan conditions).isNone else plan.1

/-- Omit the effort directed toward this answer, leaving the other enabled as before. -/
def withoutEffort (plan : Plan) (d : Bool) : Plan :=
  if d then (plan.1, false) else (false, plan.2)

/-- This model supplies the causal rule for success directly. The comparison
changes only the named effort and tests loss of this particular intention. -/
theorem success_needs_effort (plan : Plan) (u : Conditions) (d : Bool)
    (success : answer plan u = some d) :
    attempted plan u d = true ∧ answer (withoutEffort plan d) u ≠ some d := by
  rcases plan with ⟨first, second⟩
  rcases u with ⟨readyFirst, readySecond⟩
  cases d <;> cases first <;> cases second <;> cases readyFirst <;> cases readySecond <;>
    simp_all [answer, afterFirst, attempted, withoutEffort]

/-- At the same first stage the alternative to success can be continued
deliberation, even when the opposite intention eventually forms. -/
theorem first_attempt_leaves_question_open :
    afterFirst both (true, false) = some false ∧
      afterFirst both (false, true) = none ∧ answer both (false, true) = some true := by
  exact ⟨rfl, rfl, rfl⟩

/-- Both completed runs use the same plan, so an open question is unnecessary
as a witness to the change in the answer. -/
theorem opposite_answers_under_same_plan :
    answer both (true, false) = some false ∧ answer both (false, true) = some true ∧
      answer both (false, false) = none := by
  exact ⟨rfl, rfl, rfl⟩

/-- Fixing the full plan still leaves the two substantive alternatives open.
Successful effort and its absence at a fixed condition test a different property. -/
theorem no_exact_choice_with_both_efforts (u : Conditions) :
    ¬ Choice.ExactChoice (fun r : Plan × Conditions => answer r.1 r.2)
        Prod.fst Prod.snd (both, u) := by
  intro exactChoice
  have keep : some false = answer both u := exactChoice.2 (both, (true, false)) rfl
  have delegate : some true = answer both u := exactChoice.2 (both, (false, true)) rfl
  exact (by decide : (some false : Option Bool) ≠ some true) (keep.trans delegate.symm)

/--
info: 'Ex.FreeWill.Effort.Sequence.success_needs_effort' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms success_needs_effort

/--
info: 'Ex.FreeWill.Effort.Sequence.first_attempt_leaves_question_open' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms first_attempt_leaves_question_open

/--
info: 'Ex.FreeWill.Effort.Sequence.opposite_answers_under_same_plan' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms opposite_answers_under_same_plan

/--
info: 'Ex.FreeWill.Effort.Sequence.no_exact_choice_with_both_efforts' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms no_exact_choice_with_both_efforts

end Ex.FreeWill.Effort.Sequence
