module

public import Ex.FreeWill.Choice.Main

/-!
# Did the successful effort change this answer?

Consider a person trying to decide to delegate. Four disturbance states are equally
likely. The effort can directly form that intention in three states. When it is
omitted or fails, a fallback instead forms it at one specified state. If neither
route does so, the person keeps the choice. The effort intervention preserves the
other equations and uses the same distribution of disturbances.

The comparison pins the actual state to zero with the effort made. Experiments can
read the entire route record under either setting of the effort. They do not pair
records at the same hidden state across settings. The test concerns the content
formed by the end of deliberation.

## Main statements

* `matched_records` preserves the law of the route indicators under both interventions.
  The answer is a function of those indicators.
* `effort_raises_chance` gives the same increase for each fallback.
* `response_monotone` excludes cancellations in this comparison.
* `gain_balance` shows exactly what the rate difference counts over matched states.
* `different_withdrawal_verdicts` changes whether the very same observed successful
  effort was necessary for that answer.
* `success_without_exact_choice` confirms that the stipulated personal route fired
  and still rules out exact choice for both models.
-/

@[expose] public section

namespace Ex.FreeWill.Effort.Intervention

open Choice

/-- Four disturbance states, all admitted in each effort setting. -/
abbrev State := Fin 4

/-- A record of the effort and the routes that supplied the intention to delegate. -/
structure Reading where
  effort : Bool
  personal : Bool
  fallback : Bool
  deriving DecidableEq

/-- Whether the final answer was to delegate. -/
def Reading.answer (reading : Reading) : Bool := reading.personal || reading.fallback

/-- The fallback can supply delegation only if the personal route fails to do so. -/
def run (fallbackAt : State) (effort : Bool) (u : State) : Reading :=
  let personal := effort && (u != 3)
  ⟨effort, personal, !personal && (u == fallbackAt)⟩

/-- With equal weight for each state the multiset specifies the full record law. -/
def records (fallbackAt : State) (effort : Bool) : Multiset Reading :=
  List.ofFn (run fallbackAt effort)

/-- With the effort withdrawn, the fallback succeeds in a different state in each model.
Uniform sampling hides that difference in the distribution of records. -/
theorem matched_records (effort : Bool) : records 0 effort = records 1 effort := by
  cases effort <;> decide

/-- Changing the effort from omitted to made raises the rate without settling
the final answer in all four states. -/
theorem effort_raises_chance (atZero : Bool) :
    let slot : State := if atZero then 0 else 1
    chance (fun u => (run slot false u).answer) = 1 / 4 ∧
      chance (fun u => (run slot true u).answer) = 3 / 4 := by
  cases atZero <;> decide +kernel

/-- An effort never changes delegation into keeping in these two models.
The ambiguity does not require opposite effects cancelling in the averages. -/
theorem response_monotone (atZero : Bool) (u : State) :
    let slot : State := if atZero then 0 else 1
    (run slot false u).answer = true → (run slot true u).answer = true := by
  cases atZero <;> revert u <;> decide

/-- For two sets of success states on the same sample space, the net gain
counts new successes less lost successes. If the intervention cannot remove
success, its increase in the count is exactly the number of states that benefit. -/
theorem gain_balance {U : Type*} [DecidableEq U] (enabled withdrawn : Finset U) :
    (enabled \ withdrawn).card + withdrawn.card =
      (withdrawn \ enabled).card + enabled.card := by
  rw [Finset.card_sdiff_add_card, Finset.card_sdiff_add_card, Finset.union_comm]

/-- Pin the actual state, even though it is hidden from the experiments.
Both actual efforts succeeded through the personal route. The fallback would
have preserved that outcome at this state only in the first mechanism. -/
theorem different_withdrawal_verdicts :
    run 0 true 0 = ⟨true, true, false⟩ ∧ run 1 true 0 = ⟨true, true, false⟩ ∧
      (run 0 false 0).answer = true ∧ (run 1 false 0).answer = false := by decide

/-- The intervention that changes the probability does not give an exact
guarantee. In state 3 the same effort can end in a different intention. -/
theorem success_without_exact_choice (atZero : Bool) :
    let slot : State := if atZero then 0 else 1
    (run slot true 0).personal = true ∧
      ¬ ExactChoice (fun r : Bool × State => (run slot r.1 r.2).answer)
        Prod.fst Prod.snd (true, 0) := by
  intro slot
  have personal : (run slot true 0).personal = true := by
    cases atZero <;> rfl
  have different : (run slot true 3).answer ≠ (run slot true 0).answer := by
    cases atZero <;> decide
  exact ⟨personal, fun h => different (h.2 (true, 3) rfl)⟩

/--
info: 'Ex.FreeWill.Effort.Intervention.matched_records' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms matched_records

/--
info: 'Ex.FreeWill.Effort.Intervention.effort_raises_chance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms effort_raises_chance

/--
info: 'Ex.FreeWill.Effort.Intervention.response_monotone' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms response_monotone

/--
info: 'Ex.FreeWill.Effort.Intervention.gain_balance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms gain_balance

/--
info: 'Ex.FreeWill.Effort.Intervention.different_withdrawal_verdicts' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms different_withdrawal_verdicts

/--
info: 'Ex.FreeWill.Effort.Intervention.success_without_exact_choice' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms success_without_exact_choice

end Ex.FreeWill.Effort.Intervention
