module

public import Ex.FreeWill.ActionModel

/-!
# Outcome openness and the ability to settle a result

The first menu offers a single action, a lottery that can produce either order.
A second model also offers a switch that submits whichever order the agent sets it to.
The two models have the same reachable outcomes and differ in what the agent can guarantee.
The switch model assumes the agent may choose any available action.
It leaves open whether an agent could choose a different action with the entire past and laws fixed.

## Main statements

* `lottery_matches_selection_in_possibility`
* `lottery_differs_from_selection_in_guarantees`
-/

@[expose] public section

namespace Ex.FreeWill.Control

/-- The single available action runs a lottery whose outcomes are the two possible orders. -/
def lottery : Menu Unit Bool where
  possible _ _ := True
  hasOutcome _ := ⟨false, trivial⟩
  actualAction := ()
  actualOutcome := false
  actualPossible := trivial

/-- The agent can run the lottery with `none` or select a specific order with `some order`. -/
def lotteryWithSelection : Menu (Option Bool) Bool where
  possible
    | none, _ => True
    | some requested, outcome => outcome = requested
  hasOutcome
    | none => ⟨false, trivial⟩
    | some requested => ⟨requested, rfl⟩
  actualAction := none
  actualOutcome := false
  actualPossible := trivial

/-- Both menus make exactly the same orders possible, since the lottery is available in both. -/
theorem lottery_matches_selection_in_possibility (order : Bool) :
    lottery.CanMakePossible (· = order) ↔ lotteryWithSelection.CanMakePossible (· = order) :=
  ⟨fun _ => ⟨none, order, trivial, rfl⟩, fun _ => ⟨(), order, trivial, rfl⟩⟩

/-- The lottery alone cannot guarantee either order. With the switch the agent can guarantee
each order by taking the action that selects it. -/
theorem lottery_differs_from_selection_in_guarantees (order : Bool) :
    ¬ lottery.CanGuarantee (· = order) ∧ lotteryWithSelection.CanGuarantee (· = order) := by
  refine ⟨?_, ⟨some order, fun _ selected => selected⟩⟩
  rintro ⟨action, guarantees⟩
  have hFalse : false = order := guarantees false trivial
  have hTrue : true = order := guarantees true trivial
  exact Bool.false_ne_true (hFalse.trans hTrue.symm)

/--
info: 'Ex.FreeWill.Control.lottery_matches_selection_in_possibility' does not depend on any axioms
-/
#guard_msgs in
#print axioms lottery_matches_selection_in_possibility

/--
info: 'Ex.FreeWill.Control.lottery_differs_from_selection_in_guarantees' does not depend on any axioms
-/
#guard_msgs in
#print axioms lottery_differs_from_selection_in_guarantees

end Ex.FreeWill.Control
