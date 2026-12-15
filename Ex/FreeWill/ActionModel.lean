module

/-!
# Choice about propositions in an outcome model

Each available action admits one or more outcomes. The model specifies which action and outcome occurred.
An action guarantees a proposition if it holds in every outcome of that action.
An action makes a proposition possible if it holds in at least one of its outcomes.
Combining either reading with actual truth gives two readings of “no choice about.”

## Main statements

[Control](Control/Main.lean) uses `lottery_differs_from_selection_in_guarantees`
to separate the readings. [Transfer](Transfer/Main.lean) asks when “no choice”
carries through an implication in `beta_by_guarantee_iff` and `beta_by_possibility`.
-/

@[expose] public section

namespace Ex.FreeWill

universe u v

/-- Available actions and outcomes, with an admissible pair singled out as actual. -/
structure Menu (Action : Type u) (Outcome : Type v) where
  possible : Action → Outcome → Prop
  hasOutcome : ∀ action, ∃ outcome, possible action outcome
  actualAction : Action
  actualOutcome : Outcome
  actualPossible : possible actualAction actualOutcome

namespace Menu

variable {Action : Type u} {Outcome : Type v}

/-- Taking this action guarantees the proposition across every outcome it admits. -/
def Guarantees (menu : Menu Action Outcome) (action : Action) (p : Outcome → Prop) : Prop :=
  ∀ outcome, menu.possible action outcome → p outcome

/-- Some action guarantees the proposition across all outcomes it admits. -/
def CanGuarantee (menu : Menu Action Outcome) (p : Outcome → Prop) : Prop :=
  ∃ action, menu.Guarantees action p

/-- Some action admits an outcome where the proposition holds. -/
def CanMakePossible (menu : Menu Action Outcome) (p : Outcome → Prop) : Prop :=
  ∃ action outcome, menu.possible action outcome ∧ p outcome

/-- The proposition is actually true and the agent lacks an action guaranteeing its falsity. -/
def NoChoiceByGuarantee (menu : Menu Action Outcome) (p : Outcome → Prop) : Prop :=
  p menu.actualOutcome ∧ ¬ menu.CanGuarantee (fun outcome => ¬ p outcome)

/-- The proposition is actually true and the agent lacks an action that might make it false. -/
def NoChoiceByPossibility (menu : Menu Action Outcome) (p : Outcome → Prop) : Prop :=
  p menu.actualOutcome ∧ ¬ menu.CanMakePossible (fun outcome => ¬ p outcome)

end Menu
end Ex.FreeWill
