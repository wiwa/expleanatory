module

public import Ex.FreeWill.ActionModel
public import Ex.FreeWill.Replay.Model

/-!
# Action guarantees at a fixed history

An action menu takes availability as given. Compatibility with a replay requires every
outcome admitted by the menu to be a possible continuation of the specified history.
Two actions that guarantee different outcomes then witness alternatives in that replay.
The menu's nonemptiness condition prevents one action from guaranteeing contradictory outcomes vacuously.

## Main statements

* `Menu.actions_ne_of_guarantees_ne` distinguishes the actions.
* `Menu.replay_hasAlternatives_of_guarantees_ne` uses compatibility to distinguish
  two possible outcomes at the same history.
-/

namespace Ex.FreeWill

universe u v w

variable {Action : Type u} {Outcome : Type v} {History : Type w}

/-- Each outcome of each available action is possible at the fixed history under the replay laws. -/
@[expose] public def Menu.CompatibleWithReplay (menu : Menu Action Outcome)
    (replay : Replay History Outcome) (history : History) : Prop :=
  ∀ action outcome, menu.possible action outcome → replay.possible history outcome

/-- If two actions guarantee different results, the actions themselves differ. -/
public theorem Menu.actions_ne_of_guarantees_ne (menu : Menu Action Outcome)
    {a b : Action} {x y : Outcome}
    (ha : menu.Guarantees a (· = x)) (hb : menu.Guarantees b (· = y)) (hne : x ≠ y) : a ≠ b := by
  rintro rfl
  obtain ⟨outcome, possible⟩ := menu.hasOutcome a
  exact hne ((ha outcome possible).symm.trans (hb outcome possible))

/-- Different guaranteed outcomes of actions available at the fixed history are replay alternatives. -/
public theorem Menu.replay_hasAlternatives_of_guarantees_ne (menu : Menu Action Outcome)
    {replay : Replay History Outcome} {history : History}
    (compatible : menu.CompatibleWithReplay replay history)
    {a b : Action} {x y : Outcome}
    (ha : menu.Guarantees a (· = x)) (hb : menu.Guarantees b (· = y)) (hne : x ≠ y) :
    replay.HasAlternatives history := by
  obtain ⟨left, leftPossible⟩ := menu.hasOutcome a
  obtain ⟨right, rightPossible⟩ := menu.hasOutcome b
  refine ⟨x, y, ?_, ?_, hne⟩
  · exact ha left leftPossible ▸ compatible a left leftPossible
  · exact hb right rightPossible ▸ compatible b right rightPossible

/--
info: 'Ex.FreeWill.Menu.actions_ne_of_guarantees_ne' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Menu.actions_ne_of_guarantees_ne

/--
info: 'Ex.FreeWill.Menu.replay_hasAlternatives_of_guarantees_ne' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Menu.replay_hasAlternatives_of_guarantees_ne

end Ex.FreeWill
