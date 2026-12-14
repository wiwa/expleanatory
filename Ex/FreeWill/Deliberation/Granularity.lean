module

public import Ex.FreeWill.ActionModel
public import Ex.FreeWill.Replay.Model

/-!
# Deliberation before and after a goal is settled

An order has a goal and a detail. A deliberative act settles its goal and leaves two details
possible. Before adopting a goal, the modeled history permits either goal. After adopting it,
the goal is fixed and either detail remains open. This separates exact settlement of a goal
from exact settlement of an entire outcome, and makes the replay cutoff explicit.

Both goal-setting acts are available by assumption. The example models robust control at the
goal level alongside an unsettled implementation.

## Main statements

* `each_goal_can_be_guaranteed_while_details_remain_open`
* `goal_commitment_changes_the_replay_alternatives`
-/

@[expose] public section

namespace Ex.FreeWill.Deliberation

/-- A goal-setting action fixes the first component of the result and leaves the second open. -/
def goalMenu : Menu Bool (Bool × Bool) where
  possible goal result := result.1 = goal
  hasOutcome goal := ⟨(goal, false), rfl⟩
  actualAction := false
  actualOutcome := (false, false)
  actualPossible := rfl

/-- A prefix either records no committed goal or records the chosen goal. -/
def commitmentReplay : Replay (Option Bool) (Bool × Bool) where
  possible
    | none, _ => True
    | some goal, result => goalMenu.possible goal result
  hasChoice
    | none => ⟨(false, false), trivial⟩
    | some goal => goalMenu.hasOutcome goal

/-- Either goal can be guaranteed. For any proposed complete order with that goal, every
action has a continuation that fails to give that complete order. -/
theorem each_goal_can_be_guaranteed_while_details_remain_open (goal : Bool) :
    goalMenu.CanGuarantee (fun result => result.1 = goal) ∧
      ∀ detail, ¬ goalMenu.CanGuarantee (· = (goal, detail)) := by
  refine ⟨⟨goal, fun _ supports => supports⟩, ?_⟩
  rintro detail ⟨action, forced⟩
  have equal : (action, !detail) = (goal, detail) := forced (action, !detail) rfl
  have detailEqual := congrArg Prod.snd equal
  cases detail <;> cases detailEqual

/-- Both goals are possible at the earlier prefix. At the later prefix all continuations have
the chosen goal, and there are still different continuations at the level of full outcomes. -/
theorem goal_commitment_changes_the_replay_alternatives (goal : Bool) :
    (∀ option : Bool, commitmentReplay.possible none (option, false)) ∧
    (∀ result, commitmentReplay.possible (some goal) result → result.1 = goal) ∧
    commitmentReplay.HasAlternatives (some goal) := by
  refine ⟨fun _ => trivial, fun _ supports => supports, (goal, false), (goal, true), rfl, rfl, ?_⟩
  intro equal
  exact Bool.false_ne_true (congrArg Prod.snd equal)

/--
info: 'Ex.FreeWill.Deliberation.each_goal_can_be_guaranteed_while_details_remain_open'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms each_goal_can_be_guaranteed_while_details_remain_open

/--
info: 'Ex.FreeWill.Deliberation.goal_commitment_changes_the_replay_alternatives'
does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms goal_commitment_changes_the_replay_alternatives

end Ex.FreeWill.Deliberation
