module

public import Ex.FreeWill.Control.Main
public import Ex.FreeWill.Settling.FirstDifference
public import Ex.FreeWill.Settling.Replay

/-!
# Menus that fit one open replay

The same fixed-history replay permits both orders in a lottery and in a lottery with a switch.
The switch menu guarantees either order if its two settings are available at that history.
The model stipulates that availability. A one-stage trace can assign the selection to the agent
directly, with no predecessors, so the formal conditions on exact settlement are jointly consistent.

## Main statements

* `lottery_and_switch_cover_same_replay`
* `switch_guarantees_can_start_at_first_stage`
* `agreeing_switch_runs_can_satisfy_inheritance`
* `cue_difference_can_precede_first_controlled_difference`
-/

namespace Ex.FreeWill.Settling

/-- One modeled replay prefix, represented by `Unit`, admits either order. -/
@[expose] public def openReplay : Replay Unit Bool where
  possible _ _ := True
  hasChoice _ := ⟨false, trivial⟩

/-- The lottery and the switch menu each realize the entire set of possible outcomes of this replay. -/
public theorem lottery_and_switch_cover_same_replay (order : Bool) :
    (Control.lottery.CanMakePossible (· = order) ↔ openReplay.possible () order) ∧
      (Control.lotteryWithSelection.CanMakePossible (· = order) ↔ openReplay.possible () order) :=
  ⟨⟨fun _ => trivial, fun _ => ⟨(), order, trivial, rfl⟩⟩,
    ⟨fun _ => trivial, fun _ => ⟨none, order, trivial, rfl⟩⟩⟩

private theorem oneStageWellFounded : WellFounded (fun _ _ : Unit => False) :=
  ⟨fun stage => Acc.intro stage (fun _ impossible => impossible.elim)⟩

/-- At a single controlled stage, the two switch settings give different guarantees at the same
history. The example supplies a compatible menu, a well-founded transitive order, and the first
controlled difference. There is no predecessor in the model from which it could be inherited. -/
public theorem switch_guarantees_can_start_at_first_stage :
    Control.lotteryWithSelection.CompatibleWithReplay openReplay () ∧
      WellFounded (fun _ _ : Unit => False) ∧ IsTrans Unit (fun _ _ => False) ∧
      Control.lotteryWithSelection.Guarantees (some false) (· = false) ∧
      Control.lotteryWithSelection.Guarantees (some true) (· = true) ∧
      FirstControlledDifference (fun _ _ : Unit => False) (fun _ => True)
        (fun _ => some false) (fun _ => some true) () := by
  refine ⟨fun _ _ _ => trivial, oneStageWellFounded, ⟨fun _ _ _ h _ => h⟩, fun _ possible => possible,
    fun _ possible => possible, trivial, ?_, fun _ impossible _ => impossible.elim⟩
  decide

/-- With identical action records, the inheritance condition and the other premises of the
agreement theorem can hold together. Both runs guarantee the same order. -/
public theorem agreeing_switch_runs_can_satisfy_inheritance :
    let before : Unit → Unit → Prop := fun _ _ => False
    let action : Unit → Option Bool := fun _ => some false
    WellFounded before ∧
      (∀ stage, action stage ≠ action stage →
        ∃ earlier, before earlier stage ∧ action earlier ≠ action earlier) ∧
      Control.lotteryWithSelection.Guarantees (action ()) (· = false) :=
  ⟨oneStageWellFounded, fun _ differs => (differs rfl).elim, fun _ possible => possible⟩

/-- Two runs can follow the same policy of setting the switch to match a cue. Stage zero
records the cue and stage one records the setting. The cue differs before the first controlled
difference, even though the switch guarantees the outcome of that setting. -/
public theorem cue_difference_can_precede_first_controlled_difference :
    let before : Nat → Nat → Prop := (· < ·)
    let controlled : Nat → Prop := (· = 1)
    let left : Nat → Option Bool := fun _ => some false
    let right : Nat → Option Bool := fun _ => some true
    FirstControlledDifference before controlled left right 1 ∧
      (∃ earlier, before earlier 1 ∧ ¬ controlled earlier ∧ left earlier ≠ right earlier) ∧
      Control.lotteryWithSelection.Guarantees (some false) (· = false) ∧
      Control.lotteryWithSelection.Guarantees (some true) (· = true) := by
  refine ⟨⟨rfl, by decide, ?_⟩, ⟨0, by decide, by decide, by decide⟩,
    fun _ possible => possible, fun _ possible => possible⟩
  intro earlier earlierBefore controlledEarlier
  have equal : earlier = 1 := controlledEarlier
  subst earlier
  exact (Nat.lt_irrefl 1 earlierBefore).elim

/--
info: 'Ex.FreeWill.Settling.lottery_and_switch_cover_same_replay' does not depend on any axioms
-/
#guard_msgs in
#print axioms lottery_and_switch_cover_same_replay

/--
info: 'Ex.FreeWill.Settling.switch_guarantees_can_start_at_first_stage' does not depend on any axioms
-/
#guard_msgs in
#print axioms switch_guarantees_can_start_at_first_stage

/--
info: 'Ex.FreeWill.Settling.agreeing_switch_runs_can_satisfy_inheritance' does not depend on any axioms
-/
#guard_msgs in
#print axioms agreeing_switch_runs_can_satisfy_inheritance

/--
info: 'Ex.FreeWill.Settling.cue_difference_can_precede_first_controlled_difference' does not depend on any axioms
-/
#guard_msgs in
#print axioms cue_difference_can_precede_first_controlled_difference

end Ex.FreeWill.Settling
