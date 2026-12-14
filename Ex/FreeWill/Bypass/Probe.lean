module

public import Ex.FreeWill.Bypass.Main

/-!
# A source probe and the fixed-history limit

Give an instruction to the person while holding the relay input fixed.
If the relay cannot receive the instruction, then these two channel models make different predictions.
A relay receiving the instruction can copy it instead and restore the match.

An instruction can also change the prior history. Direct selections on both sorts of instructed
trials are consistent with access only to the instructed direct act at each particular history.
Neither a verified causal path nor its use under different instructions establishes two direct
acts under one history.

## Main statements

* `private_instruction_distinguishes_sources`
* `relay_with_instruction_matches_selection`
* `direct_selections_across_histories_do_not_establish_fixed_history_access`
-/

namespace Ex.FreeWill.Bypass

/-- Apply an instruction to the normal act without changing the separately supplied relay bit. -/
@[expose] public def instructionTrial (mode : Mode) (instruction bit : Bool) : Trace :=
  runUnderAction (normalAction mode instruction) bit {}

/-- Opposite instructions change the order in the selector. In the relay model the order is
unchanged at either fixed relay bit. -/
public theorem private_instruction_distinguishes_sources (bit : Bool) :
    (instructionTrial .selection false bit).order ≠ (instructionTrial .selection true bit).order ∧
      (instructionTrial .relay false bit).order = (instructionTrial .relay true bit).order :=
  ⟨nofun, rfl⟩

/-- If the relay bit copies the instruction, the relay reproduces the selector's whole trace. -/
public theorem relay_with_instruction_matches_selection (instruction bit : Bool) :
    instructionTrial .selection instruction bit = instructionTrial .relay instruction instruction := rfl

/-- A menu at the history where the instruction has already been given. The direct act must
match the instruction. Accepting the relay is always available, so both orders remain possible. -/
@[expose] public def instructionMenu (instruction : Bool) :
    Menu { action : Option Bool // action = none ∨ action = some instruction } Bool :=
  menuFor ⟨some instruction, Or.inr rfl⟩ false

/-- The observed actual command and order agree at every instructed history. The unrestricted
selector can also guarantee the opposite order at a fixed history. The instruction-bound menu
still makes that order possible through the relay, but gives the agent no act that guarantees it. -/
public theorem direct_selections_across_histories_do_not_establish_fixed_history_access
    (history : Bool) :
    (∀ instruction : Bool,
      (menu .selection instruction).actualAction.val = (instructionMenu instruction).actualAction.val ∧
      (menu .selection instruction).actualOutcome = (instructionMenu instruction).actualOutcome) ∧
    (menu .selection history).CanGuarantee (· = !history) ∧
    (instructionMenu history).CanMakePossible (· = !history) ∧
    ¬ (instructionMenu history).CanGuarantee (· = !history) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_, ⟨⟨none, Or.inl rfl⟩, !history, ⟨!history, rfl⟩, rfl⟩, ?_⟩
  · exact (canGuarantee_iff_direct_selection_available (menu .selection history).actualAction
      history (!history)).2 trivial
  · intro guaranteed
    have direct := (canGuarantee_iff_direct_selection_available (instructionMenu history).actualAction
      false (!history)).1 guaranteed
    rcases direct with missing | selected
    · cases missing
    · cases history <;> cases selected

/--
info: 'Ex.FreeWill.Bypass.private_instruction_distinguishes_sources' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms private_instruction_distinguishes_sources

/--
info: 'Ex.FreeWill.Bypass.relay_with_instruction_matches_selection' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms relay_with_instruction_matches_selection

/--
info: 'Ex.FreeWill.Bypass.direct_selections_across_histories_do_not_establish_fixed_history_access' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms direct_selections_across_histories_do_not_establish_fixed_history_access

end Ex.FreeWill.Bypass
