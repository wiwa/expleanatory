module

public import Ex.FreeWill.Bypass.Model

/-!
# What a decision channel reveals about its source

The same verdict, setting, and order are observed for every paired trial, including when an external
experimenter sets any of those three variables. In one model the agent can directly set either
verdict. In the other the relay supplies it. The action menus state this distinction independently
of the observed values, and an exact guarantee characterizes direct access in this mechanism.

The model therefore separates verifying a downstream causal pathway from verifying that the
person can operate it. It also separates performing the selection from having a selection available.

## Main statements

* `all_recorded_overrides_agree`
* `canGuarantee_iff_direct_selection_available`
* `recorded_overrides_do_not_identify_control`
* `recorded_overrides_do_not_identify_actual_selection`
-/

namespace Ex.FreeWill.Bypass

/-- The two modes agree on every recorded variable for every bit and every external override. -/
public theorem all_recorded_overrides_agree : run .selection = run .relay := rfl

/-- To guarantee an order, the agent must have access to the action that directly supplies it.
The relay accepts either bit when its input is left to vary. -/
public theorem canGuarantee_iff_direct_selection_available {available : Option Bool → Prop}
    (actual : Subtype available) (bit order : Bool) :
    (menuFor actual bit).CanGuarantee (· = order) ↔ available (some order) := by
  constructor
  · rintro ⟨⟨action, available⟩, guarantee⟩
    cases action with
    | none =>
      have hFalse := guarantee false ⟨false, rfl⟩
      have hTrue := guarantee true ⟨true, rfl⟩
      exact (Bool.false_ne_true (hFalse.trans hTrue.symm)).elim
    | some selected =>
      have hSelected := guarantee selected ⟨false, rfl⟩
      exact hSelected ▸ available
  · intro available
    refine ⟨⟨some order, available⟩, ?_⟩
    rintro outcome ⟨_, equal⟩
    exact equal

/-- Even the whole table of recorded override experiments fails to identify whether a particular
order is available as a guarantee to the agent. The actual bit is fixed in the comparison. -/
public theorem recorded_overrides_do_not_identify_control (bit order : Bool) :
    ¬ ∃ identifies : (Bool → Override → Trace) → Prop,
      ∀ mode, identifies (run mode) ↔ (menu mode bit).CanGuarantee (· = order) := by
  rintro ⟨identifies, correct⟩
  have selection : (menu .selection bit).CanGuarantee (· = order) :=
    (canGuarantee_iff_direct_selection_available (menu .selection bit).actualAction bit order).2 trivial
  have predictsSelection := (correct .selection).2 selection
  rw [all_recorded_overrides_agree] at predictsSelection
  have relay := (correct .relay).1 predictsSelection
  have direct := (canGuarantee_iff_direct_selection_available (menu .relay bit).actualAction bit order).1 relay
  cases direct

/-- Recorded experiments also fail to identify whether the actual act supplied the verdict
directly or accepted the relay. The models have different actual acts for each paired bit. -/
public theorem recorded_overrides_do_not_identify_actual_selection (bit : Bool) :
    ¬ ∃ identifies : (Bool → Override → Trace) → Prop,
      ∀ mode, identifies (run mode) ↔ (menu mode bit).actualAction.val = some bit := by
  rintro ⟨identifies, correct⟩
  have predictsSelection := (correct .selection).2 rfl
  rw [all_recorded_overrides_agree] at predictsSelection
  have relay := (correct .relay).1 predictsSelection
  cases relay

/--
info: 'Ex.FreeWill.Bypass.all_recorded_overrides_agree' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms all_recorded_overrides_agree

/--
info: 'Ex.FreeWill.Bypass.canGuarantee_iff_direct_selection_available' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms canGuarantee_iff_direct_selection_available

/--
info: 'Ex.FreeWill.Bypass.recorded_overrides_do_not_identify_control' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms recorded_overrides_do_not_identify_control

/--
info: 'Ex.FreeWill.Bypass.recorded_overrides_do_not_identify_actual_selection' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms recorded_overrides_do_not_identify_actual_selection

end Ex.FreeWill.Bypass
