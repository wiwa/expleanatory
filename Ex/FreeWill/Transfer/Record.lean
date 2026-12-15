module

public import Ex.FreeWill.Transfer.Refinement

/-!
# When the outcome records the action

Two actions might lead to the same result, such as heads. Recording the
action lets us distinguish heads from a toss and heads from a device.
An action can no longer guarantee an outcome attributed to another action.

## Main statements

* `beta_recording_action_iff` says exactly when Rule Beta holds on the
  guarantee reading with these finer outcomes. Every action other than
  the one taken must have only one possible result. No finiteness is needed.
-/

namespace Ex.FreeWill.Transfer

variable {Action Outcome : Type*}

/-- Keep every action and its possible results. A proposition can now
refer to the action as well as the result. -/
@[expose] public def recordAction (m : Menu Action Outcome) : Menu Action (Action × Outcome) where
  possible a r := r.1 = a ∧ m.possible a r.2
  hasOutcome a := by
    obtain ⟨o, ho⟩ := m.hasOutcome a
    exact ⟨(a, o), rfl, ho⟩
  actualAction := m.actualAction
  actualOutcome := (m.actualAction, m.actualOutcome)
  actualPossible := ⟨rfl, m.actualPossible⟩

/-- If an untaken action `a` has distinct possible results `x` and `y`, test
“if `a` was taken, its result wasn't `x`” and “`a` wasn't taken.”
The chosen action can have arbitrarily many outcomes, since one of them
is the actual outcome. -/
public theorem beta_recording_action_iff (m : Menu Action Outcome) :
    Beta (recordAction m).NoChoiceByGuarantee ↔
      ∀ a, a ≠ m.actualAction → ∀ x y, m.possible a x → m.possible a y → x = y := by
  constructor
  · intro beta a untaken x y hx hy
    by_contra ne
    -- Other actions satisfy both p and p → q. For a itself we need just
    -- one possible result per claim, and it can be a different result.
    have survives (p : Action × Outcome → Prop) (o : Outcome) (ho : m.possible a o)
        (atA : p (a, o)) (other : ∀ b z, b ≠ a → p (b, z)) :
        (recordAction m).NoChoiceByGuarantee p := by
      refine ⟨other _ _ untaken.symm, ?_⟩
      rintro ⟨b, forces⟩
      by_cases same : b = a
      · subst b
        exact forces (a, o) ⟨rfl, ho⟩ atA
      obtain ⟨z, hz⟩ := m.hasOutcome b
      exact forces (b, z) ⟨rfl, hz⟩ (other b z same)
    let p : Action × Outcome → Prop := fun r => r.1 = a → r.2 ≠ x
    let q : Action × Outcome → Prop := fun r => r.1 ≠ a
    have hp := survives p y hy (fun _ eq => ne eq.symm) (fun _ _ h eq => (h eq).elim)
    have hpq := survives (fun r => p r → q r) x hx
      (fun h eq => h eq rfl) (fun _ _ h _ => h)
    exact (beta p q hp hpq).2 ⟨a, fun _ possible h => h possible.1⟩
  · intro unique
    apply beta_by_guarantee_of_refinement
    intro a excludes
    have untaken : a ≠ m.actualAction := by
      rintro rfl
      exact excludes (recordAction m).actualPossible
    obtain ⟨o, ho⟩ := m.hasOutcome a
    exact ⟨(a, o), ⟨rfl, ho⟩, a, fun _ hz => Prod.ext hz.1 (unique a untaken _ _ hz.2 ho)⟩

/--
info: 'Ex.FreeWill.Transfer.beta_recording_action_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms beta_recording_action_iff

end Ex.FreeWill.Transfer
