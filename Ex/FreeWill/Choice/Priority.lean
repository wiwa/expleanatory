module

public import Ex.FreeWill.Choice.Ordered

/-!
# A backup can hide which input supplied the decision

Two candidate mechanisms arbitrate between a personal contribution and a backup.
Each lets the higher-priority input suppress the other. We record which inputs fire
inside the mechanism. The only decision is whether either fires.
In both cases a false residual means that the backup is ready. The full table is
ordered in this residual. The table still loses the internal arbitration result.

## Main statements

* `same_response_different_priority` tests the but-for requirement in `Trial.Sensitive`.
* `constant_decision_can_have_personal_origin` tests the negative judgment itself.

Compare the preemption example in
[Halpern, *Actual Causality*, Example 2.3.3](https://www.cs.cornell.edu/home/halpern/papers/causalitybook-ch1-3.html).
-/

@[expose] public section

namespace Ex.FreeWill.Choice.Priority

/-- Given the personal signal and a backup inhibit signal, which two inputs fire?
The first component records the personal input. -/
abbrev Arbitration := Bool → Bool → Bool × Bool

/-- The backup fires only in the absence of the personal signal. -/
def personalFirst : Arbitration :=
  fun a inhibit => (a, !inhibit && !a)

/-- The personal input fires only when the backup is inhibited. -/
def backupFirst : Arbitration :=
  fun a inhibit => (a && inhibit, !inhibit)

/-- Both inputs request `true` in the actual run. Observe the decision at every pair
of inputs, abstracting away the internal firing pattern. -/
def trial (arbitrate : Arbitration) : Trial Unit Bool Bool Bool where
  program _ inputs :=
    let fired := arbitrate inputs.1 inputs.2
    fired.1 || fired.2
  history := ()
  source := true
  residual := false

/-- Even the whole ordered response and actual pair agree. The personal input fires only
in the first mechanism. Actual sensitivity and global source invariance both fail. -/
theorem same_response_different_priority :
    trial personalFirst = trial backupFirst ∧
      personalFirst true false = (true, false) ∧ backupFirst true false = (false, true) ∧
      (trial personalFirst).Ordered ∧ ¬ (trial personalFirst).Sensitive ∧
      ¬ (trial personalFirst).SourceInvariant := by
  have same : (trial personalFirst).program = (trial backupFirst).program := by
    funext _ inputs
    obtain ⟨a, inhibit⟩ := inputs
    cases a <;> cases inhibit <;> rfl
  refine ⟨?_, rfl, rfl, ?_, ?_, ?_⟩
  · exact congrArg (fun f => Trial.mk f () true false) same
  · intro a
    unfold IsLowerSet
    cases a <;> decide
  · rintro ⟨a, different⟩
    cases a <;> exact different rfl
  · intro invariant
    exact Bool.false_ne_true (invariant false true)

/-- Restrict the same mechanisms to a backup that is always ready. -/
def alwaysReady (arbitrate : Arbitration) : Trial Unit Bool Unit Bool where
  program _ inputs :=
    let fired := arbitrate inputs.1 false
    fired.1 || fired.2
  history := ()
  source := true
  residual := ()

/-- A negative judgment about a contrast is compatible with the personal input actually
firing and suppressing the backup. The other mechanism has the same constant answer
and the opposite firing pattern. -/
theorem constant_decision_can_have_personal_origin :
    (alwaysReady personalFirst).SourceInvariant ∧
      (∀ a, (alwaysReady personalFirst).response a () = true ∧
        (alwaysReady backupFirst).response a () = true) ∧
      personalFirst true false = (true, false) ∧ backupFirst true false = (false, true) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro a _
    cases a <;> rfl
  · intro a
    cases a <;> exact ⟨rfl, rfl⟩

/--
info: 'Ex.FreeWill.Choice.Priority.same_response_different_priority' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms same_response_different_priority

/--
info: 'Ex.FreeWill.Choice.Priority.constant_decision_can_have_personal_origin' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms constant_decision_can_have_personal_origin

end Ex.FreeWill.Choice.Priority
