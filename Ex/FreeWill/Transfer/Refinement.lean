module

public import Ex.FreeWill.Transfer.Rules
public import Mathlib.Data.Set.Finite.Basic

/-!
# Which actions can break Rule Beta?

An action that rules out the actual outcome may still leave several outcomes open.
Can some action guarantee one of those outcomes on its own? The action giving
the guarantee can be different from the original one.

## Main statements

* `beta_by_guarantee_of_refinement` proves Beta if this is always possible.
* `beta_by_guarantee_iff` proves the converse when each action that rules out
  the actual outcome has finitely many outcomes. There can be infinitely many actions.
-/

namespace Ex.FreeWill.Transfer

variable {Action Outcome : Type*}

/-- An action ruling out the actual outcome can be narrowed down to a single
outcome by choosing an available action, possibly the very same one. -/
@[expose] public def HasGuaranteedRefinements (m : Menu Action Outcome) : Prop :=
  ∀ a, ¬ m.possible a m.actualOutcome →
    ∃ o, m.possible a o ∧ m.CanGuarantee (· = o)

/-- If an action guaranteed the falsity of `q`, forcing one of its outcomes
would guarantee the falsity of either `p` or `p → q`. -/
public theorem beta_by_guarantee_of_refinement (m : Menu Action Outcome)
    (refines : HasGuaranteedRefinements m) : Beta m.NoChoiceByGuarantee := by
  intro p q hp himp
  have actual := himp.1 hp.1
  refine ⟨actual, ?_⟩
  rintro ⟨a, refutes⟩
  obtain ⟨o, possible, b, single⟩ := refines a (fun h => refutes _ h actual)
  have cannotFail {r : Outcome → Prop} (hr : m.NoChoiceByGuarantee r) : ¬ ¬ r o :=
    fun fails => hr.2 ⟨b, fun x hx holds => fails ((single x hx) ▸ holds)⟩
  exact cannotFail himp fun imp => cannotFail hp fun holds => refutes o possible (imp holds)

/-- Agglomerate the separate claims that each outcome in a finite set did
not occur. The result says the agent could not force a visit to the set. -/
private lemma exclude_together (m : Menu Action Outcome) (agg : Agglomeration m.NoChoiceByGuarantee)
    (s : Set Outcome) (finite : s.Finite)
    (each : ∀ o ∈ s, m.NoChoiceByGuarantee (· ≠ o)) :
    m.NoChoiceByGuarantee (fun o => o ∉ s) := by
  induction s, finite using Set.Finite.induction_on with
  | empty =>
    refine ⟨Set.notMem_empty _, ?_⟩
    rintro ⟨a, forces⟩
    obtain ⟨o, possible⟩ := m.hasOutcome a
    exact forces o possible (Set.notMem_empty o)
  | @insert x s _ _ ih =>
    have one := each x (Set.mem_insert x s)
    have rest := ih fun o ho => each o (Set.mem_insert_of_mem x ho)
    apply noChoiceByGuarantee_mono m _ (agg _ _ one rest)
    exact fun _ h mem => (Set.mem_insert_iff.mp mem).elim h.1 h.2

/-- If no outcome of an action is individually guaranteed and the actual
outcome is excluded, the separate exclusions pass while their conjunction fails. -/
public theorem beta_by_guarantee_iff (m : Menu Action Outcome)
    (finite : ∀ a, ¬ m.possible a m.actualOutcome → {o | m.possible a o}.Finite) :
    Beta m.NoChoiceByGuarantee ↔ HasGuaranteedRefinements m := by
  refine ⟨?_, beta_by_guarantee_of_refinement m⟩
  intro beta a excludes
  by_contra none
  have each (o : Outcome) (ho : m.possible a o) : m.NoChoiceByGuarantee (· ≠ o) := by
    refine ⟨fun eq => excludes (eq.symm ▸ ho), ?_⟩
    rintro ⟨b, forces⟩
    exact none ⟨o, ho, b, fun x hx => not_not.mp (forces x hx)⟩
  have agg := (beta_iff_agglomeration _ (noChoiceByGuarantee_mono m)).mp beta
  have outside := exclude_together m agg _ (finite a excludes) each
  exact outside.2 ⟨a, fun _ possible missed => missed possible⟩

/--
info: 'Ex.FreeWill.Transfer.beta_by_guarantee_of_refinement' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms beta_by_guarantee_of_refinement

/--
info: 'Ex.FreeWill.Transfer.beta_by_guarantee_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms beta_by_guarantee_iff

end Ex.FreeWill.Transfer
