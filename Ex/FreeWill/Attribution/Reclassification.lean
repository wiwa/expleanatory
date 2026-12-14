module

public import Ex.FreeWill.Attribution.Changes

/-!
# When does a change of description preserve the verdict?

Keep the actual run and the domain of admissible comparisons. Change the proposed
personal and outside summaries. For a test independent of how the answer is calculated,
ask whether *every* decision passing under the old summaries passes under the new ones.
The binary tests used here are mathematical functions, with no claim of physical availability.

## Main statements

* `preserves_iff` characterizes preservation even when both summaries change.
  If credit is possible at all, the new personal summary must retain every old
  distinction from actuality. The new outside summary must allow each old contrast.
* `mixed_process_changes_credit` shows why fixing the product of deliberation
  and fixing just the credited inputs to deliberation give different tests.
-/

namespace Ex.FreeWill.Attribution

open Choice

variable {R A U B V : Type*} (a : R → A) (u : R → U) (b : R → B) (v : R → V) (actual : R)

/-- The first disjunct says that no answer could have passed the original test.
Otherwise each of the two requirements on the summaries is necessary.
One binary test records whether the old contribution changed. For each old contrast
another test differs from the actual decision on that run alone. -/
public theorem preserves_iff :
    (∀ d : R → Bool, ExactChoice d a u actual → ExactChoice d b v actual) ↔
    (∀ r, u r = u actual → a r = a actual) ∨
      (∀ r, b r = b actual → a r = a actual) ∧
      (∀ r, u r = u actual → a r ≠ a actual → v r = v actual) := by
  classical
  constructor
  · intro preserve
    by_cases fixed : ∀ r, u r = u actual → a r = a actual
    · exact Or.inl fixed
    push Not at fixed
    obtain ⟨r, same, diff⟩ := fixed
    right
    constructor
    · let test := fun x => decide (a x = a actual)
      have old : ExactChoice test a u actual :=
        ⟨⟨r, same, by simp [test, diff]⟩, fun x eq => by simp [test, eq]⟩
      intro x eq
      simpa [test] using (preserve test old).2 x eq
    · intro x equal other
      let test := fun y => decide (y = x)
      have ne : actual ≠ x := fun h => other (congrArg a h.symm)
      have old : ExactChoice test a u actual := by
        refine ⟨⟨x, equal, by simp [test, ne]⟩, fun y h => ?_⟩
        have away : y ≠ x := fun e => other (e ▸ h)
        simp [test, ne, away]
      obtain ⟨⟨y, kept, changed⟩, _⟩ := preserve test old
      have eq : y = x := by simpa [test, ne] using changed
      exact eq ▸ kept
  · rintro (fixed | ⟨retain, allow⟩) d old
    · obtain ⟨r, same, _, changed⟩ := old.witness
      exact absurd (fixed r same) changed
    · obtain ⟨r, same, diff, changed⟩ := old.witness
      exact ⟨⟨r, allow r same changed, diff⟩, fun x equal => old.2 x (retain x equal)⟩

/-- An independently credited input x combines with an outside bit y by exclusive or.
A further outside bit z gates the decision. Both descriptions allow all input pairs,
even after changing coordinates. The two verdicts diverge in both directions.
In particular, a changing first input on one path does not certify the guarantee. -/
public theorem mixed_process_changes_credit :
    let actual := (false, false, true)
    let raw := fun r : Bool × Bool × Bool => r.1
    let mixed := fun r : Bool × Bool × Bool => r.1 ^^ r.2.1
    let gate := fun f (r : Bool × Bool × Bool) => f r && r.2.2
    Function.Bijective (fun r => (mixed r, r.2)) ∧
      ExactChoice (gate mixed) mixed Prod.snd actual ∧
      ¬ ExactChoice (gate mixed) raw Prod.snd actual ∧
      ExactChoice (gate raw) raw Prod.snd actual ∧
      ¬ ExactChoice (gate raw) mixed Prod.snd actual := by
  intro actual raw mixed gate
  have inverse : Function.Involutive (fun r => (mixed r, r.2)) := by
    rintro ⟨x, y, z⟩
    cases x <;> cases y <;> rfl
  refine ⟨inverse.bijective, ⟨⟨(true, false, true), rfl, by decide⟩, ?_⟩,
    fun yes => Bool.false_ne_true (yes.2 (false, true, true) rfl).symm,
    ⟨⟨(true, false, true), rfl, by decide⟩, ?_⟩,
    fun yes => Bool.false_ne_true (yes.2 (true, true, true) rfl).symm⟩
  · intro x same
    change mixed x = false at same
    simp only [gate, same, Bool.false_and]
    rfl
  · intro x same
    change raw x = false at same
    simp only [gate, same, Bool.false_and]
    rfl

/--
info: 'Ex.FreeWill.Attribution.preserves_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms preserves_iff

/--
info: 'Ex.FreeWill.Attribution.mixed_process_changes_credit' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms mixed_process_changes_credit

end Ex.FreeWill.Attribution
