module

public import Ex.FreeWill.Revision.Main
public import Mathlib.Topology.Compactness.Compact

/-!
# When individual refutations cover the family

Suppose the family of revisions is compact and every discrepancy persists on an
open neighborhood of the version producing it. Each version having a discrepancy
then suffices to rule them all out with one finite test. This includes finite lists
with the discrete topology, but does not require a finite number of revisions.

## Main statements

* `compact_test_iff` applies the finite subcover property to the sets exposed by each question.
-/

namespace Ex.FreeWill.Revision

open Evidence

/-- A finite experiment under these conditions exists exactly when every proposed
version differs from the deterministic benchmark somewhere. -/
public theorem compact_test_iff {H T O : Type*} [TopologicalSpace H] [CompactSpace H]
    (base : T → O) (rival : H → T → O)
    (persists : ∀ t, IsOpen {i | rival i t ≠ base t}) :
    (∃ plan : Plan T O Bool, verdict base plan = true ∧ ∀ i, verdict (rival i) plan = false) ↔
      ∀ i, ∃ t, rival i t ≠ base t := by
  rw [finite_test_iff]
  constructor
  · rintro ⟨_, exposes⟩ i
    obtain ⟨t, _, mismatch⟩ := exposes i
    exact ⟨t, mismatch⟩
  · intro differs
    have cover : Set.univ ⊆ ⋃ t, {i | rival i t ≠ base t} :=
      fun i _ => Set.mem_iUnion.mpr (differs i)
    obtain ⟨tests, enough⟩ := isCompact_univ.elim_finite_subcover _ persists cover
    refine ⟨tests, fun i => ?_⟩
    obtain ⟨t, mem, diff⟩ := Set.mem_iUnion₂.mp (enough (Set.mem_univ i))
    exact ⟨t, mem, diff⟩

/--
info: 'Ex.FreeWill.Revision.compact_test_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compact_test_iff

end Ex.FreeWill.Revision
