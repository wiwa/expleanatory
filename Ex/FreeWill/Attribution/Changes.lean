module

public import Ex.FreeWill.Choice.Main

/-!
# What would have to change?

For each admissible comparison with the actual decision, ask which inputs differ.
Even a proponent who offers no type of values for a primitive input can answer that question.
The proposed classification of each input applies throughout these comparisons.
No independence, distribution or prior act of choosing the input is assumed.

## Main statements

* `exact_iff_changes` recovers the strong test from comparisons whenever the two
  lists of changes capture sameness of the personal and remaining inputs at the actual run.
  `exact_iff_on_alternatives` requires this only on runs giving a different decision.
* `Settles.mono` explains why enlarging the list credited to the person can only help
  on this reading, for a fixed list of changes and a fixed set of admissible runs.
-/

namespace Ex.FreeWill.Attribution

universe u v w

variable {Run : Type u} {Decision : Type v} {Input : Type w}

/-- Some alternative changes only credited inputs. Every alternative changes at least
one credited input. An alternative here means a run with different decision content. -/
@[expose] public def Settles (answer : Run → Decision) (actual : Run)
    (changed : Run → Input → Prop) (credit : Input → Prop) : Prop :=
  (∃ r, answer r ≠ answer actual ∧ ∀ i, changed r i → credit i) ∧
    ∀ r, answer r ≠ answer actual → ∃ i, changed r i ∧ credit i

variable {answer : Run → Decision} {actual : Run} {changed : Run → Input → Prop}
  {credit : Input → Prop}

variable {A U : Type*} {personal : Run → A} {outside : Run → U}

/-- Only comparisons on which the decision differs are needed for this particular
answer rule. This can be weaker than preserving the entire input description. -/
public theorem exact_iff_on_alternatives
    (samePersonal : ∀ r, answer r ≠ answer actual →
      (personal r = personal actual ↔ ∀ i, changed r i → ¬ credit i))
    (sameOutside : ∀ r, answer r ≠ answer actual →
      (outside r = outside actual ↔ ∀ i, changed r i → credit i)) :
    Choice.ExactChoice answer personal outside actual ↔ Settles answer actual changed credit := by
  constructor
  · rintro ⟨⟨r, same, different⟩, fixed⟩
    refine ⟨⟨r, different, (sameOutside r different).mp same⟩, fun s diff => ?_⟩
    by_contra missing
    exact diff (fixed s ((samePersonal s diff).mpr fun i change own => missing ⟨i, change, own⟩))
  · rintro ⟨⟨r, different, only⟩, all⟩
    refine ⟨⟨r, (sameOutside r different).mpr only, different⟩, fun s same => ?_⟩
    by_contra diff
    obtain ⟨i, change, own⟩ := all s diff
    exact (samePersonal s diff).mp same i change own

/-- Read the two groups of inputs through any summaries that preserve exactly
the indicated comparisons with the actual run. No information about pairs of
nonactual runs is needed. The premises leave classification and coverage open. -/
public theorem exact_iff_changes
    (samePersonal : ∀ r, personal r = personal actual ↔ ∀ i, changed r i → ¬ credit i)
    (sameOutside : ∀ r, outside r = outside actual ↔ ∀ i, changed r i → credit i) :
    Choice.ExactChoice answer personal outside actual ↔ Settles answer actual changed credit :=
  exact_iff_on_alternatives (fun r _ => samePersonal r) (fun r _ => sameOutside r)

/-- Enlarging credit preserves both requirements, including the very same witness.
This concerns reassignment of fixed inputs. Altering the comparisons can break it. -/
public theorem Settles.mono {more : Input → Prop} (h : Settles answer actual changed credit)
    (includeAll : ∀ i, credit i → more i) : Settles answer actual changed more := by
  obtain ⟨⟨r, different, only⟩, all⟩ := h
  refine ⟨⟨r, different, fun i change => includeAll i (only i change)⟩, fun s diff => ?_⟩
  obtain ⟨i, change, own⟩ := all s diff
  exact ⟨i, change, includeAll i own⟩

/--
info: 'Ex.FreeWill.Attribution.exact_iff_on_alternatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_iff_on_alternatives

/--
info: 'Ex.FreeWill.Attribution.exact_iff_changes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_iff_changes

/--
info: 'Ex.FreeWill.Attribution.Settles.mono' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms Settles.mono

end Ex.FreeWill.Attribution
