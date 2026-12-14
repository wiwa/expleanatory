module

public import Mathlib.Order.Defs.Unbundled

import Mathlib.Order.WellFounded

/-!
# Minimal controlled differences between two runs

The inputs are the actions recorded at stages in two continuations, a designation of which
stages count as controlled in the comparison, and a transitive, well-founded dependency order.
A controlled difference has a minimal controlled difference among its dependency predecessors or itself.
This use of “first” refers to the dependency order. Several minimal stages can exist.

## Main statements

* `exists_first_controlled_difference` locates one such stage.
* `earlier_uncontrolled_difference_or_agreement` separates an earlier uncontrolled
  difference from complete agreement among the predecessors.
-/

namespace Ex.FreeWill.Settling

universe u v

variable {Stage : Type u} {Action : Type v}

/-- The actions differ at this controlled stage, with agreement at every earlier controlled stage. -/
@[expose] public def FirstControlledDifference (before : Stage → Stage → Prop)
    (controlled : Stage → Prop) (left right : Stage → Action) (stage : Stage) : Prop :=
  controlled stage ∧ left stage ≠ right stage ∧
    ∀ earlier, before earlier stage → controlled earlier → left earlier = right earlier

/-- Below a controlled difference, some controlled difference has no earlier controlled difference. -/
public theorem exists_first_controlled_difference {before : Stage → Stage → Prop}
    (founded : WellFounded before) (transitive : IsTrans Stage before)
    {controlled : Stage → Prop} {left right : Stage → Action} {last : Stage}
    (controlledLast : controlled last) (differentLast : left last ≠ right last) :
    ∃ first, (first = last ∨ before first last) ∧
      FirstControlledDifference before controlled left right first := by
  classical
  let differences : Set Stage :=
    { stage | (stage = last ∨ before stage last) ∧ controlled stage ∧ left stage ≠ right stage }
  obtain ⟨first, hFirst, minimal⟩ := founded.has_min differences
    ⟨last, Or.inl rfl, controlledLast, differentLast⟩
  obtain ⟨inScope, controlledFirst, differentFirst⟩ := hFirst
  refine ⟨first, inScope, controlledFirst, differentFirst, ?_⟩
  intro earlier earlierBefore controlledEarlier
  by_contra earlierDiffers
  have earlierInScope : before earlier last := by
    rcases inScope with equal | precedes
    · exact equal ▸ earlierBefore
    · exact transitive.trans earlier first last earlierBefore precedes
  exact minimal earlier ⟨Or.inr earlierInScope, controlledEarlier, earlierDiffers⟩ earlierBefore

/-- At a first controlled difference, any earlier difference is uncontrolled in this comparison.
Either there is such an earlier difference or all predecessors agree. -/
public theorem earlier_uncontrolled_difference_or_agreement {before : Stage → Stage → Prop}
    {controlled : Stage → Prop} {left right : Stage → Action} {first : Stage}
    (hFirst : FirstControlledDifference before controlled left right first) :
    (∃ earlier, before earlier first ∧ ¬ controlled earlier ∧ left earlier ≠ right earlier) ∨
      (∀ earlier, before earlier first → left earlier = right earlier) := by
  classical
  by_cases h : ∃ earlier, before earlier first ∧ left earlier ≠ right earlier
  · obtain ⟨earlier, earlierBefore, earlierDiffers⟩ := h
    exact Or.inl ⟨earlier, earlierBefore, fun hc => earlierDiffers (hFirst.2.2 earlier earlierBefore hc),
      earlierDiffers⟩
  · exact Or.inr fun earlier earlierBefore =>
      Classical.byContradiction fun earlierDiffers => h ⟨earlier, earlierBefore, earlierDiffers⟩

/--
info: 'Ex.FreeWill.Settling.exists_first_controlled_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_first_controlled_difference

/--
info: 'Ex.FreeWill.Settling.earlier_uncontrolled_difference_or_agreement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms earlier_uncontrolled_difference_or_agreement

end Ex.FreeWill.Settling
