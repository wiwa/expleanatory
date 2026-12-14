module

public import Ex.FreeWill.Settling.FirstDifference
public import Ex.FreeWill.Settling.Replay

import Ex.FreeWill.Authorship.Main

/-!
# Exact settlement and its origin

Take two action records and a menu compatible with a fixed replay history.
The model supplies the records, the menu of available actions, and the designations of control.
If the recorded controlled actions guarantee different outcomes, those actions differ and the
replay admits both outcomes. Compatibility checks the menu's outcome support at that history.
Under a well-founded dependency order the controlled difference must reach a stage with no
earlier controlled difference. Predecessor agreement concerns the recorded actions.
Earlier uncontrolled variation may still be present.

The no-go result applies when every controlled difference must inherit an earlier controlled
difference. A direct exercise of agency at the first differing stage would reject that premise.
An agent can influence an outcome's probability or contribute to bringing it about without
guaranteeing it. The theorems test the exact and wholly derivative reading of settlement.

## Main statements

* `distinct_guarantees_require_first_controlled_difference`
* `guarantees_agree_of_inherited_controlled_differences`

Franklin examines the analogous regress for antecedent ensurance, including the distinction
between having a guarantee available and exercising it in the actual choice.
[Farewell to the Luck (and Mind) Argument, §6](https://doi.org/10.1007/s11098-010-9583-3)
-/

namespace Ex.FreeWill.Settling

universe u v w z

variable {Stage : Type u} {Action : Type v} {Outcome : Type w} {History : Type z}

/-- Distinct guarantees at the same history give replay alternatives and a first controlled action
difference among the stages on which the guaranteeing stage depends, including that stage itself.
Its predecessors either all agree or include an uncontrolled difference. -/
public theorem distinct_guarantees_require_first_controlled_difference
    (menu : Menu Action Outcome) {replay : Replay History Outcome} {history : History}
    (compatible : menu.CompatibleWithReplay replay history)
    {before : Stage → Stage → Prop} (founded : WellFounded before) (transitive : IsTrans Stage before)
    {controlled : Stage → Prop} {left right : Stage → Action} {last : Stage}
    (controlledLast : controlled last) {x y : Outcome}
    (guaranteesLeft : menu.Guarantees (left last) (· = x))
    (guaranteesRight : menu.Guarantees (right last) (· = y)) (different : x ≠ y) :
    replay.HasAlternatives history ∧ ∃ first, (first = last ∨ before first last) ∧
      FirstControlledDifference before controlled left right first ∧
      ((∃ earlier, before earlier first ∧ ¬ controlled earlier ∧ left earlier ≠ right earlier) ∨
        (∀ earlier, before earlier first → left earlier = right earlier)) := by
  have differentActions := menu.actions_ne_of_guarantees_ne guaranteesLeft guaranteesRight different
  obtain ⟨first, inScope, firstDifference⟩ :=
    exists_first_controlled_difference founded transitive controlledLast differentActions
  exact ⟨menu.replay_hasAlternatives_of_guarantees_ne compatible guaranteesLeft guaranteesRight different,
    first, inScope, firstDifference, earlier_uncontrolled_difference_or_agreement firstDifference⟩

/-- With wholly inherited controlled differences, two controlled runs cannot guarantee
different outcomes. The inheritance premise requires an earlier controlled difference for
every controlled difference, including the first candidate. -/
public theorem guarantees_agree_of_inherited_controlled_differences
    (menu : Menu Action Outcome) {before : Stage → Stage → Prop} (founded : WellFounded before)
    {controlled : Stage → Prop} {left right : Stage → Action} {last : Stage}
    (inherited : ∀ stage, controlled stage → left stage ≠ right stage →
      ∃ earlier, before earlier stage ∧ controlled earlier ∧ left earlier ≠ right earlier)
    (controlledLast : controlled last) {x y : Outcome}
    (guaranteesLeft : menu.Guarantees (left last) (· = x))
    (guaranteesRight : menu.Guarantees (right last) (· = y)) : x = y := by
  apply Classical.byContradiction
  intro different
  exact Authorship.not_qualifies_of_prior_authorship founded
    (qualifies := fun stage => controlled stage ∧ left stage ≠ right stage)
    (fun stage h => inherited stage h.1 h.2) last
    ⟨controlledLast, menu.actions_ne_of_guarantees_ne guaranteesLeft guaranteesRight different⟩

/--
info: 'Ex.FreeWill.Settling.distinct_guarantees_require_first_controlled_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms distinct_guarantees_require_first_controlled_difference

/--
info: 'Ex.FreeWill.Settling.guarantees_agree_of_inherited_controlled_differences' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms guarantees_agree_of_inherited_controlled_differences

end Ex.FreeWill.Settling
