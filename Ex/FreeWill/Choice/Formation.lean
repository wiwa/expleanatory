module

public import Ex.FreeWill.Authorship.Origin
public import Mathlib.Logic.Function.Basic

/-!
# Where does new information enter a decision?

Decompose a proposed contribution into parts, with dependencies ending at the choice.
Each part can use the values of its parents and a local input. This can include a fresh
random draw, a fixed prior fact or a proposed exercise of agency. What counts as outside
the person's control is a separate hypothesis.

## Main statements

* `FromInputs.fixed` derives global determination from local rules and well-foundedness.
* `FromInputs.first_difference` traces a particular disagreement to an input that differs
  despite agreement at all its immediate parents.
* `cyclic_copies_leave_bit_open` shows why local rules alone need not give a unique solution.
-/

namespace Ex.FreeWill.Choice

universe u v w z

variable {Part : Type u} {Run : Type v} {Value : Part → Type w} {Input : Part → Type z}
  {before : Part → Part → Prop}
  {value : (i : Part) → Run → Value i} {input : (i : Part) → Run → Input i}

/-- The local input and parent values determine the value of each part.
Only comparisons between admissible runs are needed. Use a constant input for
a deterministic operation on its parents. -/
@[expose] public def FromInputs (before : Part → Part → Prop)
    (value : (i : Part) → Run → Value i) (input : (i : Part) → Run → Input i) : Prop :=
  ∀ i x y, input i x = input i y →
    (∀ j, before j i → value j x = value j y) → value i x = value i y

/-- If the outside inputs include every local input, fixing them fixes every part.
The result permits dependent draws and makes no distributional assumption. -/
public theorem FromInputs.fixed {U : Type*} {outside : Run → U}
    (localRule : FromInputs before value input) (founded : WellFounded before)
    (covered : ∀ i, Function.FactorsThrough (input i) outside) :
    ∀ i, Function.FactorsThrough (value i) outside := by
  intro i x y same
  induction i using founded.induction with
  | h i earlier => exact localRule i x y (covered i same) earlier

/-- Follow a chain of differing parts from the target to one whose parents agree.
The rule at that first difference forces its local input to differ. There may be other
such paths, and the dependency relation alone does not establish causation. -/
public theorem FromInputs.first_difference (localRule : FromInputs before value input)
    (founded : WellFounded before) {target : Part} {x y : Run}
    (change : value target x ≠ value target y) :
    ∃ first, input first x ≠ input first y ∧ value first x ≠ value first y ∧
      (∀ j, before j first → value j x = value j y) ∧
      Authorship.Ancestry before (fun i => value i x ≠ value i y) first target := by
  classical
  let differs := fun i => value i x ≠ value i y
  have casesAt (i) (_ : differs i) :
      (∀ j, before j i → ¬ differs j) ∨ ∃ j, before j i ∧ differs j := by
    by_cases earlier : ∃ j, before j i ∧ differs j
    · exact Or.inr earlier
    · exact Or.inl fun j edge diff => earlier ⟨j, edge, diff⟩
  obtain ⟨first, origin, chain⟩ :=
    Authorship.qualifying_origin_of_cases founded casesAt target change
  have parents : ∀ j, before j first → value j x = value j y :=
    fun j edge => not_not.mp (origin.2 j edge)
  exact ⟨first, fun same => origin.1 (localRule first x y same parents), origin.1, parents, chain⟩

/-- Each of two bits copies the other, with no fresh input. Both all-false and all-true
solve those equations. The equations say nothing about which solution occurs. -/
public theorem cyclic_copies_leave_bit_open :
    let before := fun i j : Bool => i ≠ j
    let value := fun _ bit : Bool => bit
    let input := fun _ _ : Bool => ()
    let outside := fun _ : Bool => ()
    FromInputs before value input ∧ ¬ WellFounded before ∧
      (∀ i, Function.FactorsThrough (input i) outside) ∧
      ∀ i, ¬ Function.FactorsThrough (value i) outside := by
  intro before value input outside
  have rule : FromInputs before value input :=
    fun i _ _ _ parents => parents (!i) (by cases i <;> decide)
  have fixed : ∀ i, Function.FactorsThrough (input i) outside := fun _ _ _ _ => rfl
  have openBit (i) : ¬ Function.FactorsThrough (value i) outside :=
    fun h => Bool.false_ne_true (h (a := false) (b := true) rfl)
  exact ⟨rule, fun wf => openBit false (rule.fixed wf fixed false), fixed, openBit⟩

/-- info: 'Ex.FreeWill.Choice.FromInputs.fixed' does not depend on any axioms -/
#guard_msgs in
#print axioms FromInputs.fixed

/--
info: 'Ex.FreeWill.Choice.FromInputs.first_difference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FromInputs.first_difference

/-- info: 'Ex.FreeWill.Choice.cyclic_copies_leave_bit_open' does not depend on any axioms -/
#guard_msgs in
#print axioms cyclic_copies_leave_bit_open

end Ex.FreeWill.Choice
