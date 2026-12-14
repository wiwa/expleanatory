module

public import Ex.FreeWill.Authorship.Origin

/-!
# The prior-authorship regress

Suppose a choice qualifies as ultimately authored only if an earlier choice already qualifies.
With well-founded dependence, there can be no qualifying choice.
The result treats this reading of ultimate authorship as a premise.
The examples show that the premises can hold together and that each matters to the conclusion.

## Main statements

* `not_qualifies_of_prior_authorship`
* `qualifying_origin_of_cases` traces a given qualification to one with no qualifying predecessor.
* `regress_assumptions_are_satisfiable`
* `first_choice_can_qualify_without_prior_authorship`
* `integer_predecessors_allow_every_choice_to_qualify`

The philosophical motivation is Strawson's Basic Argument.
[Galen Strawson, *The Impossibility of Moral Responsibility*, §I](https://philosophy.as.uky.edu/sites/default/files/The%20Impossibility%20of%20Moral%20Responsibility%20-%20Galen%20Strawson.pdf)
-/

namespace Ex.FreeWill.Authorship

universe u

/-- Every qualifying choice has a qualifying predecessor according to the supplied relation. -/
@[expose] public def RequiresPriorAuthorship {Choice : Type u} (prior : Choice → Choice → Prop)
    (qualifies : Choice → Prop) : Prop :=
  ∀ current, qualifies current → ∃ earlier, prior earlier current ∧ qualifies earlier

/-- If dependence is well-founded and every qualifying choice needs a qualifying predecessor,
then no choice qualifies. -/
public theorem not_qualifies_of_prior_authorship {Choice : Type u} {prior : Choice → Choice → Prop}
    {qualifies : Choice → Prop} (founded : WellFounded prior)
    (requiresPrior : RequiresPriorAuthorship prior qualifies) (choice : Choice) :
    ¬ qualifies choice :=
  founded.induction (C := fun c => ¬ qualifies c) choice fun current earlierCannotQualify hCurrent => by
    obtain ⟨earlier, hPrior, hEarlier⟩ := requiresPrior current hCurrent
    exact earlierCannotQualify earlier hPrior hEarlier

private theorem twoChoicesWellFounded : WellFounded (α := Fin 2) (· < ·) :=
  InvImage.wf Fin.val Nat.lt_wfRel.wf

/-- A history containing two choices satisfies both regress assumptions when neither choice
qualifies as ultimately authored. -/
public theorem regress_assumptions_are_satisfiable :
    ∃ qualifies : Fin 2 → Prop, WellFounded (α := Fin 2) (· < ·) ∧
      RequiresPriorAuthorship (· < ·) qualifies :=
  ⟨fun _ => False, twoChoicesWellFounded, fun _ h => h.elim⟩

/-- With well-founded dependence, a first choice can qualify if prior authorship is dropped. -/
public theorem first_choice_can_qualify_without_prior_authorship :
    ∃ qualifies : Fin 2 → Prop, WellFounded (α := Fin 2) (· < ·) ∧ qualifies 0 ∧
      ¬ RequiresPriorAuthorship (· < ·) qualifies := by
  refine ⟨(· = 0), twoChoicesWellFounded, rfl, ?_⟩
  intro prior
  obtain ⟨earlier, hEarlier, _⟩ := prior 0 rfl
  exact Nat.not_lt_zero earlier.val hEarlier

/-- An unbounded past has a model in which all integer-indexed choices qualify and each has a
qualifying predecessor. The prior relation in this model fails well-foundedness. -/
public theorem integer_predecessors_allow_every_choice_to_qualify :
    RequiresPriorAuthorship (fun a b : Int => a < b) (fun _ => True) ∧
      ¬ WellFounded (α := Int) (· < ·) := by
  have prior : RequiresPriorAuthorship (fun a b : Int => a < b) (fun _ => True) := by
    intro current _
    exact ⟨current - 1, Int.sub_lt_self current (by decide), trivial⟩
  exact ⟨prior, fun founded => not_qualifies_of_prior_authorship founded prior 0 trivial⟩

/--
info: 'Ex.FreeWill.Authorship.not_qualifies_of_prior_authorship' does not depend on any axioms
-/
#guard_msgs in
#print axioms not_qualifies_of_prior_authorship

/--
info: 'Ex.FreeWill.Authorship.regress_assumptions_are_satisfiable' does not depend on any axioms
-/
#guard_msgs in
#print axioms regress_assumptions_are_satisfiable

/--
info: 'Ex.FreeWill.Authorship.first_choice_can_qualify_without_prior_authorship' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_choice_can_qualify_without_prior_authorship

/--
info: 'Ex.FreeWill.Authorship.integer_predecessors_allow_every_choice_to_qualify' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms integer_predecessors_allow_every_choice_to_qualify

end Ex.FreeWill.Authorship
