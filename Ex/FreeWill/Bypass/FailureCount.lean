module

public import Ex.FreeWill.Bypass.Feedback
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Fintype.Pi

import Mathlib.Data.Fintype.BigOperators

/-!
# Failure counts under a bounded draw budget

There are `2 ^ budget` binary prefixes of the specified length. Every plan within that budget
fails to submit the target on the all-opposite prefix. The retry-until-target plan fails on exactly
that prefix. When the prefixes are equiprobable, the optimal failure probability is `1 / 2 ^ budget`.
Here failure includes cancellation or submission of a different order.

## Main statements

* `binary_prefix_count`
* `every_bounded_plan_has_failing_prefix`
* `retry_has_exactly_one_failing_prefix`
* `retry_minimizes_failing_prefixes`
-/

namespace Ex.FreeWill.Bypass.Feedback

/-- The suffix here is used only to run the plan as a function on streams.
The bounded failure result never needs to inspect the suffix. -/
@[expose] public def extendPrefix {budget : Nat} (drawPrefix : Fin budget → Bool) (i : Nat) : Bool :=
  if inRange : i < budget then drawPrefix ⟨i, inRange⟩ else false

/-- The canonical extension and the original stream give the same submission for any plan
within the prefix budget. -/
public theorem run_eq_run_on_prefix (plan : Plan) (remembered : Option Bool) (bits : Nat → Bool)
    {budget : Nat} (bounded : plan.drawBound ≤ budget) :
    plan.run remembered (extendPrefix (fun i : Fin budget => bits i.val)) = plan.run remembered bits := by
  apply plan.run_eq_of_agrees_before_bound
  intro i drawsRemaining
  simp [extendPrefix, Nat.lt_of_lt_of_le drawsRemaining bounded]

/-- Prefixes on which the plan fails to submit the requested order. This count models a plan
with worst-case draw bound at most the length of the prefix. -/
@[expose] public def failingPrefixes (plan : Plan) (target : Bool) (budget : Nat) :
    Finset (Fin budget → Bool) :=
  Finset.univ.filter fun drawPrefix => plan.run none (extendPrefix drawPrefix) ≠ some target

/-- There are exactly `2 ^ budget` length-`budget` binary prefixes. -/
public theorem binary_prefix_count (budget : Nat) : Fintype.card (Fin budget → Bool) = 2 ^ budget := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]

/-- With a bounded draw count, even an adaptive plan fails on the prefix made entirely of the
opposite result. For fair independent draws this gives a lower bound on the failure probability. -/
public theorem every_bounded_plan_has_failing_prefix (plan : Plan) (target : Bool) (budget : Nat)
    (bounded : plan.drawBound ≤ budget) : 0 < (failingPrefixes plan target budget).card := by
  apply Finset.card_pos.mpr
  refine ⟨fun _ => !target, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
  intro submitted
  obtain ⟨i, beforeBound, hit⟩ := seenWithin_iff_exists_lt.mp
    (plan.submission_requires_hit target _ submitted)
  have inside := Nat.lt_of_lt_of_le beforeBound bounded
  simp [extendPrefix, inside] at hit

/-- Retrying until the target matches the lower bound: the only failing prefix is the one
with all draws opposite to the target. -/
public theorem retry_has_exactly_one_failing_prefix (target : Bool) (budget : Nat) :
    (failingPrefixes (retryUntil target budget) target budget).card = 1 := by
  have onlyOpposite : failingPrefixes (retryUntil target budget) target budget =
      {fun _ => !target} := by
    ext drawPrefix
    simp only [failingPrefixes, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ne_eq, retry_submits_iff_seen, seenWithin_iff_exists_lt]
    constructor
    · intro misses
      funext i
      have miss : drawPrefix i ≠ target := fun eq =>
        misses ⟨i.val, i.isLt, by simpa [extendPrefix, i.isLt] using eq⟩
      cases target <;> cases value : drawPrefix i <;> simp_all
    · rintro rfl ⟨i, inside, hit⟩
      simp [extendPrefix, inside] at hit
  simp [onlyOpposite]

/-- Retry is itself within the budget and attains the smallest failure count among plans
with that draw bound. -/
public theorem retry_minimizes_failing_prefixes (plan : Plan) (target : Bool) (budget : Nat)
    (bounded : plan.drawBound ≤ budget) :
    (retryUntil target budget).drawBound ≤ budget ∧
      (failingPrefixes (retryUntil target budget) target budget).card ≤
        (failingPrefixes plan target budget).card := by
  refine ⟨(retry_drawBound target budget).le, ?_⟩
  rw [retry_has_exactly_one_failing_prefix]
  exact every_bounded_plan_has_failing_prefix plan target budget bounded

/--
info: 'Ex.FreeWill.Bypass.Feedback.binary_prefix_count' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms binary_prefix_count

/--
info: 'Ex.FreeWill.Bypass.Feedback.every_bounded_plan_has_failing_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms every_bounded_plan_has_failing_prefix

/--
info: 'Ex.FreeWill.Bypass.Feedback.retry_has_exactly_one_failing_prefix' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retry_has_exactly_one_failing_prefix

/--
info: 'Ex.FreeWill.Bypass.Feedback.retry_minimizes_failing_prefixes' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retry_minimizes_failing_prefixes

end Ex.FreeWill.Bypass.Feedback
