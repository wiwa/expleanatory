module

public import Ex.FreeWill.Evidence.Protocol

/-!
# An experiment that detects a disagreement

A prescribed record gives a yes-or-no test. Ask the questions in order and report
yes just when all the observations match. This assumes exact comparisons on the
recorded observation type. It is an existence result with no computability claim.

## Main statements

* `confirm_probability` realizes the likelihood of any finite record as the chance
  that a specified plan reports yes.
-/

namespace Ex.FreeWill.Evidence

open scoped ENNReal Classical

variable {T O : Type*}

/-- Follow a record from oldest to newest, then continue if every response matched. -/
@[expose] public noncomputable def follow : Record T O → Plan T O Bool → Plan T O Bool
  | [], next => next
  | (t, expected) :: h, next =>
    follow h (.ask t fun o => if o = expected then next else .report false)

private theorem follow_step (p : Law T O) (h : Record T O) (t : T) (expected : O)
    (next : Plan T O Bool) :
    (Plan.run p h (.ask t fun o => if o = expected then next else .report false)) true =
      p h t expected * next.run p ((t, expected) :: h) true := by
  rw [Plan.run, PMF.bind_apply, tsum_eq_single expected]
  · simp only [↓reduceIte]
  · intro o diff
    simp [diff, Plan.run]

private theorem follow_probability (p : Law T O) (h : Record T O) (next : Plan T O Bool) :
    (follow h next).run p [] true = likelihood p h * next.run p h true := by
  induction h generalizing next with
  | nil => simp only [follow, likelihood, one_mul]
  | cons e h ih =>
    rw [follow, ih, follow_step, likelihood, mul_assoc]

/-- The report says exactly whether the prescribed responses occurred. -/
@[expose] public noncomputable def confirm (h : Record T O) : Plan T O Bool :=
  follow h (.report true)

/-- This test uses no unknown feature of the hypothesized source.
A disagreement in record likelihoods therefore has a witness in the test language. -/
public theorem confirm_probability (p : Law T O) (h : Record T O) :
    (confirm h).run p [] true = likelihood p h := by
  rw [confirm, follow_probability, Plan.run, PMF.pure_apply_self, mul_one]

/--
info: 'Ex.FreeWill.Evidence.confirm_probability' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms confirm_probability

end Ex.FreeWill.Evidence
