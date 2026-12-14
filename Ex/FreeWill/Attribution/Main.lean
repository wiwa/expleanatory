module

public import Ex.FreeWill.Attribution.Changes

/-!
# Which attributions survive a change of definition?

A speaker accepts some examples as the person's own inputs and rejects others.
A rule must rely on the same evidence in the examples and in the decision under review.
It can classify every other case however it likes. Consistency requires a fitting rule.
See `Choice.Commitments.rule_exists_iff` for the test and `Attribution.Examples` for instances.

## Main statements

* `settles_possible_iff` tests the most generous revision. Every alternative decision
  must change some input distinguishable from all rejected examples. One alternative
  must change only such inputs.
* `settles_forced_iff` tests the least generous revision. The same requirements must
  already hold using only inputs that match an accepted example.

These are bounds on an inference from declared judgments. Crediting a datum
as personal requires an argument outside this theorem.
-/

namespace Ex.FreeWill.Attribution

open Choice

universe u v w x y

variable {Case : Type u} {Evidence : Type v} {Run : Type w} {Decision : Type x} {Input : Type y}

/-- The smallest classification compelled by the positive examples. -/
@[expose] public def required (tests : Commitments Case) (observe : Case → Evidence)
    (e : Evidence) : Prop :=
  ∃ c, tests.accept c ∧ observe c = e

/-- The largest classification consistent with the negative examples taken alone. -/
@[expose] public def unopposed (tests : Commitments Case) (observe : Case → Evidence)
    (e : Evidence) : Prop :=
  ∀ c, tests.reject c → observe c ≠ e

variable {tests : Commitments Case} {observe : Case → Evidence}

/-- Fit all examples exactly when the rule lies between the two bounds. -/
public theorem fits_iff_bounds (rule : Evidence → Prop) :
    tests.Fits (rule ∘ observe) ↔
      (∀ e, required tests observe e → rule e) ∧
      (∀ e, rule e → unopposed tests observe e) := by
  constructor
  · rintro ⟨yes, no⟩
    refine ⟨?_, fun e accepts c rejects same =>
      no c rejects (same.symm ▸ accepts : rule (observe c))⟩
    rintro _ ⟨c, accepts, rfl⟩
    exact yes c accepts
  · rintro ⟨lower, upper⟩
    exact ⟨fun c h => lower _ ⟨c, h, rfl⟩, fun c h owns => upper _ owns c h rfl⟩

private theorem ordered (consistent : ∃ rule, tests.Fits (rule ∘ observe)) :
    ∀ e, required tests observe e → unopposed tests observe e := by
  obtain ⟨rule, fit⟩ := consistent
  obtain ⟨lo, hi⟩ := (fits_iff_bounds rule).mp fit
  exact fun e h => hi e (lo e h)

variable (consistent : ∃ rule, tests.Fits (rule ∘ observe))
  (answer : Run → Decision) (actual : Run) (changed : Run → Input → Prop)
  (record : Input → Evidence)

include consistent

/-- Some revision works precisely when crediting everything except matches to negative
examples works. The same rule must work on all comparisons simultaneously. -/
public theorem settles_possible_iff :
    (∃ rule, tests.Fits (rule ∘ observe) ∧ Settles answer actual changed (rule ∘ record)) ↔
      Settles answer actual changed (unopposed tests observe ∘ record) := by
  constructor
  · rintro ⟨rule, fits, settles⟩
    exact settles.mono fun i => ((fits_iff_bounds rule).mp fits).2 (record i)
  · exact fun h => ⟨_, (fits_iff_bounds _).mpr ⟨ordered consistent, fun _ => id⟩, h⟩

/-- Every fitting revision works precisely when the positive examples suffice on their own.
A coherent but silent rule cannot earn a forced verdict by vacuity. -/
public theorem settles_forced_iff :
    (∀ rule, tests.Fits (rule ∘ observe) → Settles answer actual changed (rule ∘ record)) ↔
      Settles answer actual changed (required tests observe ∘ record) := by
  constructor
  · exact fun h => h _ ((fits_iff_bounds _).mpr ⟨fun _ => id, ordered consistent⟩)
  · exact fun h rule fits => h.mono fun i => ((fits_iff_bounds rule).mp fits).1 (record i)

/--
info: 'Ex.FreeWill.Attribution.fits_iff_bounds' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms fits_iff_bounds

/--
info: 'Ex.FreeWill.Attribution.settles_possible_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms settles_possible_iff

/--
info: 'Ex.FreeWill.Attribution.settles_forced_iff' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in
#print axioms settles_forced_iff

end Ex.FreeWill.Attribution
