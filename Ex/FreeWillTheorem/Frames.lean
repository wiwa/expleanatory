module

public import Ex.FreeWillTheorem.Spacetime
public import Ex.FreeWillTheorem.Forced

/-!
# A frame-relative result with explicit causal assumptions

The measurements have a fixed spacetime schedule. Lack of influence from a
later remote setting is expressed here as preservation of possible responses
at a fixed prior background. It is a different condition from equality of
observed marginal probabilities pooled over backgrounds, and an explicit assumption
in the reconstruction.

In a candidate frame, Alice's recorded response may depend on information
available before it. The theorem forces an earlier difference beyond what
both settings and the fixed background supply if the response is determined
by that information. The location of that difference within the response
process depends on which information the model includes.

## Main statements

* `earlier_difference_if_determined` witnesses an earlier difference in
  every frame that determines the response.
* `no_determination_without_earlier_difference` excludes each such frame
  when the named inputs suffice for its prior data.
* `no_determination_with_forced_locality` compares forced responses and
  states setting coverage separately.
-/

namespace Ex.FreeWillTheorem

/-- The recorded events at a fixed schedule and the two separations needed
to put each response before the other party's setting in some boost. -/
public structure Schedule where
  settingA : Event
  settingB : Event
  responseA : Event
  responseB : Event
  separatedA : Spacelike responseA settingB
  separatedB : Spacelike responseB settingA

namespace Experiment

variable {Run H Data : Type*}

/-- An earlier response retains each of its possible values at fixed background
and fixed local setting when the later remote setting is changed.
The two clauses can be invoked in separate boosts. -/
@[expose] public def EarlierResponsePreserved (e : Experiment Run) (schedule : Schedule)
    (background : Run → H) (h : H) : Prop :=
  (∀ v : Boost, boostTime v schedule.responseA < boostTime v schedule.settingB →
    e.CanChangeBob background h) ∧
  (∀ v : Boost, boostTime v schedule.responseB < boostTime v schedule.settingA →
    e.CanChangeAlice background h)

/-- Any frame in which earlier data determine Alice's response must distinguish
two runs sharing the actual background and both settings. No functional
hypothesis about Bob is needed under conditional support preservation. -/
public theorem earlier_difference_if_determined (e : Experiment Run) (schedule : Schedule)
    (background : Run → H) (actual : Run) (twin : e.Twin)
    (preserved : e.EarlierResponsePreserved schedule background (background actual))
    (priorA : Boost → Run → Data) (f : Boost)
    (determined : Function.FactorsThrough e.alice (priorA f)) :
    ∃ r s, background r = background actual ∧ background s = background actual ∧
      e.context r = e.context s ∧ e.ray r = e.ray s ∧
      priorA f r ≠ priorA f s ∧ e.alice r ≠ e.alice s := by
  obtain ⟨aFirst, ha⟩ := (spacelike_orders _ _ schedule.separatedA).1
  obtain ⟨bFirst, hb⟩ := (spacelike_orders _ _ schedule.separatedB).1
  have noFixed := e.no_alice_with_remote_changes background actual twin
    (preserved.2 bFirst hb) (preserved.1 aFirst ha)
  by_contra noWitness
  apply noFixed
  intro r s hr hs ctxEq rayEq
  by_contra different
  exact noWitness ⟨r, s, hr, hs, ctxEq, rayEq, fun same => different (determined same), different⟩

/-- In the absence of a prior difference beyond settings and background,
the recorded result cannot be a function of earlier data in any frame. -/
public theorem no_determination_without_earlier_difference (e : Experiment Run)
    (schedule : Schedule) (background : Run → H) (actual : Run) (twin : e.Twin)
    (preserved : e.EarlierResponsePreserved schedule background (background actual))
    (priorA : Boost → Run → Data)
    (noExtra : ∀ f, Function.FactorsThrough (priorA f)
      (fun r => (background r, e.context r, e.ray r))) :
    ∀ f, ¬ Function.FactorsThrough e.alice (priorA f) := by
  intro f determined
  obtain ⟨r, s, hr, hs, ctxEq, rayEq, different, _⟩ :=
    e.earlier_difference_if_determined schedule background actual twin preserved priorA f
      determined
  exact different (noExtra f (Prod.ext (hr.trans hs.symm) (Prod.ext ctxEq rayEq)))

/-- At a fixed background covering the matches, earlier forced values are
invariant under a later remote setting change. If the candidate frame's past
is fixed by that background and settings, Alice's response is not a function of it. -/
public theorem no_determination_with_forced_locality (e : Experiment Run)
    (schedule : Schedule) (background : Run → H) (h : H) (twin : e.Twin)
    (coverage : e.CoversMatches background h)
    (aliceFirst : ∀ v : Boost, boostTime v schedule.responseA < boostTime v schedule.settingB →
      e.LocalWhenForced background h e.alice e.context)
    (bobFirst : ∀ v : Boost, boostTime v schedule.responseB < boostTime v schedule.settingA →
      e.LocalWhenForced background h e.bob e.ray)
    (priorA : Boost → Run → Data)
    (noExtra : ∀ f r s, background r = h → background s = h →
      e.context r = e.context s → e.ray r = e.ray s → priorA f r = priorA f s) :
    ∀ f, ¬ Function.FactorsThrough e.alice (priorA f) := by
  obtain ⟨a, ha⟩ := (spacelike_orders _ _ schedule.separatedA).1
  obtain ⟨b, hb⟩ := (spacelike_orders _ _ schedule.separatedB).1
  intro f determined
  apply e.no_alice_with_forced_agreement background h twin coverage
    (aliceFirst a ha) (bobFirst b hb)
  exact fun r s hr hs ctxEq rayEq => determined (noExtra f r s hr hs ctxEq rayEq)

/--
info: 'Ex.FreeWillTheorem.Experiment.earlier_difference_if_determined'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms earlier_difference_if_determined

/--
info: 'Ex.FreeWillTheorem.Experiment.no_determination_without_earlier_difference'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_determination_without_earlier_difference

/--
info: 'Ex.FreeWillTheorem.Experiment.no_determination_with_forced_locality'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_determination_with_forced_locality

end Experiment
end Ex.FreeWillTheorem
