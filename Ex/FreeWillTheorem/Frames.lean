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

In each candidate frame, any earlier data that determine either response
must distinguish the same two runs. Their settings and background agree.
Which earlier data count as part of the response process is left open.

## Main statements

* `both_vary_of_earlier_preservation` uses the two frame orders to find
  one matching pair of settings where both answers can change.
* `neither_determined_of_match_agreement` only requires agreement of
  the earlier data on matching settings at the chosen background.
* `earlier_difference_if_determined` witnesses an earlier difference in
  every frame that determines the response.
* `no_determination_without_earlier_difference` excludes each such frame
  when the named inputs suffice for its prior data.
* `alice_not_determined_of_forced_agreement` instead compares only forced
  responses on matches and states setting coverage separately.
  `no_determination_with_forced_locality` applies this to all frames when
  the comparisons are available even off matches.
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

/-- The two frame orders license separate changes of setting. The resulting
pair of runs is independent of which frame or earlier data we later test. -/
public theorem both_vary_of_earlier_preservation (e : Experiment Run) (schedule : Schedule)
    (background : Run → H) (actual : Run) (twin : e.Twin)
    (preserved : e.EarlierResponsePreserved schedule background (background actual)) :
    ∃ r s, e.SameMatchAt background (background actual) r s ∧
      e.alice r ≠ e.alice s ∧ e.bob r ≠ e.bob s := by
  obtain ⟨aFirst, ha⟩ := (spacelike_orders _ _ schedule.separatedA).1
  obtain ⟨bFirst, hb⟩ := (spacelike_orders _ _ schedule.separatedB).1
  exact e.both_vary_on_a_match background actual twin (preserved.2 bFirst hb)
    (preserved.1 aFirst ha)

/-- Apply this separately to either side's candidate data. The data can vary
arbitrarily off matches and at other backgrounds. -/
public theorem neither_determined_of_match_agreement (e : Experiment Run) (schedule : Schedule)
    (background : Run → H) (actual : Run) (twin : e.Twin)
    (preserved : e.EarlierResponsePreserved schedule background (background actual))
    (prior : Boost → Run → Data) (f : Boost)
    (noExtra : ∀ r s, e.SameMatchAt background (background actual) r s → prior f r = prior f s) :
    ¬ Function.FactorsThrough e.alice (prior f) ∧ ¬ Function.FactorsThrough e.bob (prior f) := by
  obtain ⟨r, s, same, diffA, diffB⟩ :=
    e.both_vary_of_earlier_preservation schedule background actual twin preserved
  have equal := noExtra r s same
  exact ⟨fun fixes => diffA (fixes equal), fun fixes => diffB (fixes equal)⟩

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
  obtain ⟨r, s, ⟨hr, hs, ctxEq, rayEq, _⟩, diffA, _⟩ :=
    e.both_vary_of_earlier_preservation schedule background actual twin preserved
  exact ⟨r, s, hr, hs, ctxEq, rayEq, fun same => diffA (determined same), diffA⟩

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

/-- Comparing only forced answers costs us the conclusion about Bob.
Neither the comparisons nor the restriction on the candidate record need
extend to settings with no common axis. -/
public theorem alice_not_determined_of_forced_agreement (e : Experiment Run)
    (schedule : Schedule) (background : Run → H) (h : H) (twin : e.Twin)
    (coverage : e.CoversMatches background h)
    (aliceFirst : ∀ v : Boost, boostTime v schedule.responseA < boostTime v schedule.settingB →
      e.LocalOnForcedMatches background h e.alice e.context)
    (bobFirst : ∀ v : Boost, boostTime v schedule.responseB < boostTime v schedule.settingA →
      e.LocalOnForcedMatches background h e.bob e.ray)
    (priorA : Boost → Run → Data) (f : Boost)
    (noExtra : ∀ r s, e.SameMatchAt background h r s → priorA f r = priorA f s) :
    ¬ Function.FactorsThrough e.alice (priorA f) := by
  obtain ⟨a, ha⟩ := (spacelike_orders _ _ schedule.separatedA).1
  obtain ⟨b, hb⟩ := (spacelike_orders _ _ schedule.separatedB).1
  obtain ⟨r, s, same, diffA⟩ := e.alice_varies_on_a_match background h twin coverage
    (aliceFirst a ha) (bobFirst b hb)
  exact fun fixes => diffA (fixes (noExtra r s same))

/-- The all-settings comparisons in this version imply the match-only
conditions separately for each candidate frame. -/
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
  intro f
  refine e.alice_not_determined_of_forced_agreement schedule background h twin coverage
    (fun v hv => (aliceFirst v hv).on_matches) (fun v hv => (bobFirst v hv).on_matches)
    priorA f ?_
  rintro r s ⟨hr, hs, ctxEq, rayEq, _⟩
  exact noExtra f r s hr hs ctxEq rayEq

/--
info: 'Ex.FreeWillTheorem.Experiment.alice_not_determined_of_forced_agreement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms alice_not_determined_of_forced_agreement

/--
info: 'Ex.FreeWillTheorem.Experiment.both_vary_of_earlier_preservation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms both_vary_of_earlier_preservation

/--
info: 'Ex.FreeWillTheorem.Experiment.neither_determined_of_match_agreement' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms neither_determined_of_match_agreement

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
