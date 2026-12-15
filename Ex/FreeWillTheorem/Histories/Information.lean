module

public import Ex.FreeWillTheorem.Histories.Before
public import Ex.FreeWillTheorem.Histories.Predictions

/-!
# What would the predictor's data reveal?

[Section 4(ii)](https://arxiv.org/pdf/0807.3286#page=7) distinguishes
information in an earlier half-space from information available to a
particle. Test any proposed summary of the record before Alice chooses.
Give the predictor that summary and her triple.

## Main statements

* `predictive_data_exclude_ray` finds a setting of Bob's that is possible
  with Alice's actual triple and answer but impossible with her predictor's
  data. The proof needs just one joint change condition for Alice.
* `Framewise.no_prediction_from_invariant_past` applies when the data
  come from events preceding Alice's choice in every frame. In this case
  separate changes in the two frames suffice.
-/

namespace Ex.FreeWillTheorem.History

variable {Run Data : Type*} {h : History Run} {f : Boost} {data : Run → Data}

/-- The excluded setting can depend on the data. The data may discard
arbitrary parts of the earlier record. Only their joint value is tested.
`TwoFrames.keep_bob` supplies the change condition in any chosen frame. -/
public theorem predictive_data_exclude_ray (twin : h.experiment.Twin) (free : h.Framewise)
    (change : ∀ r, h.experiment.CanChangeAlice (h.past f h.schedule.settingA)
      (h.past f h.schedule.settingA r))
    (early : Function.FactorsThrough data (h.past f h.schedule.settingA))
    (predicts : h.experiment.LocalAlice data) (base : Run) :
    ∃ w, (∃ r, h.experiment.ray r = w ∧ h.experiment.context r = h.experiment.context base ∧
      h.experiment.alice r = h.experiment.alice base) ∧
      ∀ r, h.experiment.ray r = w → data r ≠ data base := by
  have keep (r : Run) : h.experiment.CanChangeAlice data (data r) := by
    intro s same ctx
    obtain ⟨t, past, tc, tw, tb⟩ := change s s rfl ctx
    exact ⟨t, (early past).trans same, tc, tw, tb⟩
  obtain ⟨rule, correct⟩ := (Function.factorsThrough_iff h.experiment.alice).mp predicts
  obtain ⟨w, fails⟩ := Experiment.profile_excludes_ray twin keep (fun d c => rule (c, d))
    (congrFun correct) base
  obtain ⟨g, prior⟩ := (spacelike_orders _ _ h.schedule.separatedA).1
  obtain ⟨s, ray, ctx, kept⟩ := (free g).2 base w
  refine ⟨w, ⟨s, ray, ctx, (h.snapshot_eq_iff.mp kept).alice prior⟩, ?_⟩
  intro r hr same
  obtain ⟨c, _, diff⟩ := fails r hr
  exact diff (congrArg (fun d => rule (c, d)) same)

/-- Even giving the predictor Bob's actual setting would not help.
The register examples concern information acquired after Alice's choice. -/
public theorem Framewise.no_prediction_from_invariant_past (free : h.Framewise)
    (twin : h.experiment.Twin) (actual : Run)
    (order : ∀ g, boostTime g h.schedule.settingA ≤ boostTime g h.schedule.responseA)
    (early : Function.FactorsThrough data h.invariantPast) :
    ¬ Function.FactorsThrough h.experiment.alice
      (fun r => (data r, h.experiment.context r, h.experiment.ray r)) := by
  obtain ⟨a, b⟩ := free.invariant_past order actual
  intro predicts
  apply h.experiment.no_alice_with_remote_changes h.invariantPast actual twin a b
  intro r s hr hs ctx ray
  exact predicts (Prod.ext (early (hr.trans hs.symm)) (Prod.ext ctx ray))

/--
info: 'Ex.FreeWillTheorem.History.predictive_data_exclude_ray'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms predictive_data_exclude_ray

/--
info: 'Ex.FreeWillTheorem.History.Framewise.no_prediction_from_invariant_past'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Framewise.no_prediction_from_invariant_past

end Ex.FreeWillTheorem.History
