module

public import Ex.FreeWillTheorem.Histories.Before
public import Ex.FreeWillTheorem.Histories.Predictions

/-!
# Between Alice's setting and her reported answer

If Alice chooses first, Bob can change his setting without disturbing her
pre-choice record in the chosen frame. Otherwise that record already names
Bob's ray. We then have to ask whether the predictions from different
records are compatible.

## Main statements

* `Framewise.pointwise_overlap` lets the alternative depend on the triple.
  The [prediction sheet example](Plans.lean) separates this from overlap.
* `Framewise.overlap_of_order` derives compatibility when Alice chooses
  no later than Bob.
* `no_prediction_before_choice` tests the whole pre-choice history and
  Alice's triple. It needs the two-frame change for Alice and compatibility.
* `varies_at_fixed_settings` keeps both settings fixed in the comparison.
* `new_fact_or_excluded_ray` tests a predictor from the strict past of
  the readout, even without assuming compatibility.
* `difference_before_response` shows where additional information must occur
  if earlier events determine the reported answer. It does not assign a
  causal role to any one event.
-/

namespace Ex.FreeWillTheorem.History

variable {Run : Type*} {h : History Run} {f : Boost}

/-- First choose a triple keeping the base past in F. Then change Bob's
ray in a frame in which Alice has already answered. The resulting history
depends on the triple, so it need not work for other tests of this ray. -/
public theorem Framewise.pointwise_overlap (free : h.Framewise) (f : Boost)
    (base : Run) (w : Ray) (ctx : Context) :
    let past := h.past f h.schedule.settingA
    ∃ s z, h.experiment.ray s = w ∧ h.experiment.PossibleAt past base ctx z ∧
      h.experiment.PossibleAt past s ctx z := by
  obtain ⟨g, prior⟩ := (spacelike_orders _ _ h.schedule.separatedA).1
  obtain ⟨r, rc, _, same⟩ := (free f).1 base ctx
  obtain ⟨s, sw, sc, keep⟩ := (free g).2 r w
  exact ⟨s, h.experiment.alice r, sw, ⟨r, same, rc, rfl⟩,
    ⟨s, rfl, sc.trans rc, (h.snapshot_eq_iff.mp keep).alice prior⟩⟩

/-- The same record can serve at every Bob ray. In the other time order,
Bob's setting itself distinguishes those records. -/
public theorem Framewise.overlap_of_order (free : h.Framewise) (actual : Run)
    (order : boostTime f h.schedule.settingA ≤ boostTime f h.schedule.settingB) :
    h.experiment.Overlap (h.past f h.schedule.settingA) := by
  refine ⟨actual, fun w => ?_⟩
  obtain ⟨r, rw, _, same⟩ := (free f).2 actual w
  have kept : h.past f h.schedule.settingA r = h.past f h.schedule.settingA actual :=
    h.restrict (fun _ earlier => lt_of_lt_of_le earlier order) same
  refine ⟨r, rw, fun ctx _ => ?_⟩
  obtain ⟨s, sc, _, past⟩ := (free f).1 actual ctx
  exact ⟨h.experiment.alice s, ⟨s, past, sc, rfl⟩, ⟨s, past.trans kept.symm, sc, rfl⟩⟩

/-- In an arbitrary candidate frame, retaining Bob's answer while varying
Alice's setting tests every entry that Bob's ray can challenge. -/
public theorem no_prediction_before_choice (twin : h.experiment.Twin)
    (free : h.TwoFrames) (overlap : h.experiment.Overlap (h.past f h.schedule.settingA)) :
    ¬ h.experiment.LocalAlice (h.past f h.schedule.settingA) :=
  Experiment.no_prediction_of_overlap twin (free.keep_bob f fun _ => id) overlap

-- This comparison also works without overlap if a predictor has been
-- ruled out by some other argument.
private theorem fixed_settings (twin : h.experiment.Twin)
    (free : h.TwoFrames) (actual : Run)
    (varies : ¬ h.experiment.LocalAlice (h.past f h.schedule.settingA)) :
    ∃ r s, h.past f h.schedule.settingA r = h.past f h.schedule.settingA s ∧
      h.experiment.context r = h.experiment.context s ∧
      h.experiment.ray r = h.experiment.ray s ∧ h.experiment.alice r ≠ h.experiment.alice s := by
  rcases le_or_gt (boostTime f h.schedule.settingA) (boostTime f h.schedule.settingB) with le | lt
  · obtain ⟨r, s, ⟨hr, hs, ctx, ray, _⟩, diff, _⟩ := both_vary_before_settings twin free f actual
    refine ⟨r, s, ?_, ctx, ray, diff⟩
    exact h.restrict (fun _ hp => lt_min hp (hp.trans_le le)) (hr.trans hs.symm)
  unfold Experiment.LocalAlice Function.FactorsThrough at varies
  push Not at varies
  obtain ⟨r, s, same, diff⟩ := varies
  obtain ⟨ctx, past⟩ := Prod.mk.inj same
  exact ⟨r, s, past, ctx, (h.snapshot_eq_iff.mp past).ray lt, diff⟩

/-- If Bob chooses earlier, his setting is already part of the record.
Otherwise use the two changes that preserve everything before either setting. -/
public theorem varies_at_fixed_settings (twin : h.experiment.Twin)
    (free : h.TwoFrames) (overlap : h.experiment.Overlap (h.past f h.schedule.settingA)) :
    ∃ r s, h.past f h.schedule.settingA r = h.past f h.schedule.settingA s ∧
      h.experiment.context r = h.experiment.context s ∧
      h.experiment.ray r = h.experiment.ray s ∧ h.experiment.alice r ≠ h.experiment.alice s :=
  fixed_settings twin free overlap.choose (no_prediction_before_choice twin free overlap)

/-- Two different restricted records differ at a site inside the region,
including when the set of observations is infinite. -/
public theorem differing_site {region : Event → Prop} {r s : Run}
    (diff : h.snapshot region r ≠ h.snapshot region s) :
    ∃ p, region p ∧ h.snapshot (· = p) r ≠ h.snapshot (· = p) s := by
  by_contra! agree
  apply diff
  apply h.snapshot_eq_iff.mpr
  exact ⟨fun a => (h.snapshot_eq_iff.mp (agree _ a)).context rfl,
    fun b => (h.snapshot_eq_iff.mp (agree _ b)).ray rfl,
    fun x => (h.snapshot_eq_iff.mp (agree _ x)).alice rfl,
    fun y => (h.snapshot_eq_iff.mp (agree _ y)).bob rfl,
    fun i hi => (h.snapshot_eq_iff.mp (agree _ hi)).extra i rfl⟩

/-- Two runs agree on both settings and the whole history before Alice
chooses. They differ on her answer and on a fact at or after her choice
but strictly before she answers. -/
@[expose] public def NewFact (h : History Run) (f : Boost) : Prop :=
  ∃ r s, h.past f h.schedule.settingA r = h.past f h.schedule.settingA s ∧
    h.experiment.context r = h.experiment.context s ∧
    h.experiment.ray r = h.experiment.ray s ∧
    h.experiment.alice r ≠ h.experiment.alice s ∧
    ∃ p, boostTime f h.schedule.settingA ≤ boostTime f p ∧
      boostTime f p < boostTime f h.schedule.responseA ∧
      h.snapshot (· = p) r ≠ h.snapshot (· = p) s

private theorem new_fact_of_difference (twin : h.experiment.Twin)
    (free : h.TwoFrames) (actual : Run)
    (varies : ¬ h.experiment.LocalAlice (h.past f h.schedule.settingA))
    (determines : Function.FactorsThrough h.experiment.alice (h.past f h.schedule.responseA)) :
    h.NewFact f := by
  obtain ⟨r, s, past, ctx, ray, diff⟩ := fixed_settings twin free actual varies
  have distinct : h.past f h.schedule.responseA r ≠ h.past f h.schedule.responseA s :=
    fun eq => diff (determines eq)
  obtain ⟨p, early, changed⟩ := differing_site distinct
  refine ⟨r, s, past, ctx, ray, diff, p, le_of_not_gt fun before => ?_, early, changed⟩
  exact changed (h.restrict (fun q eq => eq.symm ▸ before) past)

/-- Suppose the display can be predicted from strictly earlier events.
Either the pre-choice record and settings still leave room for different
answers or a sheet computed from the pre-choice record excludes an available
ray. In the latter case Bob chose first in the candidate frame. -/
public theorem new_fact_or_excluded_ray (twin : h.experiment.Twin)
    (free : h.TwoFrames) (actual : Run)
    (determines : Function.FactorsThrough h.experiment.alice (h.past f h.schedule.responseA)) :
    h.NewFact f ∨
      (boostTime f h.schedule.settingB < boostTime f h.schedule.settingA ∧
       ¬ h.experiment.Overlap (h.past f h.schedule.settingA) ∧
       ∃ sheet : Run → Context → ZeroSlot,
         Function.FactorsThrough sheet (h.past f h.schedule.settingA) ∧
         (∀ r, h.experiment.alice r = sheet r (h.experiment.context r)) ∧
         ∀ base, ∃ w, (∃ r, h.experiment.ray r = w) ∧
           ∀ r, h.experiment.ray r = w → ∃ ctx, Incident ctx w ∧ sheet r ctx ≠ sheet base ctx) := by
  by_cases fixed : h.experiment.LocalAlice (h.past f h.schedule.settingA)
  · have incompatible := fun overlap => no_prediction_before_choice (f := f) twin free overlap fixed
    have first := lt_of_not_ge fun le =>
      incompatible (free.framewise.overlap_of_order actual le)
    obtain ⟨rule, spec⟩ := (Function.factorsThrough_iff h.experiment.alice).mp fixed
    let predict := fun d ctx => rule (ctx, d)
    have correct (r : Run) : h.experiment.alice r =
        predict (h.past f h.schedule.settingA r) (h.experiment.context r) := congrFun spec r
    refine .inr ⟨first, incompatible, predict ∘ h.past f h.schedule.settingA,
      (fun _ _ eq => congrArg predict eq), correct, fun base => ?_⟩
    obtain ⟨w, excluded⟩ := Experiment.profile_excludes_ray twin
      (free.keep_bob f fun _ => id) predict correct base
    obtain ⟨r, ray, _⟩ := (free.framewise f).2 actual w
    exact ⟨w, ⟨r, ray⟩, excluded⟩
  exact .inl (new_fact_of_difference twin free actual fixed determines)

/-- Compatibility leaves only the first possibility. The differing fact
could be far from the detector. -/
public theorem difference_before_response (twin : h.experiment.Twin)
    (free : h.TwoFrames) (overlap : h.experiment.Overlap (h.past f h.schedule.settingA))
    (determines : Function.FactorsThrough h.experiment.alice (h.past f h.schedule.responseA)) :
    h.NewFact f :=
  new_fact_of_difference twin free overlap.choose (no_prediction_before_choice twin free overlap)
    determines

/--
info: 'Ex.FreeWillTheorem.History.Framewise.pointwise_overlap'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Framewise.pointwise_overlap

/--
info: 'Ex.FreeWillTheorem.History.Framewise.overlap_of_order'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Framewise.overlap_of_order

/--
info: 'Ex.FreeWillTheorem.History.no_prediction_before_choice'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_prediction_before_choice

/--
info: 'Ex.FreeWillTheorem.History.varies_at_fixed_settings'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms varies_at_fixed_settings

/--
info: 'Ex.FreeWillTheorem.History.differing_site'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms differing_site

/--
info: 'Ex.FreeWillTheorem.History.new_fact_or_excluded_ray'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms new_fact_or_excluded_ray

/--
info: 'Ex.FreeWillTheorem.History.difference_before_response'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms difference_before_response

end Ex.FreeWillTheorem.History
