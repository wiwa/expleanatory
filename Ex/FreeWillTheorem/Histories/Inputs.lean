module

public import Ex.FreeWillTheorem.Histories.Earlier
import Mathlib.Data.Set.Finite.Lemmas

/-!
# Dating candidate inputs

[Section 3(i)](https://arxiv.org/pdf/0807.3286#page=5) considers the time
by which all free inputs to a response are available. Supply the relevant
sites and date the observations there by their availability. A site can
carry several readings. Call it free when its readings are not fixed by
Alice's setting and everything earlier than that setting.

## Main statements

* `free_input_needed` finds a free site where a distinction survives
  fixing both settings.
* `free_input_boundary` bounds the least upper bound of the free input
  times. The whole record through that time suffices for Alice's answer.
* `last_free_input` finds an actual last such site when there are finitely many dates.

The choice of inputs matters. A sufficient set can contain irrelevant
observations. The model cannot tell which ones influence the particle.
-/

namespace Ex.FreeWillTheorem.History

variable {Run : Type*}

/-- This test is relative to a frame and the full record of the model.
Two runs witnessing freedom need not differ on the final answer. -/
@[expose] public def FreeInput (h : History Run) (f : Boost) (p : Event) : Prop :=
  ¬ Function.FactorsThrough (h.snapshot (· = p))
    (fun r => (h.experiment.context r, h.past f h.schedule.settingA r))

/-- Given the past at Alice's choice and the choice itself, the proposed
sites together supply enough additional information to settle the answer. -/
@[expose] public def Sufficient (h : History Run) (f : Boost) (inputs : Set Event) : Prop :=
  Function.FactorsThrough h.experiment.alice
    (fun r => ((h.experiment.context r, h.past f h.schedule.settingA r), h.snapshot (· ∈ inputs) r))

/-- Dates of the proposed inputs that are free in this frame. -/
@[expose] public noncomputable def freeTimes (h : History Run) (f : Boost) (inputs : Set Event) : Set ℝ :=
  boostTime f '' {p | p ∈ inputs ∧ h.FreeInput f p}

variable {h : History Run} {f : Boost} {inputs : Set Event}

/-- The difference can be witnessed while keeping both settings fixed.
This rules out explaining it just by revealing the distant choice. -/
public theorem free_input_needed (twin : h.experiment.Twin) (free : h.TwoFrames)
    (overlap : h.experiment.Overlap (h.past f h.schedule.settingA))
    (sufficient : h.Sufficient f inputs) :
    ∃ p ∈ inputs, h.FreeInput f p ∧ boostTime f h.schedule.settingA ≤ boostTime f p ∧
      ∃ r s, h.past f h.schedule.settingA r = h.past f h.schedule.settingA s ∧
        h.experiment.context r = h.experiment.context s ∧
        h.experiment.ray r = h.experiment.ray s ∧
        h.snapshot (· = p) r ≠ h.snapshot (· = p) s ∧
        h.experiment.alice r ≠ h.experiment.alice s := by
  obtain ⟨r, s, past, ctx, ray, diff⟩ := varies_at_fixed_settings twin free overlap
  have distinct : h.snapshot (· ∈ inputs) r ≠ h.snapshot (· ∈ inputs) s :=
    fun same => diff (sufficient (Prod.ext (Prod.ext ctx past) same))
  obtain ⟨p, mem, changed⟩ := differing_site distinct
  exact ⟨p, mem, fun fixed => changed (fixed (Prod.ext ctx past)),
    le_of_not_gt fun before => changed (h.restrict (fun _ eq => eq.symm ▸ before) past),
    r, s, past, ctx, ray, changed, diff⟩

/-- This is the infimum of upper bounds on the free input times.
An infinite family may have no last input. The boundary need not be the
earliest time at which some other data would suffice. -/
public theorem free_input_boundary (twin : h.experiment.Twin) (free : h.TwoFrames)
    (overlap : h.experiment.Overlap (h.past f h.schedule.settingA))
    (sufficient : h.Sufficient f inputs)
    (prior : ∀ p ∈ inputs, boostTime f p < boostTime f h.schedule.responseA) :
    ∃ t, IsLUB (h.freeTimes f inputs) t ∧ boostTime f h.schedule.settingA ≤ t ∧
      t ≤ boostTime f h.schedule.responseA ∧
      Function.FactorsThrough h.experiment.alice (h.snapshot fun p => boostTime f p ≤ t) := by
  obtain ⟨p, mem, new, after, _⟩ := free_input_needed twin free overlap sufficient
  have member : boostTime f p ∈ h.freeTimes f inputs := ⟨p, ⟨mem, new⟩, rfl⟩
  have upper : boostTime f h.schedule.responseA ∈ upperBounds (h.freeTimes f inputs) := by
    rintro _ ⟨q, ⟨hq, _⟩, rfl⟩
    exact (prior q hq).le
  have bound := isLUB_csSup (Set.nonempty_of_mem member) ⟨_, upper⟩
  have choice := after.trans (bound.1 member)
  refine ⟨_, bound, choice, bound.2 upper, ?_⟩
  intro r s through
  have ctx := (h.snapshot_eq_iff.mp through).context choice
  have past : h.past f h.schedule.settingA r = h.past f h.schedule.settingA s :=
    h.restrict (fun _ lt => lt.le.trans choice) through
  apply sufficient
  refine Prod.ext (Prod.ext ctx past) ?_
  by_contra diff
  obtain ⟨q, hq, changed⟩ := differing_site diff
  have fresh : h.FreeInput f q := fun fixed => changed (fixed (Prod.ext ctx past))
  have byCut := bound.1 (show boostTime f q ∈ h.freeTimes f inputs from ⟨q, ⟨hq, fresh⟩, rfl⟩)
  exact changed (h.restrict (fun _ eq => eq.symm ▸ byCut) through)

/-- With finitely many free input dates the boundary is attained and is
strictly earlier than the reported answer. Several sites can tie. -/
public theorem last_free_input (twin : h.experiment.Twin) (free : h.TwoFrames)
    (overlap : h.experiment.Overlap (h.past f h.schedule.settingA))
    (sufficient : h.Sufficient f inputs) (finite : (h.freeTimes f inputs).Finite)
    (prior : ∀ p ∈ inputs, boostTime f p < boostTime f h.schedule.responseA) :
    ∃ p ∈ inputs, h.FreeInput f p ∧ IsGreatest (h.freeTimes f inputs) (boostTime f p) ∧
      boostTime f p < boostTime f h.schedule.responseA := by
  obtain ⟨q, hq, fresh, _⟩ := free_input_needed twin free overlap sufficient
  have existsTime : (h.freeTimes f inputs).Nonempty := ⟨_, q, ⟨hq, fresh⟩, rfl⟩
  obtain ⟨t, here, latest⟩ := Set.exists_max_image _ id finite existsTime
  obtain ⟨p, ⟨mem, new⟩, rfl⟩ := here
  exact ⟨p, mem, new, ⟨⟨p, ⟨mem, new⟩, rfl⟩, fun _ hx => latest _ hx⟩, prior p mem⟩

/--
info: 'Ex.FreeWillTheorem.History.free_input_needed'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms free_input_needed

/--
info: 'Ex.FreeWillTheorem.History.free_input_boundary'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms free_input_boundary

/--
info: 'Ex.FreeWillTheorem.History.last_free_input'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms last_free_input

end Ex.FreeWillTheorem.History
