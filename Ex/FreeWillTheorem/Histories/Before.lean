module

public import Ex.FreeWillTheorem.Histories.Record
public import Ex.FreeWillTheorem.Histories.Independence

/-!
# The record before either setting

Pick any frame F. To change Alice's setting, preserve her past in F and
her past in a frame where Bob has already answered. Do the same for Bob,
using a different second frame. Both operations keep everything earlier
than the first setting in F. The finite experiment now gives two possible
answers at one match, with that entire early record fixed.

## Main statements

* `Framewise.shared_region` covers any region that is early in both relevant
  time orders. A different frame can witness each setting change.
* `Framewise.invariant_past` covers the facts that precede Alice's choice
  in every frame, assuming she chooses no later than she answers.
* `TwoFrames.early_record` covers the entire past before the first setting
  in any one frame, even one with neither of the required time orders.
* `both_vary_before_settings` needs no hypothesis about a response function
  or about the absence of new inputs between setting and readout.
-/

namespace Ex.FreeWillTheorem.History

variable {Run : Type*} {h : History Run}

variable {before : Event → Event → Prop} {region : Event → Prop}

/-- If Bob's response is among the fixed facts, we can keep his bit
without assuming that his response is a function of any earlier data. -/
public theorem FreeFor.keep_bob (free : h.FreeFor before)
    (prior : before h.schedule.responseB h.schedule.settingA)
    (early : ∀ p, region p → before p h.schedule.settingA) (actual : Run) :
    h.experiment.CanChangeAlice (h.snapshot region) (h.snapshot region actual) := by
  intro r hr ctx
  obtain ⟨s, sc, sw, same⟩ := free.1 r ctx
  exact ⟨s, (h.restrict early same).trans hr, sc, sw, (h.snapshot_eq_iff.mp same).bob prior⟩

public theorem FreeFor.keep_alice (free : h.FreeFor before)
    (prior : before h.schedule.responseA h.schedule.settingB)
    (early : ∀ p, region p → before p h.schedule.settingB) (actual : Run) :
    h.experiment.CanChangeBob (h.snapshot region) (h.snapshot region actual) := by
  intro r hr w
  obtain ⟨s, sw, sc, same⟩ := free.2 r w
  exact ⟨s, (h.restrict early same).trans hr, sc, sw, (h.snapshot_eq_iff.mp same).alice prior⟩

/-- One region can lie in both required pasts even though the two time
orders cannot be combined into one frame. -/
public theorem Framewise.shared_region (free : h.Framewise) (a b : Boost)
    (firstA : boostTime a h.schedule.responseA < boostTime a h.schedule.settingB)
    (firstB : boostTime b h.schedule.responseB < boostTime b h.schedule.settingA)
    (early : ∀ p, region p → boostTime b p < boostTime b h.schedule.settingA ∧
      boostTime a p < boostTime a h.schedule.settingB) :
    h.experiment.RemoteChanges (h.snapshot region) :=
  fun r => ⟨(free b).keep_bob firstB (fun p hp => (early p hp).1) r,
    (free a).keep_alice firstA (fun p hp => (early p hp).2) r⟩

/-- These facts precede Alice's choice in every frame. They may be
spacelike separated from Bob's choice. -/
@[expose] public noncomputable def invariantPast (h : History Run) :=
  h.snapshot fun p => ∀ f : Boost, boostTime f p < boostTime f h.schedule.settingA

/-- Alice must choose no later than she answers. Her invariant past then
lies before Bob's choice in the Alice-first frame. -/
public theorem Framewise.invariant_past (free : h.Framewise)
    (localOrder : ∀ f, boostTime f h.schedule.settingA ≤ boostTime f h.schedule.responseA) :
    h.experiment.RemoteChanges h.invariantPast := by
  obtain ⟨a, firstA⟩ := (spacelike_orders _ _ h.schedule.separatedA).1
  obtain ⟨b, firstB⟩ := (spacelike_orders _ _ h.schedule.separatedB).1
  apply free.shared_region a b firstA firstB
  exact fun _ hp => ⟨hp b, (hp a).trans ((localOrder a).trans_lt firstA)⟩

/-- Keep Bob's answer even when the frame putting him first differs
from the one used for Alice's prior record. -/
public theorem TwoFrames.keep_bob (free : h.TwoFrames) (f : Boost)
    (early : ∀ p, region p → boostTime f p < boostTime f h.schedule.settingA) (actual : Run) :
    h.experiment.CanChangeAlice (h.snapshot region) (h.snapshot region actual) := by
  obtain ⟨g, prior⟩ := (spacelike_orders _ _ h.schedule.separatedB).1
  exact (free f g).keep_bob (.inr prior) (fun p hp => .inl (early p hp)) actual

/-- This cut can include spacelike events far from both laboratories. -/
@[expose] public noncomputable def beforeSettings (h : History Run) (f : Boost) :=
  h.snapshot fun p => boostTime f p < min (boostTime f h.schedule.settingA)
    (boostTime f h.schedule.settingB)

/-- The early history can serve as the shared background for both labs. -/
public theorem TwoFrames.early_record (free : h.TwoFrames) (f : Boost) :
    h.experiment.RemoteChanges (h.beforeSettings f) := by
  obtain ⟨g, prior⟩ := (spacelike_orders _ _ h.schedule.separatedA).1
  intro actual
  exact ⟨free.keep_bob f (fun _ hp => (lt_min_iff.mp hp).1) actual,
    (free f g).keep_alice (.inr prior) (fun _ hp => .inl (lt_min_iff.mp hp).2) actual⟩

/-- For every attained early history there is a match at which both answers
can vary together. The setting pair of the witness may depend on that history. -/
public theorem both_vary_before_settings (twin : h.experiment.Twin)
    (free : h.TwoFrames) (f : Boost) (actual : Run) :
    ∃ r s, h.experiment.SameMatchAt (h.beforeSettings f) (h.beforeSettings f actual) r s ∧
      h.experiment.alice r ≠ h.experiment.alice s ∧ h.experiment.bob r ≠ h.experiment.bob s := by
  obtain ⟨a, b⟩ := free.early_record f actual
  exact h.experiment.both_vary_on_a_match (h.beforeSettings f) actual twin a b

/--
info: 'Ex.FreeWillTheorem.History.FreeFor.keep_bob'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeFor.keep_bob

/--
info: 'Ex.FreeWillTheorem.History.FreeFor.keep_alice'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms FreeFor.keep_alice

/--
info: 'Ex.FreeWillTheorem.History.Framewise.shared_region'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Framewise.shared_region

/--
info: 'Ex.FreeWillTheorem.History.Framewise.invariant_past'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Framewise.invariant_past

/--
info: 'Ex.FreeWillTheorem.History.TwoFrames.keep_bob'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TwoFrames.keep_bob

/--
info: 'Ex.FreeWillTheorem.History.TwoFrames.early_record'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TwoFrames.early_record

/--
info: 'Ex.FreeWillTheorem.History.both_vary_before_settings'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms both_vary_before_settings

end Ex.FreeWillTheorem.History
