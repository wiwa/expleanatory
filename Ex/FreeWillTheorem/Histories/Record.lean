module

public import Ex.FreeWillTheorem.Frames

/-!
# What stays fixed when a setting changes?

A history places the four readings of an experiment and any other recorded facts
at spacetime points. Different frames order the same readings. The user of the
model decides which facts to include and when to date the response.

## Main statements

* `snapshot_eq_iff` says exactly what two runs must agree on inside a region.
* `Framewise`, `TwoFrames` and `AllFrames` distinguish how many pasts one
  change of setting must preserve. Each allows every new setting on every run.
-/

namespace Ex.FreeWillTheorem

/-- The index can range over infinitely many facts. A clock reading and a
particle response need not have the same type, even at the same location. -/
public structure History (Run : Type*) where
  experiment : Experiment Run
  schedule : Schedule
  Index : Type
  site : Index → Event
  Value : Index → Type
  read : (i : Index) → Run → Value i

namespace History

variable {Run : Type*} (h : History Run)

/-- Restrict the record to a region of spacetime. A field outside the region
has an empty domain, so its value cannot distinguish runs. -/
@[expose] public def snapshot (region : Event → Prop) (r : Run) :
    (region h.schedule.settingA → Context) × (region h.schedule.settingB → Ray) ×
    (region h.schedule.responseA → ZeroSlot) × (region h.schedule.responseB → Bool) ×
    ((i : h.Index) → region (h.site i) → h.Value i) :=
  (fun _ => h.experiment.context r, fun _ => h.experiment.ray r,
   fun _ => h.experiment.alice r, fun _ => h.experiment.bob r, fun i _ => h.read i r)

/-- Compare only the readings in the named region. A run always agrees
with itself, even when two readings occur at the same event. -/
public structure Agrees (region : Event → Prop) (r s : Run) : Prop where
  context : region h.schedule.settingA → h.experiment.context r = h.experiment.context s
  ray : region h.schedule.settingB → h.experiment.ray r = h.experiment.ray s
  alice : region h.schedule.responseA → h.experiment.alice r = h.experiment.alice s
  bob : region h.schedule.responseB → h.experiment.bob r = h.experiment.bob s
  extra : ∀ i, region (h.site i) → h.read i r = h.read i s

/-- In particular, a response that has already occurred must keep its value. -/
public theorem snapshot_eq_iff {region : Event → Prop} {r s : Run} :
    h.snapshot region r = h.snapshot region s ↔
      h.Agrees region r s := by
  simp only [snapshot, Prod.mk.injEq, funext_iff]
  exact ⟨fun ⟨a, b, x, y, other⟩ => ⟨a, b, x, y, other⟩,
    fun ⟨a, b, x, y, other⟩ => ⟨a, b, x, y, other⟩⟩

public theorem restrict {small large : Event → Prop} {r s : Run}
    (sub : ∀ p, small p → large p) (same : h.snapshot large r = h.snapshot large s) :
    h.snapshot small r = h.snapshot small s := by
  obtain ⟨a, b, x, y, other⟩ := h.snapshot_eq_iff.mp same
  exact h.snapshot_eq_iff.mpr ⟨a ∘ sub _, b ∘ sub _, x ∘ sub _, y ∘ sub _,
    fun i => other i ∘ sub _⟩

/-- All recorded facts strictly earlier than the event in frame `f`,
including events too distant for light to reach it. -/
@[expose] public noncomputable def past (f : Boost) (q : Event) :=
  h.snapshot (fun p => boostTime f p < boostTime f q)

/-- Starting at any admitted run, either setting can be replaced while
keeping the other setting and the specified predecessors of the changed setting.
A later outcome may still be constrained by which runs are admitted. -/
@[expose] public def FreeFor (before : Event → Event → Prop) : Prop :=
  (∀ r ctx, ∃ s, h.experiment.context s = ctx ∧ h.experiment.ray s = h.experiment.ray r ∧
    h.snapshot (before · h.schedule.settingA) s = h.snapshot (before · h.schedule.settingA) r) ∧
  (∀ r w, ∃ s, h.experiment.ray s = w ∧ h.experiment.context s = h.experiment.context r ∧
    h.snapshot (before · h.schedule.settingB) s = h.snapshot (before · h.schedule.settingB) r)

/-- Each frame may have its own witness to the change. -/
@[expose] public def Framewise : Prop :=
  ∀ f : Boost, h.FreeFor fun p q => boostTime f p < boostTime f q

/-- For each pair of frames a single alternative run preserves both pasts. -/
@[expose] public def TwoFrames : Prop :=
  ∀ f g : Boost, h.FreeFor fun p q =>
    boostTime f p < boostTime f q ∨ boostTime g p < boostTime g q

/-- One alternative run keeps every fact earlier in at least one frame. -/
@[expose] public def AllFrames : Prop :=
  h.FreeFor fun p q => ∃ f : Boost, boostTime f p < boostTime f q

variable {h}

private theorem FreeFor.weaken {small large : Event → Event → Prop}
    (free : h.FreeFor large) (sub : ∀ p q, small p q → large p q) : h.FreeFor small := by
  constructor
  · intro r ctx
    obtain ⟨s, sc, sw, same⟩ := free.1 r ctx
    exact ⟨s, sc, sw, h.restrict (fun p => sub p _) same⟩
  · intro r w
    obtain ⟨s, sw, sc, same⟩ := free.2 r w
    exact ⟨s, sw, sc, h.restrict (fun p => sub p _) same⟩

public theorem AllFrames.twoFrames (free : h.AllFrames) : h.TwoFrames :=
  fun f g => FreeFor.weaken free fun _ _ lt =>
    lt.elim (fun a => ⟨f, a⟩) (fun b => ⟨g, b⟩)

public theorem TwoFrames.framewise (free : h.TwoFrames) : h.Framewise :=
  fun f => (free f f).weaken fun _ _ => Or.inl

/--
info: 'Ex.FreeWillTheorem.History.snapshot_eq_iff'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms snapshot_eq_iff

/--
info: 'Ex.FreeWillTheorem.History.restrict'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms restrict

/--
info: 'Ex.FreeWillTheorem.History.AllFrames.twoFrames'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms AllFrames.twoFrames

/--
info: 'Ex.FreeWillTheorem.History.TwoFrames.framewise'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms TwoFrames.framewise

end History
end Ex.FreeWillTheorem
