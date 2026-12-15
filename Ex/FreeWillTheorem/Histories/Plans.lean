module

public import Ex.FreeWillTheorem.Histories.Earlier
public import Ex.FreeWillTheorem.Readout
import Ex.FreeWillTheorem.Histories.Information
import Ex.FreeWillTheorem.Histories.TwoRays

/-!
# A prediction sheet at Bob's lab

At the time and place of Bob's answer, record a sheet for Alice compatible
with that answer on his chosen ray. Alice reports the entry for her triple.
One can change Bob's setting and keep Alice's actual entry by replacing
the sheet. In a Bob-first frame the old sheet already belongs to Alice's
past. This is a set of possible histories, with no account of how either
lab could implement the correlations.

## Main statements

* `realizes` admits every visible record allowed by SPIN and TWIN.
* `partial_information` shows that a sheet rules out at least one ray but
  never singles out Bob's actual setting.
* `all_frames` allows either setting to change while keeping all events
  earlier in any frame in a single alternative run.
* `prediction_without_overlap` gives a frame in which a sheet predicts
  Alice, overlap fails and no new fact can distinguish her answers.
-/

namespace Ex.FreeWillTheorem.Plans

open Readout

/-- Only one column of the comparison with Bob is tested at a time.
Compatibility holds for all 40 choices Alice could make at the same sheet. -/
public structure Run where
  context : Context
  ray : Ray
  bit : Bool
  sheet : Context → ZeroSlot
  compatible : ∀ c, TwinAt c ray (sheet c) bit
  alternative : ∃ v b, v ≠ ray ∧ ∀ c, TwinAt c v (sheet c) b

@[expose] public def experiment : Experiment Run where
  context := Run.context
  ray := Run.ray
  alice r := r.sheet r.context
  bob := Run.bit

/-- A single extra datum, recorded alongside Bob's bit. -/
@[expose] public noncomputable def history : History Run where
  experiment := experiment
  schedule := schedule
  Index := Unit
  site _ := schedule.responseB
  Value _ := Context → ZeroSlot
  read _ := Run.sheet

public theorem twin : experiment.Twin := fun r => r.compatible r.context

/-- Choose another ray away from the actual zero. Then fill in the
other 39 rows so that this ray, too, can have a consistent answer. -/
public theorem realizes {ctx : Context} {w : Ray} {z : ZeroSlot} {b : Bool}
    (ok : TwinAt ctx w z b) :
    ∃ r, experiment.context r = ctx ∧ experiment.ray r = w ∧
      experiment.alice r = z ∧ experiment.bob r = b := by
  classical
  have other : ∃ v : Ray, v ≠ w ∧ slot ctx z ≠ some v := by
    have avoid : ∀ i j : Ray, ∃ v : Ray, v ≠ i ∧ v ≠ j := by decide +kernel
    obtain ⟨v, vw, miss⟩ := avoid w ((slot ctx z).getD w)
    exact ⟨v, vw, fun hit => miss (by rw [hit]; rfl)⟩
  obtain ⟨v, vw, miss⟩ := other
  have fill (c : Context) :
      ∃ a, TwinAt c w a b ∧ TwinAt c v a false ∧ (c = ctx → a = z) := by
    by_cases same : c = ctx
    · subst c
      refine ⟨z, ok, fun i hit => ?_, fun _ => rfl⟩
      have ne : i ≠ z := fun eq => miss (eq ▸ hit)
      simp [isZero, ne]
    obtain ⟨a, first, second⟩ := Countermodels.compatible_pair c vw b
    exact ⟨a, first, second, fun eq => (same eq).elim⟩
  choose sheet works using fill
  let r : Run := ⟨ctx, w, b, sheet, fun c => (works c).1,
    ⟨v, false, vw, fun c => (works c).2.1⟩⟩
  exact ⟨r, rfl, rfl, (works ctx).2.2 rfl, rfl⟩

/-- A new Alice setting uses another entry. A new Bob setting may require
a new sheet, but any particular Alice entry can be retained. -/
public theorem all_frames : history.AllFrames := by
  constructor
  · intro r ctx
    refine ⟨{ r with context := ctx }, rfl, rfl, history.snapshot_eq_iff.mpr
      ⟨?_, fun _ => rfl, ?_, fun _ => rfl, fun _ _ => rfl⟩⟩
    · rintro ⟨_, impossible⟩
      exact (lt_irrefl _ impossible).elim
    · rintro ⟨f, impossible⟩
      exact (not_lt_of_ge (settings_before_readouts f).1.le impossible).elim
  · intro r w
    obtain ⟨s, sc, sw, sa⟩ := Countermodels.can_set_alice r.context w (experiment.alice r)
    have valid := Countermodels.twin s
    rw [sc, sw, sa] at valid
    obtain ⟨t, tc, tw, ta, _⟩ := realizes valid
    refine ⟨t, tw, tc, history.snapshot_eq_iff.mpr
      ⟨fun _ => tc, ?_, fun _ => ta, ?_, ?_⟩⟩
    · rintro ⟨_, impossible⟩
      exact (lt_irrefl _ impossible).elim
    · rintro ⟨f, impossible⟩
      exact (not_lt_of_ge (settings_before_readouts f).2.le impossible).elim
    · rintro i ⟨f, impossible⟩
      exact (not_lt_of_ge (settings_before_readouts f).2.le impossible).elim

private theorem from_sheet : experiment.LocalAlice Run.sheet := by
  intro a b same
  obtain ⟨ctx, sheets⟩ := Prod.mk.inj same
  exact (congrFun sheets a.context).trans (congrArg b.sheet ctx)

/-- The information needed to predict Alice is already present before her
choice in this frame. Her setting itself is available before readout. -/
public theorem prediction_without_overlap :
    ∃ f, boostTime f schedule.responseB < boostTime f schedule.settingA ∧
      experiment.LocalAlice (history.past f schedule.settingA) ∧
      Function.FactorsThrough experiment.alice (history.past f schedule.responseA) ∧
      ¬ experiment.Overlap (history.past f schedule.settingA) ∧ ¬ history.NewFact f := by
  obtain ⟨f, prior⟩ := (spacelike_orders _ _ schedule.separatedB).1
  have predicts : experiment.LocalAlice (history.past f schedule.settingA) := by
    intro r s same
    obtain ⟨ctx, past⟩ := Prod.mk.inj same
    exact from_sheet (Prod.ext ctx ((history.snapshot_eq_iff.mp past).extra () prior))
  refine ⟨f, prior, predicts, ?_, (fun overlap =>
    History.no_prediction_before_choice twin all_frames.twoFrames overlap predicts), ?_⟩
  · intro r s same
    have order := (settings_before_readouts f).1
    exact predicts (Prod.ext ((history.snapshot_eq_iff.mp same).context order)
      (history.restrict (fun _ early => lt_trans early order) same))
  · rintro ⟨r, s, past, ctx, _, diff, _⟩
    exact diff (predicts (Prod.ext ctx past))

/-- Even knowing the sheet and Alice's triple leaves at least two rays
possible. Bob's bit may change. Some other ray is compatible with Alice's
actual triple and answer but excluded by the sheet alone. -/
public theorem partial_information (r : Run) :
    (∃ s : Run, s.sheet = r.sheet ∧ s.context = r.context ∧ s.ray ≠ r.ray) ∧
      ∃ w, (∃ s, experiment.ray s = w ∧ experiment.context s = experiment.context r ∧
        experiment.alice s = experiment.alice r) ∧ ∀ s : Run, s.ray = w → s.sheet ≠ r.sheet := by
  obtain ⟨v, b, ne, ok⟩ := r.alternative
  refine ⟨⟨⟨r.context, v, b, r.sheet, ok, ⟨r.ray, r.bit, ne.symm, r.compatible⟩⟩,
    rfl, rfl, ne⟩, ?_⟩
  obtain ⟨f, prior, _⟩ := prediction_without_overlap
  have early : Function.FactorsThrough Run.sheet (history.past f schedule.settingA) :=
    fun _ _ same => (history.snapshot_eq_iff.mp same).extra () prior
  exact History.predictive_data_exclude_ray twin all_frames.twoFrames.framewise
    (all_frames.twoFrames.keep_bob f fun _ => id) early from_sheet r

/--
info: 'Ex.FreeWillTheorem.Plans.twin'
depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms twin

/--
info: 'Ex.FreeWillTheorem.Plans.realizes'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms realizes

/--
info: 'Ex.FreeWillTheorem.Plans.partial_information'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms partial_information

/--
info: 'Ex.FreeWillTheorem.Plans.all_frames'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms all_frames

/--
info: 'Ex.FreeWillTheorem.Plans.prediction_without_overlap'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prediction_without_overlap

end Ex.FreeWillTheorem.Plans
