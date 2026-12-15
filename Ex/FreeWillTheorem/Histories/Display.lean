module

public import Ex.FreeWillTheorem.Histories.Inputs
public import Ex.FreeWillTheorem.Readout
import Ex.FreeWillTheorem.Histories.TwoRays

/-!
# What changes if a detector stores the answer early?

Both versions use every run admitted by SPIN and TWIN. One has just the
four observations of the two labs. In the other a register holds Alice's
value halfway from her choice to the display, in the reference frame.

## Main statements

* `all_frames` and `overlap` hold together in both versions for every frame.
* `display_iff_stored` tests determination by the whole strict past of the
  display. In this example the verdict depends only on the register.
* `new_fact` realizes the first case of `History.new_fact_or_excluded_ray`.
* `register_input` realizes the hypotheses of the free input argument.
-/

namespace Ex.FreeWillTheorem.Display

open Countermodels Readout

/-- A register is an extra observation only in the second experiment. -/
@[expose] public noncomputable def history (stored : Bool) : History Run where
  experiment := experiment
  schedule := schedule
  Index := PLift (stored = true)
  site _ := register
  Value _ := ZeroSlot
  read _ := experiment.alice

/-- Changing Alice's setting may change the register because it is later
in all frames. A change of Bob's setting can keep Alice's recorded value. -/
public theorem all_frames (stored : Bool) : (history stored).AllFrames := by
  constructor
  · intro r ctx
    obtain ⟨s, sc, sw, sb⟩ := can_set_bob ctx (experiment.ray r) (experiment.bob r)
    refine ⟨s, sc, sw, (history stored).snapshot_eq_iff.mpr
      ⟨?_, fun _ => sw, ?_, fun _ => sb, ?_⟩⟩
    · rintro ⟨_, lt⟩
      exact (lt_irrefl _ lt).elim
    · rintro ⟨f, lt⟩
      exact (not_lt_of_ge (settings_before_readouts f).1.le lt).elim
    · rintro _ ⟨f, lt⟩
      exact (not_lt_of_ge (register_earlier f).1.le lt).elim
  · intro r w
    obtain ⟨s, sc, sw, sa⟩ := can_set_alice (experiment.context r) w (experiment.alice r)
    refine ⟨s, sw, sc, (history stored).snapshot_eq_iff.mpr
      ⟨fun _ => sc, ?_, fun _ => sa, ?_, fun _ _ => sa⟩⟩
    · rintro ⟨_, lt⟩
      exact (lt_irrefl _ lt).elim
    · rintro ⟨f, lt⟩
      exact (not_lt_of_ge (settings_before_readouts f).2.le lt).elim

private theorem same_before (stored : Bool) (f : Boost) {r s : Run}
    (ray : experiment.ray r = experiment.ray s) (bit : experiment.bob r = experiment.bob s) :
    (history stored).past f schedule.settingA r = (history stored).past f schedule.settingA s :=
  (history stored).snapshot_eq_iff.mpr
    ⟨fun lt => (lt_irrefl _ lt).elim, fun _ => ray,
      fun lt => (not_lt_of_ge (settings_before_readouts f).1.le lt).elim, fun _ => bit,
      fun _ lt => (not_lt_of_ge (register_earlier f).1.le lt).elim⟩

/-- Fix Bob's zero flag at ray 0. At every other ray use the opposite
flag. A triple containing ray 0 can put its zero there, even when the new
ray is also present. Off ray 0 the base imposes no restriction. -/
public theorem overlap (stored : Bool) (f : Boost) :
    experiment.Overlap ((history stored).past f schedule.settingA) := by
  let ctx₀ : Context := .inl ⟨0, by decide⟩
  obtain ⟨base, _, baseRay, baseBit⟩ := can_set_bob ctx₀ 0 true
  refine ⟨base, fun w => ?_⟩
  obtain ⟨r, _, rw, rb⟩ := can_set_bob ctx₀ w (decide (w = 0))
  refine ⟨r, rw, fun ctx _ => ?_⟩
  have common : ∃ z, TwinAt ctx 0 z true ∧ TwinAt ctx w z (decide (w = 0)) := by
    by_cases same : w = 0
    · obtain ⟨s, sc, sw, sb⟩ := can_set_bob ctx 0 true
      have ok := twin s
      rw [sc, sw, sb] at ok
      exact ⟨_, ok, by simpa [same] using ok⟩
    simpa [same] using compatible_pair ctx same true
  obtain ⟨z, first, second⟩ := common
  let a : Run := ⟨(ctx, 0, z, true), first⟩
  let b : Run := ⟨(ctx, w, z, decide (w = 0)), second⟩
  exact ⟨z, ⟨a, same_before stored f baseRay.symm baseBit.symm, rfl, rfl⟩,
    ⟨b, same_before stored f rw.symm rb.symm, rfl, rfl⟩⟩

/-- With no register two different Alice answers can agree on everything
else, including Bob's answer on the shared first axis. -/
public theorem display_iff_stored (stored : Bool) (f : Boost) :
    Function.FactorsThrough experiment.alice ((history stored).past f schedule.responseA) ↔
      stored = true := by
  constructor
  · intro fixed
    by_contra absent
    obtain ⟨r, s, ctx, ray, bit, diff⟩ := two_readouts
    apply diff
    exact fixed ((history stored).snapshot_eq_iff.mpr
      ⟨fun _ => ctx, fun _ => ray, fun lt => (lt_irrefl _ lt).elim, fun _ => bit,
        fun i => (absent i.down).elim⟩)
  · intro present r s same
    exact ((history stored).snapshot_eq_iff.mp same).extra ⟨present⟩ (register_earlier f).2

/-- The register permits different predictions at fixed settings and
pre-choice record, even when the frame puts Bob's answer first. -/
public theorem new_fact (f : Boost) : (history true).NewFact f :=
  History.difference_before_response twin (all_frames true).twoFrames
    (overlap true f) ((display_iff_stored true f).mpr rfl)

/-- The singleton input set suffices. Its only reading is free relative to
the choice, and its availability time is strictly before the display. -/
public theorem register_input (f : Boost) :
    (history true).Sufficient f {register} ∧ (history true).FreeInput f register ∧
      boostTime f register < boostTime f schedule.responseA := by
  have enough : (history true).Sufficient f {register} := fun _ _ eq =>
    ((history true).snapshot_eq_iff.mp (congrArg Prod.snd eq)).extra ⟨rfl⟩ rfl
  obtain ⟨p, mem, new, _⟩ := History.free_input_needed twin (all_frames true).twoFrames
    (overlap true f) enough
  exact ⟨enough, (Set.mem_singleton_iff.mp mem) ▸ new, (register_earlier f).2⟩

/--
info: 'Ex.FreeWillTheorem.Display.all_frames'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms all_frames

/--
info: 'Ex.FreeWillTheorem.Display.overlap'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms overlap

/--
info: 'Ex.FreeWillTheorem.Display.display_iff_stored'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms display_iff_stored

/--
info: 'Ex.FreeWillTheorem.Display.register_input'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms register_input

/--
info: 'Ex.FreeWillTheorem.Display.new_fact'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms new_fact

end Ex.FreeWillTheorem.Display
