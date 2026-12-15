module

public import Ex.FreeWillTheorem.Histories.Boundary
public import Ex.FreeWillTheorem.Readout

/-!
# The strict past can suffice without any earlier deadline

A detector writes the answer once at a time strictly between the setting
and the display. Every time in this interval is allowed. Each run therefore
has an earlier record of the answer, yet no uniform earlier deadline works
for all runs. This is an idealized record with infinitely many possible
sites, including sites with no entry on a particular run.

## Main statements

* `all_frames` and `overlap` verify the setting and compatibility conditions.
* `strict_past_suffices` recovers the answer from the strict past of the display.
* `no_first_time` shows that the finite-history result can fail here.
-/

namespace Ex.FreeWillTheorem.Limit

open Readout

/-- Each run has one write time. -/
public abbrev Delay := {t : ℝ // 0 < t ∧ t < 1}
public abbrev Run := Countermodels.Run × Delay

@[expose] public def experiment : Experiment Run where
  context r := Countermodels.experiment.context r.1
  ray r := Countermodels.experiment.ray r.1
  alice r := Countermodels.experiment.alice r.1
  bob r := Countermodels.experiment.bob r.1

@[expose] public noncomputable def history : History Run where
  experiment := experiment
  schedule := schedule
  Index := Delay
  site i := ⟨i.val, 0⟩
  Value _ := Option ZeroSlot
  read i r := if i = r.2 then some (experiment.alice r) else none

public theorem twin : experiment.Twin := fun r => Countermodels.twin r.1

private theorem order (f : Boost) (i : Delay) :
    boostTime f schedule.settingA < boostTime f (history.site i) ∧
      boostTime f (history.site i) < boostTime f schedule.responseA := by
  simp only [history, schedule, boostTime, sub_lt_sub_iff_right]
  exact i.property

/-- Both changes can keep the write time. Only a change of Alice's
setting may require different contents at that time. -/
public theorem all_frames : history.AllFrames := by
  constructor
  · intro r ctx
    obtain ⟨s, sc, sw, sb⟩ := Countermodels.can_set_bob ctx (experiment.ray r) (experiment.bob r)
    refine ⟨(s, r.2), sc, sw, history.snapshot_eq_iff.mpr
      ⟨?_, fun _ => sw, ?_, fun _ => sb, ?_⟩⟩
    · rintro ⟨_, lt⟩
      exact (lt_irrefl _ lt).elim
    · rintro ⟨f, lt⟩
      exact (not_lt_of_ge (settings_before_readouts f).1.le lt).elim
    · rintro i ⟨f, lt⟩
      exact (not_lt_of_ge (order f i).1.le lt).elim
  · intro r w
    obtain ⟨s, sc, sw, sa⟩ := Countermodels.can_set_alice (experiment.context r) w (experiment.alice r)
    refine ⟨(s, r.2), sw, sc, history.snapshot_eq_iff.mpr
      ⟨fun _ => sc, ?_, fun _ => sa, ?_, ?_⟩⟩
    · rintro ⟨_, lt⟩
      exact (lt_irrefl _ lt).elim
    · rintro ⟨f, lt⟩
      exact (not_lt_of_ge (settings_before_readouts f).2.le lt).elim
    · intro i _
      change Countermodels.experiment.alice s = Countermodels.experiment.alice r.1 at sa
      simp only [history, experiment]
      rw [sa]

/-- We need only one candidate frame. The two choices are simultaneous here. -/
@[expose] public noncomputable def reference : Boost := ⟨0, by simp⟩

public theorem overlap : experiment.Overlap (history.past reference schedule.settingA) := by
  obtain ⟨r, _⟩ := Countermodels.can_set_alice (.inl ⟨0, by decide⟩) 0 0
  obtain ⟨d, hd⟩ := exists_between (zero_lt_one : (0 : ℝ) < 1)
  exact all_frames.twoFrames.framewise.overlap_of_order (r, ⟨d, hd⟩)
    (by simp [history, schedule, reference, boostTime])

/-- Look at the write time of the first run. Agreement forces an entry
with the same contents there in the second run. -/
public theorem strict_past_suffices (f : Boost) :
    Function.FactorsThrough experiment.alice (history.past f schedule.responseA) := by
  intro r s same
  have atWrite := (history.snapshot_eq_iff.mp same).extra r.2 (order f r.2).2
  by_cases eq : r.2 = s.2
  · simpa [history, eq] using atWrite
  simp [history, eq] at atWrite

private theorem no_earlier_deadline (t : ℝ) (early : t < boostTime reference schedule.responseA) :
    ¬ Function.FactorsThrough experiment.alice
      (history.snapshot fun p => boostTime reference p ≤ t) := by
  intro settles
  have lt : max t 0 < 1 := max_lt (by simpa [reference, schedule, boostTime] using early)
    zero_lt_one
  obtain ⟨time, after, before⟩ := exists_between lt
  let d : Delay := ⟨time, (lt_of_le_of_lt (le_max_right _ _) after), before⟩
  obtain ⟨r, s, ctx, ray, bit, diff⟩ := Countermodels.two_readouts
  apply diff
  apply settles (a := (r, d)) (b := (s, d))
  refine history.snapshot_eq_iff.mpr ⟨fun _ => ctx, fun _ => ray,
    fun le => (not_le_of_gt early le).elim, fun _ => bit, ?_⟩
  intro i le
  change Delay at i
  have ne : i ≠ d := by
    rintro rfl
    have late : t < time := lt_of_le_of_lt (le_max_left _ _) after
    exact (not_le_of_gt late) (by simpa [history, reference, boostTime, d] using le)
  simp [history, ne]

/-- Whenever records through a time settle the answer, records strictly
before it already do. The threshold is the display time itself. -/
public theorem no_first_time (t : ℝ)
    (settles : Function.FactorsThrough experiment.alice
      (history.snapshot fun p => boostTime reference p ≤ t)) :
    Function.FactorsThrough experiment.alice
      (history.snapshot fun p => boostTime reference p < t) := by
  have lower := le_of_not_gt fun lt => no_earlier_deadline t lt settles
  exact fun _ _ same =>
    strict_past_suffices reference (history.restrict (fun _ lt => lt.trans_le lower) same)

/--
info: 'Ex.FreeWillTheorem.Limit.twin'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twin

/--
info: 'Ex.FreeWillTheorem.Limit.all_frames'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms all_frames

/--
info: 'Ex.FreeWillTheorem.Limit.overlap'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms overlap

/--
info: 'Ex.FreeWillTheorem.Limit.strict_past_suffices'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms strict_past_suffices

/--
info: 'Ex.FreeWillTheorem.Limit.no_first_time'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_first_time

end Ex.FreeWillTheorem.Limit
