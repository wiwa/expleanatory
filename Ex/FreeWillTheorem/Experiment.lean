module

public import Ex.FreeWillTheorem.Tables
public import Mathlib.Logic.Function.Basic

/-!
# Earlier data, settings, and outcomes

An experiment describes a type of admissible runs and four recorded values.
The record of Alice's result encodes SPIN. The proposition `Twin` states agreement
on every actually admitted match. An assumption about locality or setting
availability must say which data are held fixed when comparing runs.

## Main statements

* `no_joint_locality` excludes two local response functions when each match can
  occur at the same pair of earlier data.
-/

namespace Ex.FreeWillTheorem

/-- The settings and results of the two spin measurements, on admissible runs. -/
public structure Experiment (Run : Type*) where
  context : Run → Context
  ray : Run → Ray
  alice : Run → ZeroSlot
  bob : Run → Bool

namespace Experiment

variable {Run A B : Type*}

/-- TWIN on the runs in the model. -/
@[expose] public def Twin (e : Experiment Run) : Prop :=
  ∀ r, TwinAt (e.context r) (e.ray r) (e.alice r) (e.bob r)

/-- Alice's result is determined by her local setting and the named data. -/
@[expose] public def LocalAlice (e : Experiment Run) (earlier : Run → A) : Prop :=
  Function.FactorsThrough e.alice (fun r => (e.context r, earlier r))

/-- Bob's result is determined by his local setting and the named data. -/
@[expose] public def LocalBob (e : Experiment Run) (earlier : Run → B) : Prop :=
  Function.FactorsThrough e.bob (fun r => (e.ray r, earlier r))

/-- The two data values can be held fixed together for every relevant comparison.
Pairs of settings with no matching axis are unnecessary for the finite no-go result. -/
@[expose] public def JointAt (e : Experiment Run) (earlierA : Run → A) (earlierB : Run → B)
    (a : A) (b : B) : Prop :=
  ∀ ctx w, Incident ctx w → ∃ r,
    e.context r = ctx ∧ e.ray r = w ∧ earlierA r = a ∧ earlierB r = b

/-- Local tables follow from the two functional assumptions and one jointly
admissible background. This is a finite version of the hidden-state argument. -/
public theorem no_joint_locality (e : Experiment Run) (earlierA : Run → A) (earlierB : Run → B)
    (a : A) (b : B) (twin : e.Twin) (joint : e.JointAt earlierA earlierB a b) :
    ¬ (e.LocalAlice earlierA ∧ e.LocalBob earlierB) := by
  rintro ⟨locA, locB⟩
  obtain ⟨fa, specA⟩ := (Function.factorsThrough_iff _).mp locA
  obtain ⟨fb, specB⟩ := (Function.factorsThrough_iff _).mp locB
  apply no_local_tables (fun ctx => fa (ctx, a)) (fun w => fb (w, b))
  intro ctx w i matchAt
  obtain ⟨r, rctx, rw, ra, rb⟩ := joint ctx w ⟨i, matchAt⟩
  have ea : e.alice r = fa (ctx, a) := by
    simpa only [rctx, ra, Function.comp_apply] using congrFun specA r
  have eb : e.bob r = fb (w, b) := by
    simpa only [rw, rb, Function.comp_apply] using congrFun specB r
  have matchOnRun : slot (e.context r) i = some (e.ray r) := by
    simpa only [rctx, rw] using matchAt
  simpa only [ea, eb] using twin r i matchOnRun

/--
info: 'Ex.FreeWillTheorem.Experiment.no_joint_locality'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_joint_locality

end Experiment
end Ex.FreeWillTheorem
