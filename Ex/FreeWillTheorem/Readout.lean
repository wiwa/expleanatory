module

public import Ex.FreeWillTheorem.Countermodels
public import Ex.FreeWillTheorem.Frames

/-!
# A register before the measurement record

Put the two parties two units apart. They choose their settings at reference
time zero and record outcomes at time one. A register on Alice's side can
already hold her answer at time one half. In every frame Alice chooses
her setting before the register is filled and reads the result afterwards.

## Main statements

* `settings_before_readouts` orders each lab's two events in every frame.
* `register_earlier` verifies that the register is earlier than readout in
  all boosts.
* `determined_readout_with_preservation` shows how an earlier register can
  determine the readout while TWIN and conditional preservation hold.
  The register can differ even at the same settings and background.
-/

namespace Ex.FreeWillTheorem.Readout

/-- Bob is two units from Alice in the reference coordinates. -/
@[expose] public noncomputable def positionB : Space := EuclideanSpace.single 0 2

/-- A fixed spacelike-separated schedule. -/
@[expose] public noncomputable def schedule : Schedule where
  settingA := ⟨0, 0⟩
  settingB := ⟨0, positionB⟩
  responseA := ⟨1, 0⟩
  responseB := ⟨1, positionB⟩
  separatedA := by
    change |(0 : ℝ) - 1| < ‖positionB - 0‖
    norm_num [positionB]
  separatedB := by
    change |(0 : ℝ) - 1| < ‖0 - positionB‖
    norm_num [positionB]

/-- At each lab the choice and readout are at the same position. -/
public theorem settings_before_readouts (f : Boost) :
    boostTime f schedule.settingA < boostTime f schedule.responseA ∧
      boostTime f schedule.settingB < boostTime f schedule.responseB :=
  by simp only [boostTime, schedule, sub_lt_sub_iff_right, zero_lt_one, and_self]

/-- The local register event is between Alice's setting and readout events. -/
@[expose] public noncomputable def register : Event := ⟨1 / 2, 0⟩

/-- The relevant ordering agrees in all moving frames. -/
public theorem register_earlier (f : Boost) :
    boostTime f schedule.settingA < boostTime f register ∧
      boostTime f register < boostTime f schedule.responseA := by
  norm_num [boostTime, schedule, register]

/-- The stored zero index is the same physical value in every boost. -/
@[expose] public def registerContents (_ : Boost) : Countermodels.Run → ZeroSlot :=
  Countermodels.experiment.alice

/-- The register stores information beyond the settings and common background.
It supplies a function for the readout by violating the no-extra-data premise. -/
public theorem determined_readout_with_preservation :
    ∃ actual : Countermodels.Run,
      let e := Countermodels.experiment
      e.Twin ∧ e.EarlierResponsePreserved schedule (fun _ => ())
        ((fun _ : Countermodels.Run => ()) actual) ∧
      ∀ f : Boost, Function.FactorsThrough e.alice (registerContents f) := by
  let ctx : Context := .inl ⟨0, by decide⟩
  have agrees : TwinAt ctx 0 0 true := by unfold TwinAt; decide +kernel
  obtain ⟨ca, cb, _⟩ := Countermodels.pooled_support_does_not_fix_the_conditional_support
  refine ⟨⟨(ctx, 0, 0, true), agrees⟩, Countermodels.twin, ⟨fun _ _ => cb, fun _ _ => ca⟩, ?_⟩
  intro f r s same
  exact same

/--
info: 'Ex.FreeWillTheorem.Readout.register_earlier'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms register_earlier

/--
info: 'Ex.FreeWillTheorem.Readout.determined_readout_with_preservation'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms determined_readout_with_preservation

/--
info: 'Ex.FreeWillTheorem.Readout.settings_before_readouts'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms settings_before_readouts

end Ex.FreeWillTheorem.Readout
