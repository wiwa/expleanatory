module

public import Ex.FreeWillTheorem.Support

/-!
# Availability of settings at different backgrounds

Take all individual records allowed by SPIN and TWIN. Regard each output as
a possible earlier datum of its own wing. Both outputs are determined by
those respective data. All setting pairs can coexist with either datum
separately, and any two data values coexist at a nonmatching pair of settings.
Holding both fixed across matches is a stronger requirement.

Pooling over both data also leaves both local response supports unchanged as
the remote setting varies. Conditioning on Alice's zero index breaks that
invariance for Bob.

## Main statements

* `separate_availability_without_joint` gives the separate and joint verdicts.
* `pooled_support_does_not_fix_the_conditional_support` compares the two
  backgrounds while retaining SPIN and TWIN throughout.
-/

namespace Ex.FreeWillTheorem.Countermodels

/-- A syntactically possible record before applying TWIN. -/
public abbrev Record := Context × Ray × ZeroSlot × Bool

/-- All records agreeing at a matched ray. -/
public abbrev Run := {r : Record // TwinAt r.1 r.2.1 r.2.2.1 r.2.2.2}

/-- The outcomes and settings in the admitted record. -/
@[expose] public def experiment : Experiment Run where
  context r := r.val.1
  ray r := r.val.2.1
  alice r := r.val.2.2.1
  bob r := r.val.2.2.2

/-- SPIN is encoded by the output type. TWIN is part of the run type. -/
public theorem twin : experiment.Twin := fun r => r.property

private theorem can_set_alice (ctx : Context) (w : Ray) (a : ZeroSlot) :
    ∃ r : Run, experiment.context r = ctx ∧ experiment.ray r = w ∧ experiment.alice r = a := by
  obtain ⟨b, hb⟩ := context_dependent_tables (fun _ => a)
  exact ⟨⟨(ctx, w, a, b ctx w), hb ctx w⟩, rfl, rfl, rfl⟩

private theorem can_set_bob (ctx : Context) (w : Ray) (b : Bool) :
    ∃ r : Run, experiment.context r = ctx ∧ experiment.ray r = w ∧ experiment.bob r = b := by
  classical
  by_cases incident : Incident ctx w
  · obtain ⟨index, hit⟩ := incident
    cases b
    · let other : ZeroSlot := if index = 0 then 1 else 0
      have different : index ≠ other := by by_cases h : index = 0 <;> simp [other, h]
      refine ⟨⟨(ctx, w, other, false), ?_⟩, rfl, rfl, rfl⟩
      intro i matchAt
      rw [match_unique ctx i index w matchAt hit]
      simp [isZero, different]
    · refine ⟨⟨(ctx, w, index, true), ?_⟩, rfl, rfl, rfl⟩
      intro i matchAt
      rw [match_unique ctx i index w matchAt hit]
      simp [isZero]
  · exact ⟨⟨(ctx, w, 0, b), fun i hit => (incident ⟨i, hit⟩).elim⟩, rfl, rfl, rfl⟩

/-- For the data used by the respective wings, both setting pairs are available
with either datum on its own. The data values are also jointly attainable
somewhere. No fixed pair works at every matching setting. -/
public theorem separate_availability_without_joint :
    experiment.LocalAlice experiment.alice ∧ experiment.LocalBob experiment.bob ∧
      (∀ a ctx w, ∃ r : Run,
        experiment.context r = ctx ∧ experiment.ray r = w ∧ experiment.alice r = a) ∧
      (∀ b ctx w, ∃ r : Run,
        experiment.context r = ctx ∧ experiment.ray r = w ∧ experiment.bob r = b) ∧
      (∀ a b, ∃ r : Run, experiment.alice r = a ∧ experiment.bob r = b) ∧
      (∀ a b, ¬ experiment.JointAt experiment.alice experiment.bob a b) := by
  have la : experiment.LocalAlice experiment.alice := fun _ _ same => congrArg Prod.snd same
  have lb : experiment.LocalBob experiment.bob :=
    fun _ _ same => congrArg (fun result : Ray × Bool => result.2) same
  refine ⟨la, lb, fun a ctx w => can_set_alice ctx w a, fun b ctx w => can_set_bob ctx w b, ?_, ?_⟩
  · intro a b
    let ctx : Context := .inl ⟨0, by decide⟩
    have noMatch : ¬ Incident ctx 3 := by
      unfold Incident
      decide +kernel
    exact ⟨⟨(ctx, 3, a, b), fun i hit => (noMatch ⟨i, hit⟩).elim⟩, rfl, rfl⟩
  · exact fun a b together => experiment.no_joint_locality experiment.alice experiment.bob a b
      twin together ⟨la, lb⟩

/-- Marginal possibility preservation holds under a constant background.
It ceases to hold for Bob if Alice's answer is treated as already available. -/
public theorem pooled_support_does_not_fix_the_conditional_support :
    experiment.CanChangeAlice (fun _ => ()) () ∧
      experiment.CanChangeBob (fun _ => ()) () ∧
      (∀ a, ¬ experiment.CanChangeAlice experiment.alice a) := by
  have changeB (a : ZeroSlot) : experiment.CanChangeBob experiment.alice a := by
    intro r hr w
    obtain ⟨s, sc, sw, sa⟩ := can_set_alice (experiment.context r) w a
    exact ⟨s, sa, sc, sw, sa.trans hr.symm⟩
  refine ⟨?_, ?_, ?_⟩
  · intro r _ ctx
    obtain ⟨s, sc, sw, sb⟩ := can_set_bob ctx (experiment.ray r) (experiment.bob r)
    exact ⟨s, rfl, sc, sw, sb⟩
  · intro r _ w
    obtain ⟨s, sc, sw, sa⟩ := can_set_alice (experiment.context r) w (experiment.alice r)
    exact ⟨s, rfl, sc, sw, sa⟩
  · intro a changeA
    obtain ⟨r, _, _, hr⟩ := can_set_alice (.inl ⟨0, by decide⟩) 0 a
    have ca : experiment.CanChangeAlice experiment.alice (experiment.alice r) := hr ▸ changeA
    exact experiment.no_alice_with_remote_changes experiment.alice r twin ca (changeB _)
      (fun _ _ x y _ _ => x.trans y.symm)

/--
info: 'Ex.FreeWillTheorem.Countermodels.twin'
depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms twin

/--
info: 'Ex.FreeWillTheorem.Countermodels.separate_availability_without_joint'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms separate_availability_without_joint

/--
info: 'Ex.FreeWillTheorem.Countermodels.pooled_support_does_not_fix_the_conditional_support'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms pooled_support_does_not_fix_the_conditional_support

end Ex.FreeWillTheorem.Countermodels
