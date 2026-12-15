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

Finally keep just the runs where Bob gets one or Alice puts her zero first.
One Alice answer survives every change of Bob's setting, but neither lab
retains all its possible answers when the other lab changes settings.

## Main statements

* `separate_availability_without_joint` gives the separate and joint verdicts.
* `pooled_support_does_not_fix_the_conditional_support` compares the two
  backgrounds while retaining SPIN and TWIN throughout.
* `common_without_preservation` separates having one common Alice answer
  and agreement of Bob's forced answers from preserving all possible answers.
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

/-- TWIN can constrain Bob once Alice's zero is given, but never excludes that zero. -/
public theorem can_set_alice (ctx : Context) (w : Ray) (a : ZeroSlot) :
    ∃ r : Run, experiment.context r = ctx ∧ experiment.ray r = w ∧ experiment.alice r = a := by
  obtain ⟨b, hb⟩ := context_dependent_tables (fun _ => a)
  exact ⟨⟨(ctx, w, a, b ctx w), hb ctx w⟩, rfl, rfl, rfl⟩

/-- At a match Alice can put her zero on the shared axis or on a different one. -/
public theorem can_set_bob (ctx : Context) (w : Ray) (b : Bool) :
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

/-- Bob gets one on the first axis. The other two axes can exchange
Alice's zero without changing either setting or Bob's answer. -/
public theorem two_readouts :
    ∃ r s, experiment.context r = experiment.context s ∧ experiment.ray r = experiment.ray s ∧
      experiment.bob r = experiment.bob s ∧ experiment.alice r ≠ experiment.alice s := by
  let ctx : Context := .inl ⟨0, by decide⟩
  have ok : ∀ z : ZeroSlot, z ≠ 0 → TwinAt ctx 0 z false := by
    unfold TwinAt
    decide +kernel
  exact ⟨⟨(ctx, 0, 1, false), ok 1 (by decide)⟩, ⟨(ctx, 0, 2, false), ok 2 (by decide)⟩,
    rfl, rfl, rfl, (by decide : (1 : ZeroSlot) ≠ 2)⟩

/-- Every setting pair is available with either party's datum taken alone.
Every pair of data values occurs somewhere, but no fixed pair of values
works at every matching setting. -/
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

/-- Select a background by a condition on the two answers. This is an
example about possible records. It makes no claim that this information
is available before measurement. -/
@[expose] public def oneOrFirst (r : Run) : Prop :=
  experiment.bob r = false ∨ experiment.alice r = 0

/-- At the selected background, Alice can always put her zero first. Bob
can always get one, so any forced Bob values agree. The settings that
break preservation in both directions are themselves matches. -/
public theorem common_without_preservation :
    experiment.CommonAliceAnswer oneOrFirst True ∧
      experiment.LocalWhenForced oneOrFirst True experiment.bob experiment.ray ∧
      ¬ experiment.CanChangeAlice oneOrFirst True ∧ ¬ experiment.CanChangeBob oneOrFirst True := by
  have forced (r : Run) (fixed : experiment.FixedOnCell oneOrFirst True experiment.bob r) :
      experiment.bob r = false := by
    obtain ⟨s, sc, sw, sb⟩ := can_set_bob (experiment.context r) (experiment.ray r) false
    exact (fixed s (eq_true (.inl sb)) sc.symm sw.symm).trans sb
  -- Ray 1 occurs second in (0,1,2) and first in (1,5,6).
  let first : Context := .inl ⟨0, by decide⟩
  let fifth : Context := .inl ⟨4, by decide⟩
  have atSecond (r : Run) (hr : oneOrFirst r = True)
      (hc : experiment.context r = first) (hw : experiment.ray r = 1) :
      experiment.alice r ≠ 1 ∧ experiment.bob r = false := by
    have hit : slot (experiment.context r) 1 = some (experiment.ray r) := by
      rw [hc, hw]
      decide +kernel
    have answer := twin r 1 hit
    have ne : experiment.alice r ≠ 1 := by
      intro ha
      rcases of_eq_true hr with hb | ha'
      · rw [hb, ha] at answer
        contradiction
      · exact (by decide : (1 : ZeroSlot) ≠ 0) (ha.symm.trans ha')
    exact ⟨ne, by simp [answer, isZero, Ne.symm ne]⟩
  refine ⟨?_, fun r s _ _ _ fr fs => (forced r fr).trans (forced s fs).symm, ?_, ?_⟩
  · intro ctx
    refine ⟨0, fun w _ => ?_⟩
    obtain ⟨r, hc, hw, ha⟩ := can_set_alice ctx w 0
    exact ⟨r, eq_true (.inr ha), hc, hw, ha⟩
  · intro move
    obtain ⟨r, hc, hw, ha⟩ := can_set_alice fifth 1 0
    have hit : slot (experiment.context r) 0 = some (experiment.ray r) := by
      rw [hc, hw]
      decide +kernel
    have hb : experiment.bob r = true := by rw [twin r 0 hit, ha]; rfl
    obtain ⟨s, hs, sc, sw, sb⟩ := move r (eq_true (.inr ha)) first
    exact Bool.false_ne_true ((atSecond s hs sc (sw.trans hw)).2.symm.trans (sb.trans hb))
  · intro move
    obtain ⟨r, hc, hw, ha⟩ := can_set_alice first 0 1
    have hit : slot (experiment.context r) 0 = some (experiment.ray r) := by
      rw [hc, hw]
      decide +kernel
    have hb : experiment.bob r = false := by rw [twin r 0 hit, ha]; rfl
    obtain ⟨s, hs, sc, sw, sa⟩ := move r (eq_true (.inl hb)) 1
    exact (atSecond s hs (sc.trans hc) sw).1 (sa.trans ha)

/--
info: 'Ex.FreeWillTheorem.Countermodels.common_without_preservation' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms common_without_preservation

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

/--
info: 'Ex.FreeWillTheorem.Countermodels.can_set_alice'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms can_set_alice

/--
info: 'Ex.FreeWillTheorem.Countermodels.can_set_bob'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms can_set_bob

/--
info: 'Ex.FreeWillTheorem.Countermodels.two_readouts'
depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms two_readouts

end Ex.FreeWillTheorem.Countermodels
