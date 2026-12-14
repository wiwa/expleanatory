module

/-!
# Veto and retry in a relay-only model

A finite plan can request another binary draw, submit the most recent result, or cancel.
The plan can react differently to either result. It cannot insert an order into the draw stream.
With unrestricted streams, even adaptive feedback cannot force a specified order to be submitted.
A bounded strategy that waits for a desired order works exactly when that order occurs during its budget.

## Main statements

* `no_finite_plan_guarantees_submission`
* `retry_submits_iff_seen`
* `exists_delivering_plan_iff_uniform_hit`
* `opposite_first_draws_guarantee_either_target`
-/

@[expose] public section

namespace Ex.FreeWill.Bypass.Feedback

/-- A finite feedback plan with a separate continuation for each draw result. -/
inductive Plan where
  | cancel
  | submit
  | draw (onFalse onTrue : Plan)

/-- Run a plan from a remembered result. On a draw the result replaces the remembered value.
The output is `none` on cancellation or on attempting to submit without a remembered value. -/
def Plan.run : Plan → Option Bool → (Nat → Bool) → Option Bool
  | .cancel, _, _ => none
  | .submit, remembered, _ => remembered
  | .draw onFalse onTrue, _, bits =>
    if bits 0 then onTrue.run (some true) (fun i => bits (i + 1))
    else onFalse.run (some false) (fun i => bits (i + 1))

/-- The maximum number of draws on any path through a finite plan. -/
def Plan.drawBound : Plan → Nat
  | .cancel | .submit => 0
  | .draw onFalse onTrue => max onFalse.drawBound onTrue.drawBound + 1

/-- Draw up to `budget` times. Submit immediately on the desired result and cancel upon exhaustion. -/
def retryUntil (target : Bool) : Nat → Plan
  | 0 => .cancel
  | budget + 1 =>
    if target then .draw (retryUntil target budget) .submit
    else .draw .submit (retryUntil target budget)

/-- Runs of a bounded plan depend only on the input prefix before its draw bound. -/
theorem Plan.run_eq_of_agrees_before_bound (plan : Plan) (remembered : Option Bool)
    (bits other : Nat → Bool) (agrees : ∀ i, i < plan.drawBound → bits i = other i) :
    plan.run remembered bits = plan.run remembered other := by
  induction plan generalizing remembered bits other with
  | cancel => rfl
  | submit => rfl
  | draw onFalse onTrue ihFalse ihTrue =>
    have first := agrees 0 (Nat.zero_lt_succ _)
    have tail {bound : Nat} (fits : bound ≤ max onFalse.drawBound onTrue.drawBound) :
        ∀ i, i < bound → bits (i + 1) = other (i + 1) :=
      fun i beforeBound => agrees (i + 1) (Nat.succ_lt_succ (Nat.lt_of_lt_of_le beforeBound fits))
    cases h : bits 0 with
    | false =>
      have hOther := first.symm.trans h
      simpa [Plan.run, h, hOther] using
        ihFalse (some false) _ _ (tail (Nat.le_max_left _ _))
    | true =>
      have hOther := first.symm.trans h
      simpa [Plan.run, h, hOther] using
        ihTrue (some true) _ _ (tail (Nat.le_max_right _ _))

/-- Retrying until the target stays within its allotted number of draws. -/
theorem retry_drawBound (target : Bool) (budget : Nat) : (retryUntil target budget).drawBound = budget := by
  induction budget with
  | zero => rfl
  | succ budget ih => cases target <;> simp [retryUntil, Plan.drawBound, ih]

/-- The desired result occurs among the first `budget` draws. -/
def SeenWithin (target : Bool) : Nat → (Nat → Bool) → Prop
  | 0, _ => False
  | budget + 1, bits => bits 0 = target ∨ SeenWithin target budget (fun i => bits (i + 1))

private theorem seenWithin_mono (target : Bool) {short long : Nat} (fits : short ≤ long)
    (bits : Nat → Bool) (hit : SeenWithin target short bits) : SeenWithin target long bits := by
  induction long generalizing short bits with
  | zero =>
    have equal := Nat.eq_zero_of_le_zero fits
    exact equal ▸ hit
  | succ long ih =>
    cases short with
    | zero => exact hit.elim
    | succ short =>
      rcases hit with first | later
      · exact Or.inl first
      · exact Or.inr (ih (Nat.le_of_succ_le_succ fits) _ later)

/-- The target occurs within the draw budget exactly when an index below the budget carries it. -/
theorem seenWithin_iff_exists_lt {target : Bool} {budget : Nat} {bits : Nat → Bool} :
    SeenWithin target budget bits ↔ ∃ i, i < budget ∧ bits i = target := by
  induction budget generalizing bits with
  | zero => simp [SeenWithin]
  | succ budget ih =>
    constructor
    · rintro (first | later)
      · exact ⟨0, Nat.zero_lt_succ _, first⟩
      · obtain ⟨i, hlt, hit⟩ := ih.1 later
        exact ⟨i + 1, Nat.succ_lt_succ hlt, hit⟩
    · rintro ⟨i, hlt, hit⟩
      cases i with
      | zero => exact Or.inl hit
      | succ i => exact Or.inr (ih.2 ⟨i, Nat.lt_of_succ_lt_succ hlt, hit⟩)

private theorem Plan.submission_uses_memory_or_draw (plan : Plan) (target : Bool)
    (remembered : Option Bool) (bits : Nat → Bool)
    (submitted : plan.run remembered bits = some target) :
    remembered = some target ∨ SeenWithin target plan.drawBound bits := by
  induction plan generalizing remembered bits with
  | cancel => cases submitted
  | submit => exact Or.inl submitted
  | draw onFalse onTrue ihFalse ihTrue =>
    right
    let tail := fun i => bits (i + 1)
    have prepend {budget : Nat} (fits : budget ≤ max onFalse.drawBound onTrue.drawBound)
        (hit : some (bits 0) = some target ∨ SeenWithin target budget tail) :
        SeenWithin target (Plan.draw onFalse onTrue).drawBound bits := by
      rcases hit with first | later
      · exact Or.inl (Option.some.inj first)
      · exact Or.inr (seenWithin_mono target fits tail later)
    cases first : bits 0 with
    | false =>
      apply prepend (Nat.le_max_left _ _)
      rw [first]
      exact ihFalse (some false) tail (by simpa [Plan.run, first] using submitted)
    | true =>
      apply prepend (Nat.le_max_right _ _)
      rw [first]
      exact ihTrue (some true) tail (by simpa [Plan.run, first] using submitted)

/-- Starting without a remembered result, any successful submission must come from some draw
within the plan's maximum draw count. -/
theorem Plan.submission_requires_hit (plan : Plan) (target : Bool) (bits : Nat → Bool)
    (submitted : plan.run none bits = some target) : SeenWithin target plan.drawBound bits :=
  (plan.submission_uses_memory_or_draw target none bits submitted).resolve_left nofun

/-- With no initial result and unrestricted draw streams, every finite feedback plan can fail
to submit the specified order. Cancellation counts as failure to meet the submission guarantee. -/
theorem no_finite_plan_guarantees_submission (plan : Plan) (target : Bool) :
    ¬ ∀ bits, plan.run none bits = some target := by
  intro guaranteed
  have seen := plan.submission_requires_hit target (fun _ => !target) (guaranteed (fun _ => !target))
  obtain ⟨_, _, equal⟩ := seenWithin_iff_exists_lt.mp seen
  cases target <;> cases equal

/-- From any initial memory, this strategy submits the target exactly when it sees that target
within the draw budget. It submits only after a new draw. -/
theorem retry_submits_iff_seen (target : Bool) (budget : Nat) (remembered : Option Bool)
    (bits : Nat → Bool) :
    (retryUntil target budget).run remembered bits = some target ↔ SeenWithin target budget bits := by
  induction budget generalizing remembered bits with
  | zero => simp [retryUntil, Plan.run, SeenWithin]
  | succ budget ih =>
    cases target <;> cases first : bits 0 <;> simp [retryUntil, Plan.run, SeenWithin, first, ih]

/-- The bounded retry strategy is an exact guarantee precisely when the allowed draw streams
exclude every stream lacking the target during the budget. For example, a single draw suffices
in the nonempty class of streams beginning with the target. -/
theorem retry_guarantees_iff_all_allowed_streams_hit (target : Bool) (budget : Nat)
    (allowed : (Nat → Bool) → Prop) :
    (∀ bits, allowed bits → (retryUntil target budget).run none bits = some target) ↔
      (∀ bits, allowed bits → SeenWithin target budget bits) :=
  ⟨fun guaranteed bits admissible =>
    (retry_submits_iff_seen target budget none bits).1 (guaranteed bits admissible),
    fun hits bits admissible =>
      (retry_submits_iff_seen target budget none bits).2 (hits bits admissible)⟩

/-- Some finite feedback plan guarantees submission exactly when the allowed streams all
hit the target by a common finite bound. The forward direction bounds every adaptive plan by
its longest path. The converse uses a retry policy. -/
theorem exists_delivering_plan_iff_uniform_hit (target : Bool) (allowed : (Nat → Bool) → Prop) :
    (∃ plan : Plan, ∀ bits, allowed bits → plan.run none bits = some target) ↔
      (∃ budget : Nat, ∀ bits, allowed bits → SeenWithin target budget bits) := by
  constructor
  · rintro ⟨plan, guaranteed⟩
    exact ⟨plan.drawBound, fun bits admissible => plan.submission_requires_hit target bits
      (guaranteed bits admissible)⟩
  · rintro ⟨budget, hits⟩
    exact ⟨retryUntil target budget, (retry_guarantees_iff_all_allowed_streams_hit target budget allowed).2 hits⟩

/-- Both first draws are admissible under the same two-draw law. For either target, the agent
who can choose the corresponding retry policy can guarantee submission by the second draw. -/
theorem opposite_first_draws_guarantee_either_target :
    (∀ first : Bool, ∃ bits : Nat → Bool, bits 0 = first ∧ bits 1 = !bits 0) ∧
      (∀ target bits, bits 1 = !bits 0 → (retryUntil target 2).run none bits = some target) := by
  constructor
  · intro first
    exact ⟨fun i => if i = 0 then first else !first, rfl, rfl⟩
  · intro target bits fair
    apply (retry_submits_iff_seen target 2 none bits).2
    change bits 0 = target ∨ bits 1 = target ∨ False
    rw [fair]
    cases target <;> cases bits 0 <;> decide

/--
info: 'Ex.FreeWill.Bypass.Feedback.no_finite_plan_guarantees_submission' depends on axioms:
[propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_finite_plan_guarantees_submission

/--
info: 'Ex.FreeWill.Bypass.Feedback.retry_submits_iff_seen' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms retry_submits_iff_seen

/--
info: 'Ex.FreeWill.Bypass.Feedback.exists_delivering_plan_iff_uniform_hit' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms exists_delivering_plan_iff_uniform_hit

/--
info: 'Ex.FreeWill.Bypass.Feedback.opposite_first_draws_guarantee_either_target' depends on axioms:
[propext]
-/
#guard_msgs (whitespace := lax) in
#print axioms opposite_first_draws_guarantee_either_target

end Ex.FreeWill.Bypass.Feedback
