module

public import Ex.FreeWillTheorem.Experiment

/-!
# From admissible responses to a one-particle no-go result

Fix one attained background. In this model a remote setting can be varied
while preserving the local response as an admissible outcome at that
background. This says something about conditional sets of possibilities.
TWIN turns the available Bob responses into a single bit on each match if
Alice's response is determined at that background and both settings.

## Main statements

* `no_alice_with_remote_changes` excludes such determination of Alice's response.
  The proof holds a background fixed and never assumes Bob has a response function.
-/

namespace Ex.FreeWillTheorem.Experiment

variable {Run H : Type*}

/-- A different setting for Bob admits the same Alice outcome with the same
background and Alice setting. Both possible directions of the change are allowed. -/
@[expose] public def CanChangeBob (e : Experiment Run) (background : Run → H) (h : H) : Prop :=
  ∀ r, background r = h → ∀ w, ∃ s,
    background s = h ∧ e.context s = e.context r ∧ e.ray s = w ∧ e.alice s = e.alice r

/-- A different setting for Alice admits the same Bob outcome with the same
background and Bob setting. -/
@[expose] public def CanChangeAlice (e : Experiment Run) (background : Run → H) (h : H) : Prop :=
  ∀ r, background r = h → ∀ ctx, ∃ s,
    background s = h ∧ e.context s = ctx ∧ e.ray s = e.ray r ∧ e.bob s = e.bob r

/-- At the fixed background, determinism for Alice allows an arbitrary dependence
on both settings. The subsequent theorem excludes even this weaker hypothesis. -/
@[expose] public def AliceFixedAt (e : Experiment Run) (background : Run → H) (h : H) : Prop :=
  ∀ r s, background r = h → background s = h →
    e.context r = e.context s → e.ray r = e.ray s → e.alice r = e.alice s

/-- At a common background, neither remote choice can exclude a possible local
answer. Then TWIN and SPIN preclude a deterministic Alice response there. -/
public theorem no_alice_with_remote_changes (e : Experiment Run) (background : Run → H)
    (actual : Run) (twin : e.Twin)
    (changeA : e.CanChangeAlice background (background actual))
    (changeB : e.CanChangeBob background (background actual)) :
    ¬ e.AliceFixedAt background (background actual) := by
  classical
  intro fixed
  choose ra raH raCtx raRay raBob using changeA actual rfl
  choose rb rbH rbCtx rbRay rbAlice using changeB actual rfl
  apply no_local_tables (fun ctx => e.alice (ra ctx)) (fun w => e.bob (rb w))
  intro ctx w i matchAt
  obtain ⟨r, rh, rctx, rr, rB⟩ := changeA (rb w) (rbH w) ctx
  obtain ⟨s, sh, sctx, sr, sA⟩ := changeB (ra ctx) (raH ctx) w
  have ctxEq : e.context r = e.context s := rctx.trans ((raCtx ctx).symm.trans sctx.symm)
  have rayEq : e.ray r = e.ray s := rr.trans ((rbRay w).trans sr.symm)
  have rA := (fixed r s rh sh ctxEq rayEq).trans sA
  have matchOnRun : slot (e.context r) i = some (e.ray r) := by
    simpa only [rctx, rr, rbRay] using matchAt
  simpa only [rA, rB] using twin r i matchOnRun

/--
info: 'Ex.FreeWillTheorem.Experiment.no_alice_with_remote_changes'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms no_alice_with_remote_changes

end Ex.FreeWillTheorem.Experiment
