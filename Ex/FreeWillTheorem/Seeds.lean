module

public import Ex.FreeWillTheorem.Experiment
public import Mathlib.Data.Fintype.Prod

/-!
# A stochastic law and its preassigned random bits

This is the third example of Goldstein, Tausk, Tumulka and Zanghì's
[critique](https://arxiv.org/pdf/0905.4641#page=3).
Alice's zero index is uniform. Bob agrees on matches and otherwise uses
an independent draw with the same zero rate. SPIN and TWIN hold.
All settings give the same marginal statistics on each side.

## Main statements

* `marginal_counts` checks the probabilities on nine equally likely seed pairs.
* `prefilling_breaks_locality` shows that Bob's response can depend on the
  distant setting at a fixed pair of preassigned seeds.
-/

@[expose] public section

namespace Ex.FreeWillTheorem.Seeds

/-- Two independent draws of a uniform zero index. -/
abbrev Seed := ZeroSlot × ZeroSlot

/-- The zero report. Agree with Alice on a match. Use the second draw for the
probability of zero off matches. -/
def report (ctx : Context) (w : Ray) (s : Seed) : Bool :=
  if ∃ i : Fin 3, slot ctx i = some w then
    decide (slot ctx s.1 = some w)
  else isZero s.2 0

/-- Preassign both random draws. Every combination of settings and seed occurs. -/
abbrev Run := Context × Ray × Seed

/-- The resulting response functions on the product. -/
def prefilled : Experiment Run where
  context r := r.1
  ray r := r.2.1
  alice r := r.2.2.1
  bob r := report r.1 r.2.1 r.2.2

/-- Agreement survives assigning both draws in advance. -/
theorem twin : prefilled.Twin := by
  rintro ⟨ctx, w, s⟩ i hit
  change report ctx w s = isZero s.1 i
  rw [report, ite_eq_left ⟨i, hit⟩]
  simp only [isZero, decide_eq_decide]
  exact ⟨fun h => match_unique ctx i s.1 w hit h, fun h => h ▸ hit⟩

/-- At every setting pair, each specified zero index for Alice occurs on three
seed pairs and Bob's zero report also occurs on three seed pairs. -/
theorem marginal_counts (ctx : Context) (w : Ray) (k : ZeroSlot) :
    (Finset.univ.filter fun s : Seed => s.1 = k).card = 3 ∧
      (Finset.univ.filter fun s : Seed => report ctx w s = true).card = 3 := by
  have first : ∀ i : ZeroSlot, (Finset.univ.filter fun s : Seed => s.1 = i).card = 3 := by
    decide +kernel
  refine ⟨first k, ?_⟩
  by_cases matchExists : ∃ i : Fin 3, slot ctx i = some w
  · obtain ⟨j, hit⟩ := matchExists
    have sets : (Finset.univ.filter fun s : Seed => report ctx w s = true) =
        (Finset.univ.filter fun s : Seed => s.1 = j) := by
      ext s
      simp only [report, ite_eq_left (show ∃ i, slot ctx i = some w from ⟨j, hit⟩),
        Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
      exact ⟨fun h => match_unique ctx s.1 j w h hit, fun h => h.symm ▸ hit⟩
    rw [sets]
    exact first j
  · simp only [report, ite_eq_right matchExists]
    decide +kernel

/-- Preassigning both draws preserves the records as a law. At fixed preassigned
draws, Bob's function fails the deterministic locality needed by the no-go theorem. -/
theorem prefilling_breaks_locality : ¬ prefilled.LocalBob (fun r => r.2.2) := by
  intro localBob
  let seed : Seed := (0, 0)
  have joint : prefilled.JointAt (fun r => r.2.2) (fun r => r.2.2) seed seed :=
    fun ctx w _ => ⟨(ctx, w, seed), rfl, rfl, rfl, rfl⟩
  have localAlice : prefilled.LocalAlice (fun r => r.2.2) := fun _ _ h =>
    congrArg (fun z : Context × Seed => z.2.1) h
  exact prefilled.no_joint_locality _ _ seed seed twin joint ⟨localAlice, localBob⟩

/--
info: 'Ex.FreeWillTheorem.Seeds.twin'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms twin

/--
info: 'Ex.FreeWillTheorem.Seeds.marginal_counts'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms marginal_counts

/--
info: 'Ex.FreeWillTheorem.Seeds.prefilling_breaks_locality'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prefilling_breaks_locality

end Ex.FreeWillTheorem.Seeds
