module

public import Ex.FreeWill.Choice.Model
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.Order.Field.Basic

/-!
# The decision under a finite uniform draw

Here every sample is allowed and has the same positive probability at each input.
For a binary decision, the chance of `true` lies strictly between zero and one exactly
when both answers occur. The same table can describe a new draw or a pre-existing hidden
seed. Each interpretation says which variables are held fixed on replay.

## Main statements

* `interior_chance_iff_alternatives` uses the full support of the uniform law.
* `fixed_iff_endpoint` tests whether the decision is constant.
* `threshold_realizations` constructs both timings for every table of rates with a
  common positive denominator.
* `reasons_shift_open_decisions` compares two assessments with the same noise law.
-/

namespace Ex.FreeWill.Choice

universe u v

open Finset

variable {Info : Type u} {Sample : Type v}

/-- The probability of `true` when all possible samples are equally likely. -/
@[expose] public def chance [Fintype Sample] [Nonempty Sample] (answer : Sample → Bool) : ℚ :=
  ((univ.filter fun s => answer s = true).card : ℚ) / Fintype.card Sample

private theorem both_answers_iff [Nonempty Sample] (program : Info → Sample → Bool) (i : Info) :
    (fromSamples program).HasAlternatives i ↔
      (∃ s, program i s = true) ∧ ∃ s, program i s = false := by
  constructor
  · rintro ⟨x, y, ⟨a, ha⟩, ⟨b, hb⟩, different⟩
    cases x <;> cases y
    · exact (different rfl).elim
    · exact ⟨⟨b, hb.symm⟩, ⟨a, ha.symm⟩⟩
    · exact ⟨⟨a, ha.symm⟩, ⟨b, hb.symm⟩⟩
    · exact (different rfl).elim
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨true, false, ⟨a, ha.symm⟩, ⟨b, hb.symm⟩, by decide⟩

/-- For a nonempty finite uniform sample space, a nontrivial chance is equivalent
to two possible decisions at this input. Zero-mass possibilities would break this test. -/
public theorem interior_chance_iff_alternatives [Fintype Sample] [Nonempty Sample]
    (program : Info → Sample → Bool) (i : Info) :
    (0 < chance (program i) ∧ chance (program i) < 1) ↔
      (fromSamples program).HasAlternatives i := by
  have size : 0 < (Fintype.card Sample : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [both_answers_iff, chance, div_pos_iff_of_pos_right size, div_lt_one size,
    Nat.cast_pos, Nat.cast_lt, ← card_univ]
  have bounded := card_filter_le univ (fun s => program i s = true)
  rw [bounded.lt_iff_ne, Ne, card_filter_eq_iff]
  simp [card_pos, Finset.Nonempty]

/-- With positive mass on each sample, a decision is fixed exactly at the corresponding
endpoint of the probability interval. -/
public theorem fixed_iff_endpoint [Fintype Sample] [Nonempty Sample] (answer : Sample → Bool)
    (d : Bool) : (∀ s, answer s = d) ↔ chance answer = if d then 1 else 0 := by
  have size : (Fintype.card Sample : ℚ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  cases d
  · simp [chance, div_eq_zero_iff, size]
  · simp only [chance, ite_true, div_eq_one_iff_eq size, Nat.cast_inj]
    rw [← card_univ, card_filter_eq_iff]
    simp

/-- A sample below the threshold returns `true`. -/
@[expose] public def threshold {n : ℕ} (k : ℕ) (s : Fin n) : Bool :=
  decide (s.val < k)

/-- Any table `k i / n` with a common denominator can describe either a fresh draw at `i`
or uniform sampling of a pre-existing seed hidden from the observer. The coarse support
is exactly the projection of the deterministic support in the second model. -/
public theorem threshold_realizations {n : ℕ} [NeZero n] (k : Info → ℕ) (bound : ∀ i, k i ≤ n) :
    let program := fun i => threshold (n := n) (k i)
    let complete := Replay.ofPolicy (Function.uncurry program)
    (∀ i, chance (program i) = (k i : ℚ) / n) ∧ complete.Deterministic ∧
      ∀ i d, (fromSamples program).possible i d ↔ ∃ s, complete.possible (i, s) d := by
  refine ⟨fun i => ?_, Replay.deterministic_ofPolicy _, fun _ _ => Iff.rfl⟩
  simp only [chance, threshold, decide_eq_true_eq, Fin.card_filter_val_lt,
    min_eq_right (bound i), Fintype.card_fin]

/-- The assessment changes the threshold from four to nine out of ten. -/
@[expose] public def assessed : Choice Bool (fun D => Fin 10 → D) Bool :=
  fun favorable => threshold (if favorable then 9 else 4)

/-- With either assessment the selection remains open. Changing the assessment changes both
the odds and a particular decision with the sample fixed. This comparison varies the input. -/
public theorem reasons_shift_open_decisions :
    chance (assessed false) = 4 / 10 ∧ chance (assessed true) = 9 / 10 ∧
      assessed false 5 ≠ assessed true 5 ∧
      ∀ i, (fromSamples assessed).HasAlternatives i := by
  have rates := (threshold_realizations (n := 10) (fun i : Bool => if i then 9 else 4)
    (by intro i; cases i <;> decide)).1
  refine ⟨?_, ?_, by decide, fun i => ?_⟩
  · exact rates false
  · exact rates true
  · rw [both_answers_iff]
    exact ⟨⟨0, by cases i <;> decide⟩, ⟨9, by cases i <;> decide⟩⟩

/--
info: 'Ex.FreeWill.Choice.interior_chance_iff_alternatives' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms interior_chance_iff_alternatives

/--
info: 'Ex.FreeWill.Choice.fixed_iff_endpoint' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fixed_iff_endpoint

/--
info: 'Ex.FreeWill.Choice.threshold_realizations' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms threshold_realizations

/--
info: 'Ex.FreeWill.Choice.reasons_shift_open_decisions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reasons_shift_open_decisions

end Ex.FreeWill.Choice
