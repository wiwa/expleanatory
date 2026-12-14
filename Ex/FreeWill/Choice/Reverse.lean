module

public import Ex.FreeWill.Choice.Prediction
public import Mathlib.Algebra.Ring.Periodic

import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Forecasting a fixed sequence read backwards

At unknown index `i`, the next decision is digit `i`. The observer knows the sequence
and sees the last `k` digits read, at positions `i+1` through `i+k`. We allow every natural
index, with no upper bound supplied to the observer. One window length and one prediction
rule must work at every index. This tests a finite-record reading of Hossenfelder's
example, independently of its proposed physical interpretation.

## Main statements

* `forecast_iff_periodic` holds for any finite alphabet. The required period starts at zero.

[Hossenfelder, *The Free Will Function*, §3](https://arxiv.org/pdf/1202.0720#page=8)
-/

namespace Ex.FreeWill.Choice.Reverse

open Function

universe u

variable {D : Type u}

/-- The most recent digit comes first. The unknown index itself is omitted. -/
@[expose] public def window (digits : ℕ → D) (length i : ℕ) : Fin length → D :=
  fun j => digits (i + 1 + j.val)

/-- A fixed finite record suffices for a perfect passive forecast across all offsets. -/
@[expose] public def Forecastable (digits : ℕ → D) : Prop :=
  ∃ length forecast, Predicts (Replay.ofPolicy digits) (window digits length) forecast

/-- A backwards step on the finite set of occurring states is surjective.
It is therefore a permutation, so the sequence repeats from the start. -/
private theorem periodic_of_backward [Finite D] (f : ℕ → D)
    (backward : FactorsThrough f (f ∘ Nat.succ)) :
    ∃ period : ℕ, 0 < period ∧ Periodic f period := by
  let state := Set.rangeFactorization f
  have covers : Surjective state := Set.rangeFactorization_surjective
  have enough : FactorsThrough state (state ∘ Nat.succ) :=
    fun _ _ same => Subtype.ext (backward (congrArg Subtype.val same))
  let _ : Nonempty (Set.range f) := ⟨state 0⟩
  obtain ⟨prev, spec⟩ := (factorsThrough_iff state).mp enough
  have step (i : ℕ) : prev (state (i + 1)) = state i := (congrFun spec i).symm
  have onto : Surjective prev := by
    intro s
    obtain ⟨i, rfl⟩ := covers s
    exact ⟨_, step i⟩
  have injective := Finite.injective_iff_surjective.mpr onto
  obtain ⟨p, positive, repeats⟩ := mem_periodicPts.mp (injective.mem_periodicPts (state 0))
  have rewind (i : ℕ) : prev^[i] (state i) = state 0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [iterate_succ_apply, step, ih]
  have cycle (i : ℕ) : state (i + p) = state i := by
    induction i with
    | zero =>
      rw [Nat.zero_add]
      exact (injective.iterate p) ((rewind p).trans (Eq.symm repeats))
    | succ i ih =>
      apply injective
      rw [Nat.succ_add, step, step, ih]
  exact ⟨p, positive, fun i => congrArg Subtype.val (cycle i)⟩

/-- The forecast supplies the missing digit and shifts the rest of the record.
Conversely, if the sequence repeats every `p` digits, the digit `p` places back
is exactly the next answer. No computability requirement is needed. -/
public theorem forecast_iff_periodic [Finite D] (digits : ℕ → D) :
    Forecastable digits ↔ ∃ p : ℕ, 0 < p ∧ Periodic digits p := by
  constructor
  · rintro ⟨k, forecast, correct⟩
    have predicts (i : ℕ) : digits i = forecast (window digits k i) := correct i _ rfl
    have backward : FactorsThrough (window digits k) (window digits k ∘ Nat.succ) := by
      intro i l same
      change window digits k (i + 1) = window digits k (l + 1) at same
      funext j
      obtain ⟨_ | j, bound⟩ := j
      · exact (predicts (i + 1)).trans ((congrArg forecast same).trans (predicts (l + 1)).symm)
      · have shifted := congrFun same ⟨j, Nat.lt_of_succ_lt bound⟩
        simpa only [window, Nat.add_assoc, Nat.add_comm 1 j] using shifted
    obtain ⟨p, positive, repeats⟩ := periodic_of_backward _ backward
    exact ⟨p, positive, fun i => (predicts _).trans
      ((congrArg forecast (repeats i)).trans (predicts i).symm)⟩
  · rintro ⟨p, positive, period⟩
    refine ⟨p, fun record => record ⟨p - 1, by omega⟩, ?_⟩
    intro i d hd
    change d = digits (i + 1 + (p - 1))
    rw [show i + 1 + (p - 1) = i + p by omega, period i]
    exact hd

/--
info: 'Ex.FreeWill.Choice.Reverse.forecast_iff_periodic' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forecast_iff_periodic

end Ex.FreeWill.Choice.Reverse
