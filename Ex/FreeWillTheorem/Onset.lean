module

public import Ex.FreeWillTheorem.Frames
public import Mathlib.Data.Finset.Max

import Mathlib.Data.Nat.Find

/-!
# The first differing item in a finite record

The results locate two boundaries in a discrete record: where two witness runs first differ,
and how much of the record suffices to settle the answer across all runs at a common background.

## Main statements

* `first_difference_before_readout` gives the first differing item for the witness pair.
* `least_resolving_prefix` locates the first prefix sufficient to determine
  the outcome over all runs at the background and with the settings held fixed.
-/

namespace Ex.FreeWillTheorem.Experiment

variable {Run H Data : Type*}

/-- The frame-relative difference can be traced to a least recorded index.
The two runs have the actual background and the same settings as each other. Choosing which
items count as part of the physical response is a separate interpretation. -/
public theorem first_difference_before_readout (e : Experiment Run) (schedule : Schedule)
    (background : Run → H) (actual : Run) (twin : e.Twin)
    (preserved : e.EarlierResponsePreserved schedule background (background actual))
    {n : ℕ} (record : Boost → Run → Fin n → Data) (f : Boost)
    (determined : Function.FactorsThrough e.alice (record f)) :
    ∃ r s i, background r = background actual ∧ background s = background actual ∧
      e.context r = e.context s ∧ e.ray r = e.ray s ∧
      (∀ j, j < i → record f r j = record f s j) ∧
      record f r i ≠ record f s i ∧ e.alice r ≠ e.alice s := by
  classical
  obtain ⟨r, s, hr, hs, ctx, ray, distinct, answer⟩ :=
    e.earlier_difference_if_determined schedule background actual twin preserved record f
      determined
  let differing := Finset.univ.filter fun i : Fin n => record f r i ≠ record f s i
  have hasDifference : differing.Nonempty := by
    by_contra none
    apply distinct
    funext i
    by_contra diff
    exact none ⟨i, by simp [differing, diff]⟩
  let i := differing.min' hasDifference
  refine ⟨r, s, i, hr, hs, ctx, ray, ?_, ?_, answer⟩
  · intro j earlier
    by_contra diff
    exact (not_le_of_gt earlier)
      (Finset.min'_le differing j (by simp [differing, diff]))
  · have mem : i ∈ differing := Finset.min'_mem _ _
    simpa [differing] using mem

/-- A prefix resolves the response if agreement within it suffices at fixed
background and settings. Only the first `n` records are read. -/
@[expose] public def ResolvesThrough (e : Experiment Run) (background : Run → H)
    (h : H) (record : ℕ → Run → Data) (n : ℕ) : Prop :=
  ∀ r s, background r = h → background s = h →
    e.context r = e.context s → e.ray r = e.ray s →
    (∀ j, j < n → record j r = record j s) → e.alice r = e.alice s

/-- Once some prefix suffices, there is a first sufficient prefix.
Its last item changes on a comparison that changes the answer while every
previous item and both settings agree. The initial background is attained.
This identifies an informational boundary for the specified ordered record. -/
public theorem least_resolving_prefix (e : Experiment Run) (background : Run → H)
    (actual : Run) (twin : e.Twin)
    (changeA : e.CanChangeAlice background (background actual))
    (changeB : e.CanChangeBob background (background actual))
    (record : ℕ → Run → Data)
    (eventually : ∃ n, e.ResolvesThrough background (background actual) record n) :
    ∃ k, e.ResolvesThrough background (background actual) record (k + 1) ∧
      (∀ n, n ≤ k → ¬ e.ResolvesThrough background (background actual) record n) ∧
      ∃ r s, background r = background actual ∧ background s = background actual ∧
        e.context r = e.context s ∧ e.ray r = e.ray s ∧
        (∀ j, j < k → record j r = record j s) ∧
        record k r ≠ record k s ∧ e.alice r ≠ e.alice s := by
  classical
  have noZero : ¬ e.ResolvesThrough background (background actual) record 0 := by
    intro resolves
    apply e.no_alice_with_remote_changes background actual twin changeA changeB
    exact fun r s hr hs ctx ray => resolves r s hr hs ctx ray
      (fun j lt => (Nat.not_lt_zero j lt).elim)
  have positive : Nat.find eventually ≠ 0 := fun hz => noZero (hz ▸ Nat.find_spec eventually)
  obtain ⟨k, first⟩ := Nat.exists_eq_succ_of_ne_zero positive
  have resolved : e.ResolvesThrough background (background actual) record (k + 1) := by
    rw [← Nat.succ_eq_add_one, ← first]
    exact Nat.find_spec eventually
  have earlier (n : ℕ) (hn : n ≤ k) :
      ¬ e.ResolvesThrough background (background actual) record n :=
    Nat.find_min eventually (by rw [first]; exact Nat.lt_succ_of_le hn)
  refine ⟨k, resolved, earlier, ?_⟩
  by_contra noWitness
  apply earlier k (Nat.le_refl k)
  intro r s hr hs ctx ray agrees
  by_contra different
  have newItem : record k r ≠ record k s := by
    intro eq
    apply different
    exact resolved r s hr hs ctx ray fun j lt =>
      (Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lt)).elim (agrees j) (fun same => same ▸ eq)
  exact noWitness ⟨r, s, hr, hs, ctx, ray, agrees, newItem, different⟩

/--
info: 'Ex.FreeWillTheorem.Experiment.first_difference_before_readout'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_difference_before_readout

/--
info: 'Ex.FreeWillTheorem.Experiment.least_resolving_prefix'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms least_resolving_prefix

end Ex.FreeWillTheorem.Experiment
