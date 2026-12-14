module

public import Ex.FreeWill.Agency.Timing.Bounded

/-!
# Can any pair of competing times explain these predictions?

Specify probabilities for the timing questions indexed by i, j ≤ k.
Treat readiness at k or later as readiness at k. Extend the table by zeros
outside the square and take the adjacent differences in both directions.

## Main statements

* `feasible_iff` says that some common law predicts these probabilities
  exactly when the entry at (0,0) is one and every inferred mass is nonnegative.

The observations are the specific delays and thresholds in `timing`.
Additional experiments would impose additional consistency checks.
The theorem tests predicted probabilities, not estimated frequencies.
-/

namespace Ex.FreeWill.Agency.Timing

open MeasureTheory Finset
open scoped ENNReal

/-- The joint tail of truncated times vanishes beyond the edge of the table. -/
@[expose] public def pad (k : ℕ) (f : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i ≤ k ∧ j ≤ k then f i j else 0

private theorem truncated (p : PMF Times) (k : ℕ) :
    timing (p.map (cap k)) = pad k (timing p) := by
  have meas : Measurable (cap k) := .of_discrete
  funext i j
  rw [timing_eq, measureReal_def, ← PMF.toMeasure_map _ _ meas,
    Measure.map_apply meas MeasurableSet.of_discrete, pad]
  split
  · next inside =>
    have same : cap k ⁻¹' region i j = region i j := by
      ext s
      simp [cap, region, inside.1, inside.2]
    rw [same, timing_eq, measureReal_def]
  · next outside =>
    have empty : cap k ⁻¹' region i j = ∅ := by
      ext s
      simp [cap, region]
      omega
    rw [empty, measure_empty, ENNReal.toReal_zero]

private theorem telescope (f : ℕ → ℝ) {a k : ℕ} (le : a ≤ k) (last : f (k + 1) = 0) :
    ∑ i ∈ Ico a (k + 1), (f i - f (i + 1)) = f a := by
  have sum := sum_Ico_sub f (le.trans (Nat.le_succ k))
  rw [sum_sub_distrib, last, zero_sub] at sum
  rw [sum_sub_distrib, ← neg_sub, sum, neg_neg]

private theorem add_cells (f : ℕ → ℕ → ℝ) (k i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    ∑ s ∈ Ico i (k + 1) ×ˢ Ico j (k + 1), difference (pad k f) s.1 s.2 = f i j := by
  rw [sum_product]
  have row (x : ℕ) :
      ∑ y ∈ Ico j (k + 1), difference (pad k f) x y =
      pad k f x j - pad k f (x + 1) j :=
    telescope (fun y => pad k f x y - pad k f (x + 1) y) hj (by simp [pad])
  simp_rw [row]
  rw [telescope (fun x => pad k f x j) hi (by simp [pad])]
  exact ite_eq_left ⟨hi, hj⟩

private noncomputable def masses (k : ℕ) (f : ℕ → ℕ → ℝ) (s : Times) : ℝ≥0∞ :=
  ENNReal.ofReal (difference (pad k f) s.1 s.2)

private theorem tail_sum (f : ℕ → ℕ → ℝ) (k : ℕ)
    (valid : ∀ i ≤ k, ∀ j ≤ k, 0 ≤ difference (pad k f) i j)
    (i j : ℕ) (hi : i ≤ k) (hj : j ≤ k) :
    ∑' s, (region i j).indicator (masses k f) s = ENNReal.ofReal (f i j) ∧ 0 ≤ f i j := by
  let cells := Ico i (k + 1) ×ˢ Ico j (k + 1)
  have nonneg (s : Times) (mem : s ∈ cells) : 0 ≤ difference (pad k f) s.1 s.2 := by
    simp [cells] at mem
    exact valid _ (by omega) _ (by omega)
  constructor
  · rw [tsum_eq_sum (s := cells), ← add_cells f k i j hi hj,
      ENNReal.ofReal_sum_of_nonneg nonneg]
    · refine sum_congr rfl fun s h => Set.indicator_of_mem ?_ _
      simp [cells] at h
      exact ⟨h.1.1, h.2.1⟩
    · intro s outside
      by_cases mem : s ∈ region i j
      · rw [Set.indicator_of_mem mem]
        simp [cells] at outside
        have a : i ≤ s.1 := mem.1
        have b : j ≤ s.2 := mem.2
        by_cases left : k < s.1
        · simp [masses, difference, pad, not_le_of_gt left, show ¬ s.1 + 1 ≤ k by omega]
        · have right : k < s.2 := by omega
          simp [masses, difference, pad, not_le_of_gt right, show ¬ s.2 + 1 ≤ k by omega]
      · exact Set.indicator_of_notMem mem _
  · rw [← add_cells f k i j hi hj]
    exact sum_nonneg nonneg

/-- Characterization of all tables on the bounded square of timing questions.
A nonnegative difference at every cell lets us build the required probability law. -/
public theorem feasible_iff (k : ℕ) (f : ℕ → ℕ → ℝ) :
    (∃ p : PMF Times, ∀ i ≤ k, ∀ j ≤ k, timing p i j = f i j) ↔
      f 0 0 = 1 ∧ ∀ i ≤ k, ∀ j ≤ k, 0 ≤ difference (pad k f) i j := by
  constructor
  · rintro ⟨p, fits⟩
    have same : pad k f = timing (p.map (cap k)) := by
      rw [truncated]
      funext i j
      unfold pad
      split
      · next h => exact (fits i h.1 j h.2).symm
      · rfl
    refine ⟨?_, fun i _ j _ => ?_⟩
    · rw [← fits 0 (Nat.zero_le k) 0 (Nat.zero_le k), timing_eq]
      simp [region]
    · rw [same, ← recover]
      exact ENNReal.toReal_nonneg
  · rintro ⟨one, valid⟩
    have total := (tail_sum f k valid 0 0 (Nat.zero_le k) (Nat.zero_le k)).1
    simp [region, one] at total
    let p : PMF Times := ⟨masses k f, CompleteLattice.summable.hasSum_iff.mpr total⟩
    refine ⟨p, fun i hi j hj => ?_⟩
    obtain ⟨sum, nonneg⟩ := tail_sum f k valid i j hi hj
    rw [timing_eq, measureReal_def,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete,
      PMF.toOuterMeasure_apply]
    exact (congrArg ENNReal.toReal sum).trans (ENNReal.toReal_ofReal nonneg)

/--
info: 'Ex.FreeWill.Agency.Timing.feasible_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms feasible_iff

end Ex.FreeWill.Agency.Timing
