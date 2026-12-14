module

public import Ex.FreeWill.Coincidence.Counts

/-!
# Computing the probability of an interval of counts

The experiment in `Coincidence.Counts` draws a complete vector of independent bits.
Group vectors by the positions of their yes answers. This connects the measure on
vectors to the ordinary binomial sum over allowed counts.

## Main statements

* `band_probability` computes the chance of a match given the accepted counts.
  The count set can include impossible counts. Their binomial coefficients vanish.
-/

namespace Ex.FreeWill.Coincidence

open Evidence MeasureTheory Finset

variable {n : ℕ}

private def hits (x : Fin n → Bool) := univ.filter fun i => x i = true

private def pattern (s : Finset (Fin n)) (i : Fin n) := decide (i ∈ s)

private theorem decode (s : Finset (Fin n)) : hits (pattern s) = s := by
  ext i
  simp [hits, pattern]

private theorem encode (x : Fin n → Bool) : pattern (hits x) = x := by
  ext i
  simp [pattern, hits]

private theorem yes_count (x : Fin n → Bool) : count x = (hits x).card := by
  simp [count, score, Set.indicator, hits, sum_boole]

private theorem vector (p : PMF Bool) (s : Finset (Fin n)) :
    (repeats p n).real {pattern s} =
      (p true).toReal ^ s.card * (p false).toReal ^ (n - s.card) := by
  rw [measureReal_def, repeats, Measure.pi_singleton, ENNReal.toReal_prod]
  have each (i : Fin n) :
      (p.toMeasure {pattern s i}).toReal = if i ∈ s then (p true).toReal else (p false).toReal := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    by_cases mem : i ∈ s <;> simp [pattern, mem]
  simp only [each]
  rw [prod_ite (p := fun i => i ∈ s) (fun _ => (p true).toReal) (fun _ => (p false).toReal),
    prod_const, prod_const]
  have inside : univ.filter (fun i => i ∈ s) = s := by ext; simp
  have outside := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ s)
  rw [inside, card_univ, Fintype.card_fin] at outside
  have size : (univ.filter fun i => i ∉ s).card = n - s.card := by omega
  rw [inside, size]

private def level (n k : ℕ) : Finset (Fin n → Bool) :=
  (powersetCard k univ).image pattern

private theorem membership (x : Fin n → Bool) (k : ℕ) :
    x ∈ level n k ↔ (hits x).card = k := by
  constructor
  · intro mem
    obtain ⟨s, size, rfl⟩ := mem_image.mp mem
    rw [decode]
    exact (mem_powersetCard.mp size).2
  · intro eq
    exact mem_image.mpr ⟨hits x, mem_powersetCard.mpr ⟨subset_univ _, eq⟩, encode x⟩

private theorem mass (p : PMF Bool) (n k : ℕ) :
    (repeats p n).real (level n k) =
      n.choose k * (p true).toReal ^ k * (p false).toReal ^ (n - k) := by
  have injective : Function.Injective (pattern (n := n)) := Function.LeftInverse.injective decode
  rw [measureReal_def, ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),
    level, sum_image injective.injOn]
  have same (s : Finset (Fin n)) (mem : s ∈ powersetCard k univ) :
      (repeats p n {pattern s}).toReal =
        (p true).toReal ^ k * (p false).toReal ^ (n - k) := by
    rw [← measureReal_def, vector, (mem_powersetCard.mp mem).2]
  rw [sum_congr rfl same, sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_assoc]

/-- Each accepted count contributes its binomial probability exactly once. -/
public theorem band_probability (p : PMF Bool) (n : ℕ) (c δ : ℝ) (bins : Finset ℕ)
    (accepted : ∀ k : ℕ, k ≤ n → (k ∈ bins ↔ |(k : ℝ) - n * c| ≤ n * δ)) :
    rate (agreement n c δ p) =
      ∑ k ∈ bins, (n.choose k : ℝ) * (p true).toReal ^ k * (p false).toReal ^ (n - k) := by
  have cover : band n c δ = ⋃ k ∈ bins, (level n k : Set (Fin n → Bool)) := by
    ext x
    simp only [band, Set.mem_ofPred_eq, yes_count, Set.mem_iUnion, mem_coe, membership]
    have bound : (hits x).card ≤ n := by simpa using (hits x).card_le_univ
    simpa only [exists_prop, exists_eq_right'] using (accepted _ bound).symm
  have separate : (bins : Set ℕ).PairwiseDisjoint (fun k => (level n k : Set (Fin n → Bool))) := by
    intro i _ j _ ne
    exact Set.disjoint_left.mpr fun x hi hj =>
      ne (((membership x i).mp hi).symm.trans ((membership x j).mp hj))
  change (repeats p n).real (band n c δ) = _
  rw [cover, measureReal_biUnion_finset separate (fun k _ => (level n k).measurableSet)]
  exact sum_congr rfl fun k _ => mass p n k

/--
info: 'Ex.FreeWill.Coincidence.band_probability' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms band_probability

end Ex.FreeWill.Coincidence
