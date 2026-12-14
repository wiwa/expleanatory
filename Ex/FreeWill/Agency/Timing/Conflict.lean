module

public import Ex.FreeWill.Agency.Timing.Feasibility
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A test the entire timing family could fail

Measure whether a decision takes at least one tick. Compare three conditions.
The hypothetical late rates are 1/4 normally and 3/4 after delaying either
consideration alone by one tick. Each change is in the expected direction.
Together they require negative probability for both considerations being ready
immediately. The example makes no claim about observed human data.

## Main statements

* `one_must_miss` locates a discrepancy of at least 1/12, including its direction.
* `sharp_tolerance` proves that this much error per entry suffices for a fit.
-/

namespace Ex.FreeWill.Agency.Timing

/-- At (1,1) there is no delay. At (1,0) the second reason is delayed
and at (0,1) the first reason is delayed. The timing threshold is always one.
Every readiness distribution misses at least one of the proposed rates. -/
public theorem one_must_miss (p : PMF Times) :
    1 / 3 ≤ timing p 1 1 ∨ timing p 1 0 ≤ 2 / 3 ∨ timing p 0 1 ≤ 2 / 3 := by
  have mass : 0 ≤ difference (timing p) 0 0 := by
    rw [← recover]
    exact ENNReal.toReal_nonneg
  have always : timing p 0 0 = 1 := by
    rw [timing_eq]
    simp [region]
  simp only [difference, always, Nat.zero_add] at mass
  by_contra! misses
  linarith

/-- A candidate table with probabilities 1/3, 2/3, 2/3 simultaneously attains
the bound. The joint distribution is allowed to correlate the two times. -/
public theorem sharp_tolerance (ε : ℝ) :
    (∃ p : PMF Times, |timing p 1 1 - 1 / 4| ≤ ε ∧
      |timing p 1 0 - 3 / 4| ≤ ε ∧ |timing p 0 1 - 3 / 4| ≤ ε) ↔ 1 / 12 ≤ ε := by
  constructor
  · rintro ⟨p, base, left, right⟩
    rcases one_must_miss p with high | low | low
    · linarith [(abs_le.mp base).2]
    · linarith [(abs_le.mp left).1]
    · linarith [(abs_le.mp right).1]
  · intro enough
    let f := fun i j : ℕ => (3 - (i : ℝ) - j) / 3
    have feasible : ∃ p : PMF Times, ∀ i ≤ 1, ∀ j ≤ 1, timing p i j = f i j := by
      refine (feasible_iff 1 f).mpr ⟨by norm_num [f], fun i hi j hj => ?_⟩
      interval_cases i <;> interval_cases j <;> norm_num [difference, pad, f]
    obtain ⟨p, fits⟩ := feasible
    refine ⟨p, ?_⟩
    rw [fits 1 le_rfl 1 le_rfl, fits 1 le_rfl 0 (by decide), fits 0 (by decide) 1 le_rfl]
    norm_num [f]
    exact enough

/--
info: 'Ex.FreeWill.Agency.Timing.one_must_miss' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms one_must_miss

/--
info: 'Ex.FreeWill.Agency.Timing.sharp_tolerance' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms sharp_tolerance

end Ex.FreeWill.Agency.Timing
