module

public import Ex.FreeWill.Agency.Reports

/-!
# Fitting any discrete record when measurement is unconstrained

Specify a law for the binary decision and any additional observations after each
test history. Leave the distribution of the two candidate inputs and the way
the observations are produced free to fit that law. Give the two inputs independent
copies of the decision marginal. Generate the extra observations conditional on D.

## Main statements

* `uncalibrated_fit` makes both copy programs reproduce the entire law.
  The programs use the same inputs and reporting mechanism in distribution.
  A previously calibrated probe can invalidate the construction.

This is a representation of predictions. It supplies no evidence that either bit
really belongs to the person, that all four pairs are physically possible, or
that a signal recorded before D could have been generated from D.
-/

namespace Ex.FreeWill.Agency

open Evidence
open scoped ENNReal

variable {V T : Type*}

private theorem report_exists (law : PMF (Bool × V)) (d : Bool) :
    ∃ k : PMF V, ∀ v, law.map Prod.fst d * k v = law (d, v) := by
  classical
  have row : law.map Prod.fst d = ∑' v, law (d, v) := by
    rw [PMF.map_apply, tsum_prod', tsum_eq_single d]
    · simp
    · intro b ne
      simp [Ne.symm ne]
  rw [row]
  by_cases zero : ∑' v, law (d, v) = 0
  · refine ⟨law.map Prod.snd, fun v => ?_⟩
    rw [zero, zero_mul, tsum_eq_zero_iff.mp zero v]
  · have finite : ∑' v, law (d, v) ≠ ⊤ := row ▸ (law.map Prod.fst).apply_ne_top d
    exact ⟨PMF.normalize (fun v => law (d, v)) zero finite,
      fun _ => ENNReal.mul_div_cancel zero finite⟩

private theorem fit_one (law : PMF (Bool × V)) :
    ∃ k : Bool → PMF V, observe (copies (law.map Prod.fst)) (fun _ => k) Prod.fst = law := by
  classical
  choose k hk using report_exists law
  refine ⟨k, PMF.ext fun ⟨d, v⟩ => ?_⟩
  generalize law.map Prod.fst = p at *
  simp only [observe, copies, PMF.bind_bind, PMF.bind_map, Function.comp_def, PMF.bind_const]
  rw [PMF.bind_apply, tsum_eq_single d]
  · simpa using hk d v
  · intro b ne
    simp [Ne.symm ne]

/-- A single pair of latent mechanisms fits even the predictions for adaptive tests.
Here each history and test may have its own uncalibrated reporting rule.
Each decision program keeps copying the same input across all tests. -/
public theorem uncalibrated_fit (law : Law T (Bool × V)) :
    let inputs := fun h t => copies ((law h t).map Prod.fst)
    ∃ k : Record T (Bool × V) → T → Bool → PMF V,
      experiment inputs (fun h t _ => k h t) Prod.fst = law ∧
      experiment inputs (fun h t _ => k h t) Prod.snd = law := by
  intro inputs
  choose k fits using fun h t => fit_one (law h t)
  refine ⟨k, funext fun h => funext (fits h), funext fun h => funext fun t => ?_⟩
  exact (any_bias ((law h t).map Prod.fst) (k h t)).1.symm.trans (fits h t)

/--
info: 'Ex.FreeWill.Agency.uncalibrated_fit' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms uncalibrated_fit

end Ex.FreeWill.Agency
