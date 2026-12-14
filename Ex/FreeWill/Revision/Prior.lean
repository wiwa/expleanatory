module

public import Ex.FreeWill.Revision.Main
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Choosing a revision in advance

A rival first selects a fixed version according to a discrete prior.
Compare this with a deterministic benchmark. No noise or mistakes in recording
the replies are modeled. A finite test may depend on the prior and the tolerance.

## Main statements

* `prior_test_iff` characterizes arbitrarily reliable separation in this design.
  Each positive-weight version must have some disagreement with the benchmark.
  For sufficiency it is enough to test the finitely many versions carrying most of the mass.
* `temporary_prior` contrasts the arbitrary revision in `every_finite_test_fits`
  with every fixed discrete prior on that same family.
-/

namespace Ex.FreeWill.Revision

open Evidence Filter
open scoped Classical ENNReal

variable {T O H : Type*}

/-- Prefer the benchmark on a true report. Even when no finite plan refutes the
whole family, its chance of matching can be made arbitrarily small if each
positive-weight version can be exposed. The confidence is relative to this prior. -/
public theorem prior_test_iff (base : T → O) (rival : H → T → O) (prior : PMF H) :
    (∀ ε : ℝ≥0∞, 0 < ε → ∃ plan : Plan T O Bool, verdict base plan = true ∧
      prior.map (fun i => verdict (rival i) plan) true < ε) ↔
      ∀ i ∈ prior.support, ∃ t, rival i t ≠ base t := by
  constructor
  · intro canTest i hi
    by_contra uniform
    have eq : rival i = base := funext fun t =>
      Classical.byContradiction fun diff => uniform ⟨t, diff⟩
    obtain ⟨plan, yes, small⟩ := canTest (prior i) ((prior.apply_pos_iff i).mpr hi)
    rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply] at small
    have bound : prior i ≤ prior.toOuterMeasure {j | verdict (rival j) plan = true} := by
      rw [← PMF.toOuterMeasure_apply_singleton]
      apply prior.toOuterMeasure_mono
      rintro j ⟨(e : j = i), _⟩
      change verdict (rival j) plan = true
      rwa [e, eq]
    exact (not_lt_of_ge bound) small
  · intro different ε pos
    have close := prior.hasSum_coe_one.eventually
      (lt_mem_nhds (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero pos.ne'))
    obtain ⟨s, big⟩ := close.exists
    let active := s.filter (· ∈ prior.support)
    obtain ⟨question, separates⟩ := Classical.axiomOfChoice
      (fun i : active => different i.val (Finset.mem_filter.mp i.property).2)
    let plan := check base (Finset.univ.image question).toList
    let reports := fun i => verdict (rival i) plan
    let dist := prior.map reports
    have failed : prior.toOuterMeasure s ≤ dist false := by
      rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      apply prior.toOuterMeasure_mono
      rintro i ⟨mem, supported⟩
      let j : active := ⟨i, Finset.mem_filter.mpr ⟨mem, supported⟩⟩
      change reports i = false
      exact Bool.eq_false_iff.mpr fun matched => separates j
        ((check_iff _ _ _).mp matched _ (Finset.mem_toList.mpr
          (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩)))
    refine ⟨plan, (check_iff _ _ _).mpr (fun _ _ => rfl), ?_⟩
    rw [PMF.toOuterMeasure_apply_finset] at failed
    have lower : 1 - ε < dist false := lt_of_lt_of_le big failed
    have total : dist true + dist false = 1 := by
      simpa only [tsum_fintype, Fintype.sum_bool] using dist.tsum_coe
    change dist true < ε
    by_contra large
    apply lower.not_ge
    have le := tsub_le_tsub_left (le_of_not_gt large) 1
    rwa [← total, ENNReal.add_sub_cancel_left (dist.apply_ne_top _), total] at le

/-- A version may always be found afterwards. With any advance discrete weighting,
an arbitrarily reliable finite test exists against the all-yes benchmark. -/
public theorem temporary_prior (prior : PMF Temporary) (ε : ℝ≥0∞) (pos : 0 < ε) :
    ∃ plan : Plan ℕ Bool Bool, verdict (fun _ => true) plan = true ∧
      prior.map (fun i => verdict i.val plan) true < ε :=
  (prior_test_iff (fun _ => true) Subtype.val prior).mpr
    (fun i _ => every_finite_test_fits.2 i) ε pos

/--
info: 'Ex.FreeWill.Revision.prior_test_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms prior_test_iff

/--
info: 'Ex.FreeWill.Revision.temporary_prior' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms temporary_prior

end Ex.FreeWill.Revision
