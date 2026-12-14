module

public import Ex.FreeWill.Choice.Commitments
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Probability one and exact control of a decision

An alternative with positive probability at the actual contribution rules out exact
resolution. In the other direction, even two settings giving opposite answers almost
surely may leave exceptions. We test when this stronger evidence suffices for exact credit.
The residual law is the same under each setting. All input pairs are admissible.
We use almost-everywhere comparisons without assuming measurable rows. The counterexample
has measurable rows whenever singletons are measurable, including on the real unit interval.

## Main statements

* `residual_disagreement_excludes_exact` applies to arbitrary decisions and residual laws.
* `null_point_hides_exception` gives two trials agreeing almost surely at every setting.
* `almost_sure_test_iff` gives the sharp condition for unrestricted binary tables.
* `exact_of_open_exceptions` supplies a different sufficient condition for regular tables.
-/

namespace Ex.FreeWill.Choice.Trial

open MeasureTheory

universe u v w z

variable {H : Type u} {A : Type v} {U : Type w} {D : Type z} [MeasurableSpace U]

/-- A positive chance of any disagreement after fixing the actual contribution
already defeats exact resolution. No point-mass or uniformity assumption is needed. -/
public theorem residual_disagreement_excludes_exact (t : Trial H A U D) (law : Measure U)
    (positive : 0 < law {u | t.response t.source u ≠ t.actual}) : ¬ t.Exact := by
  intro credit
  exact positive.ne' (ae_iff.mp (ae_of_all law credit.2))

/-- The actual setting gives the observed answer almost surely. Some other setting
almost surely gives a different answer. -/
@[expose] public def AlmostSureContrast (t : Trial H A U D) (law : Measure U) : Prop :=
  (∀ᵐ u ∂law, t.response t.source u = t.actual) ∧
    ∃ a, ∀ᵐ u ∂law, t.response a u ≠ t.actual

/-- At one null point the second table forces true independently of the source.
This defeats sensitivity if the point is actual and defeats resolution otherwise.
Both tables agree on the actual inputs, actual decision and almost every response. -/
public theorem null_point_hides_exception (law : Measure U) (actualU x : U) (null : law {x} = 0) :
    ∃ direct other : Trial Unit Bool U Bool,
      direct.source = other.source ∧ direct.residual = actualU ∧ other.residual = actualU ∧
      direct.actual = other.actual ∧ (∀ a, direct.response a =ᵐ[law] other.response a) ∧
      direct.Exact ∧ other.AlmostSureContrast law ∧ ¬ other.Exact := by
  classical
  let direct : Trial Unit Bool U Bool :=
    ⟨fun _ pair => pair.1, (), decide (actualU = x), actualU⟩
  let other : Trial Unit Bool U Bool :=
    {direct with program := fun _ pair => if pair.2 = x then true else pair.1}
  have observed : other.actual = direct.actual := by
    by_cases eq : actualU = x <;> simp [other, direct, actual, response, eq]
  have away : ∀ᵐ u ∂law, u ≠ x := measure_eq_zero_iff_ae_notMem.mp null
  have usually (a : Bool) : ∀ᵐ u ∂law, other.response a u = a :=
    away.mono fun _ h => ite_eq_right h
  refine ⟨direct, other, rfl, rfl, rfl, observed.symm, fun a => (usually a).mono fun _ h => h.symm,
    ⟨⟨!direct.source, ?_⟩, fun _ => rfl⟩, ?_, ?_⟩
  · change (!direct.source) ≠ direct.source
    simp
  · rw [AlmostSureContrast, observed]
    exact ⟨usually direct.source, !direct.actual,
      (usually (!direct.actual)).mono fun _ eq => by rw [eq]; simp⟩
  · intro credit
    by_cases eq : actualU = x
    · obtain ⟨a, changed⟩ := credit.1
      exact changed (by simp [other, direct, actual, response, eq])
    · have wrong := credit.2 x
      simp [other, direct, actual, response, eq] at wrong

/-- For any specified actual residual, the probability-one test suffices in every binary
table iff every point has positive mass. -/
public theorem almost_sure_test_iff (law : Measure U) [IsProbabilityMeasure law] (actualU : U) :
    (∀ t : Trial Unit Bool U Bool, t.residual = actualU → t.AlmostSureContrast law → t.Exact) ↔
      ∀ u, 0 < law {u} := by
  constructor
  · intro test x
    by_contra notPositive
    have null : law {x} = 0 := nonpos_iff_eq_zero.mp (not_lt.mp notPositive)
    obtain ⟨_, other, _, _, same, _, _, _, contrast, denied⟩ :=
      null_point_hides_exception law actualU x null
    exact denied (test other same contrast)
  · intro charged t _ contrast
    obtain ⟨fixed, a, different⟩ := contrast
    have all := ae_eq_top.mpr fun u => (charged u).ne'
    rw [all, Filter.eventually_top] at fixed different
    exact ⟨⟨a, different t.residual⟩, fixed⟩

/-- Even without atoms, suppose each exception to the two proposed guarantees would
persist throughout a neighborhood, and every nonempty open set has positive mass.
Then the almost-sure guarantees suffice. Only the two tested settings need this property. -/
public theorem exact_of_open_exceptions [TopologicalSpace U] (t : Trial H A U D)
    (law : Measure U) [law.IsOpenPosMeasure] (a : A)
    (fixed : ∀ᵐ u ∂law, t.response t.source u = t.actual)
    (different : ∀ᵐ u ∂law, t.response a u ≠ t.actual)
    (openChange : IsOpen {u | t.response t.source u ≠ t.actual})
    (openMatch : IsOpen {u | t.response a u = t.actual}) : t.Exact := by
  refine ⟨⟨a, fun same => ?_⟩, fun u => ?_⟩
  · exact openMatch.measure_ne_zero law ⟨t.residual, same⟩
      (measure_eq_zero_iff_ae_notMem.mpr different)
  · by_contra wrong
    exact openChange.measure_ne_zero law ⟨u, wrong⟩ (ae_iff.mp fixed)

/--
info: 'Ex.FreeWill.Choice.Trial.residual_disagreement_excludes_exact' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms residual_disagreement_excludes_exact

/--
info: 'Ex.FreeWill.Choice.Trial.null_point_hides_exception' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms null_point_hides_exception

/--
info: 'Ex.FreeWill.Choice.Trial.almost_sure_test_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms almost_sure_test_iff

/--
info: 'Ex.FreeWill.Choice.Trial.exact_of_open_exceptions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exact_of_open_exceptions

end Ex.FreeWill.Choice.Trial
