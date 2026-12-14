module

public import Ex.FreeWill.Agency.Timing.Model

/-!
# Recovering a distribution of two competing times from decisions

Assume that random assignment of a delay preserves the joint law of undelayed
readiness times. Different tests can sample different trials. Correlation between
the two times within each trial is unrestricted. We ask only whether the time
of commitment was at least a specified number of ticks.

## Main statements

* `recover` computes one pair's probability from four timing questions.
* `timing_iff` characterizes agreement on every such probability, even if only
  one consideration can be delayed per test. It forces identical joint laws.

Choose a common threshold and delays to test simultaneous lower bounds on the two
times. Take successive differences of those probabilities to recover each mass.
Exact probabilities are assumed known. No claim about feasible sample size is made.
-/

namespace Ex.FreeWill.Agency.Timing

open MeasureTheory

/-- At least one of the two delays vanishes. -/
@[expose] public def Selective (d : Delay) : Prop := d.1 = 0 ∨ d.2 = 0

/-- The upper rectangle at the specified thresholds. -/
@[expose] public def region (i j : ℕ) : Set Times := {s | i ≤ s.1 ∧ j ≤ s.2}

/-- A single bit in a delay test reads the joint upper tail at any two thresholds. -/
public theorem read_region (p : PMF Times) (i j : ℕ) :
    let t := max i j
    let d := (t - i, t - j)
    Selective d ∧ p.toMeasure (region i j) = (p.map (late d t)) true := by
  intro t d
  constructor
  · show t - i = 0 ∨ t - j = 0
    unfold t
    omega
  · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply,
      PMF.toMeasure_apply_eq_toOuterMeasure_apply _ MeasurableSet.of_discrete]
    congr 1
    ext s
    simp [region, late, stop, d, t]
    omega

/-- The probability measured by a single delay test at the indicated thresholds. -/
@[expose] public noncomputable def timing (p : PMF Times) (i j : ℕ) : ℝ :=
  let t := max i j
  (p.map (late (t - i, t - j) t) true).toReal

/-- Adjacent differences in the first coordinate, then in the second. -/
@[expose] public def difference (table : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  (table i j - table (i + 1) j) - (table i (j + 1) - table (i + 1) (j + 1))

public theorem timing_eq (p : PMF Times) (i j : ℕ) :
    timing p i j = p.toMeasure.real (region i j) :=
  congrArg ENNReal.toReal (read_region p i j).2.symm

private theorem first_eq (p : PMF Times) (i j : ℕ) :
    p.toMeasure.real {s | s.1 = i ∧ j ≤ s.2} =
      timing p i j - timing p (i + 1) j := by
  have sub : region (i + 1) j ⊆ region i j :=
    fun _ h => ⟨le_trans (Nat.le_succ i) h.1, h.2⟩
  rw [timing_eq, timing_eq, ← measureReal_sdiff sub MeasurableSet.of_discrete]
  congr 1
  ext s
  simp [region]
  omega

/-- The inferred mass of each individual pair equals the four-cell difference. -/
public theorem recover (p : PMF Times) (i j : ℕ) :
    (p (i, j)).toReal = difference (timing p) i j := by
  let slice := fun k => {s : Times | s.1 = i ∧ k ≤ s.2}
  have sub : slice (j + 1) ⊆ slice j :=
    fun _ h => ⟨h.1, le_trans (Nat.le_succ j) h.2⟩
  have point : ({(i, j)} : Set Times) = slice j \ slice (j + 1) := by
    ext s
    simp [slice, Prod.ext_iff]
    omega
  rw [← PMF.toMeasure_apply_singleton p _ MeasurableSet.of_discrete, ← measureReal_def,
    point, measureReal_sdiff sub MeasurableSet.of_discrete]
  simp only [slice, first_eq, difference]

/-- Equal joint tails determine the mass at every pair, including boundary values. -/
public theorem equal_of_regions {p q : PMF Times}
    (same : ∀ i j, p.toMeasure (region i j) = q.toMeasure (region i j)) : p = q := by
  have eq : timing p = timing q := by
    funext i j
    rw [timing_eq, timing_eq, measureReal_def, measureReal_def, same]
  refine PMF.ext fun ⟨i, j⟩ => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top _) (q.apply_ne_top _),
    recover, recover, eq]

/-- Even one-sided delays and one-bit timing observations identify the entire
input law for this model. A different cause with that law remains possible. -/
public theorem timing_iff (p q : PMF Times) :
    (∀ d, Selective d → ∀ t, (p.map (late d t)) true = (q.map (late d t)) true) ↔ p = q := by
  constructor
  · intro agree
    refine equal_of_regions fun i j => ?_
    rw [(read_region p i j).2, (read_region q i j).2, agree _ (read_region p i j).1]
  · rintro rfl d _ t
    rfl

/--
info: 'Ex.FreeWill.Agency.Timing.read_region' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms read_region

/--
info: 'Ex.FreeWill.Agency.Timing.recover' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms recover

/--
info: 'Ex.FreeWill.Agency.Timing.equal_of_regions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms equal_of_regions

/--
info: 'Ex.FreeWill.Agency.Timing.timing_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms timing_iff

end Ex.FreeWill.Agency.Timing
