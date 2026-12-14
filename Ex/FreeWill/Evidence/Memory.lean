module

public import Ex.FreeWill.Evidence.Main
public import Ex.FreeWill.Evidence.Overlap

/-!
# Repeated answers can expose dependence or repeat the same information

One model draws a new bit at each trial. Another uses its first draw throughout.
The second reports alone can have identical laws while the paired records separate them.
Changing the initial law of a retained bit gives a different example.
There the two hypotheses differ, but repeating the question never yields another draw.

## Main statements

* `isolated_reports_match` matches both marginals and separates a joint event.
* `same_support_different_predictions` gives two mixtures that admit exactly the same
  hidden values but predict different answers.
* `retained_bit_error_floor` bounds the error of any adaptive binary plan on the mixtures.
-/

@[expose] public section

namespace Ex.FreeWill.Evidence

open scoped ENNReal

/-- Uniform distribution on the two answers. -/
noncomputable def fair : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

theorem fair_apply (b : Bool) : fair b = 2⁻¹ := rfl

/-- A new draw every time. -/
def fresh (p : PMF Bool) : Law Unit Bool := fun _ _ => p

/-- After a first draw, always copy the most recent observation. -/
noncomputable def retain (p : PMF Bool) : Law Unit Bool
  | [], _ => p
  | (_, b) :: _, _ => PMF.pure b

/-- Ask twice and disclose only the second result. -/
def second : Plan Unit Bool Bool :=
  .ask () fun _ => .ask () Plan.report

/-- With a fair initial bit each individual answer has the fair distribution.
Only one account allows observing true followed by false. -/
theorem isolated_reports_match :
    fresh fair [] () = retain fair [] () ∧
    second.run (fresh fair) [] = fair ∧ second.run (retain fair) [] = fair ∧
    likelihood (fresh fair) [((), false), ((), true)] = 2⁻¹ * 2⁻¹ ∧
    likelihood (retain fair) [((), false), ((), true)] = 0 ∧
    ¬ Agree (fresh fair) (retain fair) := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [second, Plan.run, fresh]
  · simp [second, Plan.run, retain]
  · simp [likelihood, fresh, fair_apply]
  · simp [likelihood, retain]
  · intro agree
    have eq := congrFun ((likelihood_eq_iff _ _).mpr agree) [((), false), ((), true)]
    simp [likelihood, fresh, retain, fair_apply] at eq

/-- Mix the fair law and a fixed yes in equal proportions. -/
noncomputable def tilted : PMF Bool :=
  fair.bind fun b => if b then PMF.pure true else fair

private theorem tilt_mass : tilted false = 2⁻¹ * 2⁻¹ ∧ tilted true = 2⁻¹ * 2⁻¹ + 2⁻¹ := by
  simp [tilted, PMF.bind_apply, fair_apply, add_comm]

/-- Identical options for the retained bit, different predictive weights.
They share three quarters of their mass. -/
theorem same_support_different_predictions :
    fair.support = tilted.support ∧ fair true < tilted true ∧
    overlap fair tilted = 2⁻¹ * 2⁻¹ + 2⁻¹ := by
  have pos : (0 : ℝ≥0∞) < 2⁻¹ * 2⁻¹ := by simp [pos_iff_ne_zero]
  have higher : (2⁻¹ : ℝ≥0∞) < 2⁻¹ * 2⁻¹ + 2⁻¹ :=
    by rw [add_comm]; exact ENNReal.lt_add_right (by simp) pos.ne'
  refine ⟨?_, by rw [fair_apply, tilt_mass.2]; exact higher, ?_⟩
  · ext b
    cases b <;> simp [PMF.mem_support_iff, fair_apply, tilt_mass.1, tilt_mass.2]
  · have lower : (2⁻¹ : ℝ≥0∞) * 2⁻¹ ≤ 2⁻¹ := by
      simpa only [mul_one] using mul_le_mul_right (ENNReal.inv_le_one.mpr (one_le_two (α := ℝ≥0∞)))
        (2⁻¹ : ℝ≥0∞)
    rw [overlap, tsum_bool, fair_apply, fair_apply, tilt_mass.1, tilt_mass.2,
      min_eq_right lower, min_eq_left higher.le]

private theorem after_first {V : Type*} (p q : PMF Bool) (plan : Plan Unit Bool V)
    (h : Record Unit Bool) (b : Bool) :
    plan.run (retain p) (((), b) :: h) = plan.run (retain q) (((), b) :: h) := by
  induction plan generalizing h b with
  | report => rfl
  | ask t next ih =>
    cases t
    rw [Plan.run, Plan.run, retain, retain, PMF.pure_bind, PMF.pure_bind]
    exact ih _ _ _

/-- Favor the tilted law on a true report. Every plan reports through one retained bit,
so its two error probabilities sum to at least three quarters. -/
theorem retained_bit_error_floor (plan : Plan Unit Bool Bool) :
    2⁻¹ * 2⁻¹ + 2⁻¹ ≤
      plan.run (retain fair) [] true + plan.run (retain tilted) [] false := by
  have via : ∃ report : Bool → PMF Bool, ∀ p, plan.run (retain p) [] = p.bind report := by
    cases plan with
    | report v => exact ⟨fun _ => PMF.pure v, fun _ => (PMF.bind_const _ _).symm⟩
    | ask t next =>
      cases t
      refine ⟨fun b => (next b).run (retain fair) [((), b)], fun p => ?_⟩
      rw [Plan.run, retain]
      exact congrArg p.bind (funext fun b => after_first p fair (next b) [] b)
  obtain ⟨report, eq⟩ := via
  rw [eq, eq, ← same_support_different_predictions.2.2]
  exact overlap_le_errors _ _ report

/--
info: 'Ex.FreeWill.Evidence.isolated_reports_match' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms isolated_reports_match

/--
info: 'Ex.FreeWill.Evidence.same_support_different_predictions' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms same_support_different_predictions

/--
info: 'Ex.FreeWill.Evidence.retained_bit_error_floor' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms retained_bit_error_floor

end Ex.FreeWill.Evidence
