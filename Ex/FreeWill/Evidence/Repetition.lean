module

public import Ex.FreeWill.Evidence.Main
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.FieldSimp

/-!
# How far does one different prediction take us?

Repeat an entire binary experiment from a fresh start each time.
The explicit product law is an additional assumption. The observations inside
each experiment can still be dependent and its tests adaptive.

## Main statements

* `count_tails` bounds each tail of the observed count.
* `midpoint_errors` bounds each error by exp(−n Δ² / 2) for a gap Δ between
  the probabilities of yes. Apply Hoeffding's inequality to the count of yes reports.
* `reliable_iff` characterizes when independent repetitions of a binary experiment
  can make both error probabilities arbitrarily small.
-/

namespace Ex.FreeWill.Evidence

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Independent repetitions of a complete experiment, including its initial conditions. -/
@[expose] public noncomputable def repeats (p : PMF Bool) (n : ℕ) : Measure (Fin n → Bool) :=
  Measure.pi fun _ => p.toMeasure

public instance (p : PMF Bool) (n : ℕ) : IsProbabilityMeasure (repeats p n) := by
  unfold repeats
  infer_instance

/-- Probability of the binary report `true`, as a real number. -/
@[expose] public noncomputable def rate (p : PMF Bool) : ℝ := (p true).toReal

/-- Count a yes as one and a no as zero. -/
@[expose] public noncomputable def score : Bool → ℝ := ({true} : Set Bool).indicator 1

/-- Number of yes reports. -/
@[expose] public noncomputable def count {n : ℕ} (x : Fin n → Bool) : ℝ := ∑ i, score (x i)

private theorem centered (p : PMF Bool) (n : ℕ) :
    HasSubgaussianMGF (fun x => count x - n * rate p) (n * (1 / 2 : ℝ≥0) ^ 2) (repeats p n) := by
  have bounds : ∀ᵐ b ∂p.toMeasure, score b ∈ Set.Icc (0 : ℝ) 1 := by
    exact ae_of_all _ (fun b => by cases b <;> simp [score])
  have mean : (∫ b, score b ∂p.toMeasure) = rate p := by
    rw [score, integral_indicator_one (measurableSet_singleton _), Measure.real,
      PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
  have sub := hasSubgaussianMGF_of_mem_Icc (measurable_of_countable score).aemeasurable bounds
  simp only [mean, sub_zero, nnNorm_one] at sub
  let X := fun b => score b - rate p
  let measures := fun _ : Fin n => p.toMeasure
  have independent := iIndepFun_pi (μ := measures) (X := fun _ => X) (fun _ => sub.aemeasurable)
  have each (i : Fin n) : HasSubgaussianMGF (X ∘ Function.eval i) ((1 / 2 : ℝ≥0) ^ 2)
      (Measure.pi measures) := by
    have eval := measurePreserving_eval measures i
    apply HasSubgaussianMGF.of_map eval.measurable.aemeasurable
    rw [eval.map_eq]
    exact sub
  have total := HasSubgaussianMGF.sum_of_iIndepFun independent (s := Finset.univ)
    (c := fun _ => (1 / 2 : ℝ≥0) ^ 2) (fun i _ => each i)
  simpa only [repeats, measures, count, X, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using total

/-- Bound each tail separately, for a deviation of at least δ in the proportion
of yes reports over n independent restarts. -/
public theorem count_tails (p : PMF Bool) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hd : 0 ≤ δ) :
    let bound := Real.exp (-2 * n * δ ^ 2)
    (repeats p n).real {x | n * δ ≤ count x - n * rate p} ≤ bound ∧
    (repeats p n).real {x | n * δ ≤ -(count x - n * rate p)} ≤ bound := by
  intro bound
  have pos : 0 < (n : ℝ) := by exact_mod_cast hn
  have dist : 0 ≤ n * δ := by positivity
  have simplify : Real.exp (-(n * δ) ^ 2 /
      (2 * ((n * (1 / 2 : ℝ≥0) ^ 2 : ℝ≥0) : ℝ))) = bound := by
    unfold bound
    congr 1
    push_cast
    field_simp
  exact ⟨((centered p n).measure_ge_le dist).trans_eq simplify,
    ((centered p n).neg.measure_ge_le dist).trans_eq simplify⟩

/-- Favor the higher-rate hypothesis at or above the midpoint of the predicted counts. -/
@[expose] public noncomputable def high (p q : PMF Bool) (n : ℕ) : Set (Fin n → Bool) :=
  {x | n * ((rate p + rate q) / 2) ≤ count x}

/-- The same test bounds false positives under p and false negatives under q.
A tie at the midpoint is assigned to q. -/
public theorem midpoint_errors {p q : PMF Bool} (gap : rate p < rate q) {n : ℕ} (hn : 0 < n) :
    let bound := Real.exp (-(n : ℝ) * (rate q - rate p) ^ 2 / 2)
    (repeats p n).real (high p q n) ≤ bound ∧
    (repeats q n).real (high p q n)ᶜ ≤ bound := by
  intro bound
  have dist : 0 ≤ (rate q - rate p) / 2 := by positivity
  have simplify : Real.exp (-2 * n * ((rate q - rate p) / 2) ^ 2) = bound := by
    unfold bound
    congr 1
    ring
  constructor
  · refine le_trans (measureReal_mono ?_) ((count_tails p hn dist).1.trans_eq simplify)
    intro x hx
    change n * ((rate p + rate q) / 2) ≤ count x at hx
    change _ ≤ count x - n * rate p
    linarith
  · refine le_trans (measureReal_mono ?_) ((count_tails q hn dist).2.trans_eq simplify)
    intro x hx
    change ¬ n * ((rate p + rate q) / 2) ≤ count x at hx
    change _ ≤ -(count x - n * rate q)
    linarith

private theorem separate {p q : PMF Bool} (gap : rate p < rate q) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, 0 < n ∧ ∃ s : Set (Fin n → Bool),
      (repeats p n).real s < ε ∧ (repeats q n).real sᶜ < ε := by
  obtain ⟨n, large⟩ := exists_nat_gt (max 0 (-2 * Real.log ε / (rate q - rate p) ^ 2))
  obtain ⟨pos, bound⟩ := max_lt_iff.mp large
  have hn : 0 < n := by exact_mod_cast pos
  have small : Real.exp (-(n : ℝ) * (rate q - rate p) ^ 2 / 2) < ε := by
    rw [← Real.lt_log_iff_exp_lt he]
    have h := (div_lt_iff₀ (by positivity : 0 < (rate q - rate p) ^ 2)).mp bound
    linarith
  obtain ⟨fp, fn⟩ := midpoint_errors gap hn
  exact ⟨n, hn, _, fp.trans_lt small, fn.trans_lt small⟩

/-- A single experimental plan can be repeated independently to make each error
smaller than any given positive tolerance iff the hypotheses disagree on a reachable
prediction. Membership in the decision set favors q. The plan may depend on the pair. -/
public theorem reliable_iff {T O : Type*} (p q : Law T O) :
    (∃ plan : Plan T O Bool, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧ ∃ s : Set (Fin n → Bool),
      (repeats (plan.run p []) n).real s < ε ∧ (repeats (plan.run q []) n).real sᶜ < ε) ↔
      ¬ Agree p q := by
  constructor
  · rintro ⟨plan, reliable⟩ agree
    obtain ⟨n, _, s, fp, fn⟩ := reliable (1 / 2) (by norm_num)
    rw [(adaptive_iff p q).mpr agree plan] at fp
    have total := measureReal_add_measureReal_compl (μ := repeats (plan.run q []) n)
      s.toFinite.measurableSet
    rw [probReal_univ] at total
    linarith
  · intro disagree
    have differs : ∃ h, likelihood p h ≠ likelihood q h :=
      not_forall.mp fun eq => disagree ((likelihood_eq_iff p q).mp (funext eq))
    obtain ⟨h, diff⟩ := differs
    have gap : rate ((confirm h).run p []) ≠ rate ((confirm h).run q []) := by
      rw [rate, rate, confirm_probability, confirm_probability,
        Ne, ENNReal.toReal_eq_toReal_iff' (likelihood_ne_top p h) (likelihood_ne_top q h)]
      exact diff
    refine ⟨confirm h, fun _ he => ?_⟩
    rcases lt_or_gt_of_ne gap with lower | higher
    · exact separate lower he
    · obtain ⟨n, hn, s, fp, fn⟩ := separate higher he
      exact ⟨n, hn, sᶜ, fn, by rwa [compl_compl]⟩

/--
info: 'Ex.FreeWill.Evidence.count_tails' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms count_tails

/--
info: 'Ex.FreeWill.Evidence.midpoint_errors' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms midpoint_errors

/--
info: 'Ex.FreeWill.Evidence.reliable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms reliable_iff

end Ex.FreeWill.Evidence
