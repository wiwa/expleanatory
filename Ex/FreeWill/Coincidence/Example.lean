module

public import Ex.FreeWill.Coincidence.Main
public import Ex.FreeWill.Evidence.Memory
public import Ex.FreeWill.Agency.Reports
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# A 32 percent prediction

This is a hypothetical calculation. An independently specified reference predicts
32 percent yes. A specified rival gives equal weight to that very law and to 50 percent.
Both assume independent trials given the selected rate. A match in 1000 trials means
270 to 370 yes answers inclusive. No such observations of people are asserted.

## Main statements

* `shared_rate_can_still_lose` shows that a match favors the reference for every
  positive prior on both hypotheses, although the rival has a perfectly matching component.
* `bias_does_not_identify_source` realizes the 32 percent law under both copy programs.
  Assignment of the rival weights needs an argument beyond the different programs.
-/

@[expose] public section

namespace Ex.FreeWill.Coincidence

open Evidence Agency
open scoped ENNReal

/-- The reference distribution, with 8/25 chance of yes. -/
noncomputable def reference : PMF Bool :=
  PMF.ofFintype (fun b => ENNReal.ofReal (if b then 8 / 25 else 17 / 25)) (by
    rw [Fintype.sum_bool, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)

theorem rate_reference : rate reference = 8 / 25 := by
  change (ENNReal.ofReal (8 / 25)).toReal = _
  exact ENNReal.toReal_ofReal (by norm_num)

/-- A toy rival. Choose the mechanism once, before collecting the thousand answers. -/
noncomputable def candidate (b : Bool) : PMF Bool := if b then fair else reference

/-- False denotes the reference. True denotes the rival mixture.
In either case the report is true when the observed frequency is in range. -/
noncomputable def prediction (rival : Bool) : PMF Bool :=
  if rival then alternative reference fair candidate 1000 (1 / 20)
  else agreement 1000 (rate reference) (1 / 20) reference

private theorem close_weight :
    nearby reference fair candidate (1 / 20 + 1 / 20) = 1 / 2 := by
  have fairRate : rate fair = 1 / 2 := by
    norm_num [rate, fair_apply]
  have region : {i | |rate (candidate i) - rate reference| < 1 / 20 + 1 / 20} = {false} := by
    ext i
    cases i <;> norm_num [candidate, rate_reference, fairRate]
  rw [nearby, region, PMF.toOuterMeasure_apply_singleton, fair_apply]
  norm_num

private theorem small_tail : tail 1000 (1 / 20) < 1 / 6 := by
  have large := Real.add_one_lt_exp (by norm_num : (5 : ℝ) ≠ 0)
  have big : (6 : ℝ) < Real.exp 5 := by linarith
  rw [tail, show -2 * ((1000 : ℕ) : ℝ) * (1 / 20) ^ 2 = -5 by norm_num, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (by norm_num) big

/-- Record only whether the frequency matched. The rival predicts a match less often,
so this observation increases the posterior odds of the reference over the rival. -/
theorem shared_rate_can_still_lose (prior : PMF Bool)
    (both : ∀ b, b ∈ prior.support) :
    candidate false = reference ∧ prediction true true < prediction false true ∧
    ∃ seen : true ∈ (prior.bind prediction).support,
      posterior prior prediction true seen true * prior false <
        posterior prior prediction true seen false * prior true := by
  have lower : prediction true true < prediction false true := by
    apply match_favors_reference reference fair candidate (g := 1 / 20)
      (by decide) (by norm_num) (by norm_num)
    rw [close_weight]
    linarith [small_tail]
  have seen : true ∈ (prior.bind prediction).support :=
    (PMF.mem_support_bind_iff _ _ _).mpr
      ⟨false, both false, (lt_of_le_of_lt bot_le lower).ne'⟩
  exact ⟨rfl, lower, seen, (relative_gain_iff _ _ _ seen (both false) (both true)).mpr lower⟩

/-- At 32 percent, even recording a shared conditional account of the purpose of the
decision can leave the distributions identical alongside opposite exact-choice verdicts. -/
theorem bias_does_not_identify_source {V : Type*} (purpose : Bool → PMF V) :
    let read : Channel V := fun _ => purpose
    let direct := observe (copies reference) read Prod.fst
    let bypass := observe (copies reference) read Prod.snd
    direct = bypass ∧ rate (direct.map Prod.fst) = 8 / 25 ∧
      Choice.ExactChoice Prod.fst Prod.fst Prod.snd (true, true) ∧
      ¬ Choice.ExactChoice Prod.snd Prod.fst Prod.snd (true, true) := by
  intro read direct bypass
  obtain ⟨same, freq, _⟩ := any_bias reference purpose
  exact ⟨same, (congrArg rate freq).trans rate_reference, opposed_credit _⟩

/--
info: 'Ex.FreeWill.Coincidence.shared_rate_can_still_lose' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms shared_rate_can_still_lose

/--
info: 'Ex.FreeWill.Coincidence.bias_does_not_identify_source' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms bias_does_not_identify_source

end Ex.FreeWill.Coincidence
