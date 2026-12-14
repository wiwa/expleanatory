module

public import Ex.FreeWill.Agency.Reports

/-!
# When the overall answer rate settles a missing comparison

The actual pair is (1,1). We know the two responses with U = 1 both copy A.
The unconditional yes rate is constrained by further evidence, possibly to equal
that of A. All four comparisons are admissible, even if their sampling probabilities
are zero. Assume one stable rule.

## Main statements

* `rate_defeats_iff` allows any set of rates. A counterexample exists exactly when
  the evidence permits the rate for conjunction or for agreement of the bits.
* `rate_forces_iff` tests an exact rate matching A.
  The cell (1,0) must have positive mass different from the mass at (0,0).
* `copies_rate_iff` specializes to independent inputs with a common law.
  When each value has positive probability, precisely a biased law forces the verdict.
* `same_bits` is the rival at equal missing masses. It says yes when the two
  signals agree. It preserves the measured answers and the rate yet fails the guarantee.

The missing cell at (1,0) matters because it could refute control at the actual A.
Changing its answer loses its entire mass of yes answers. Only (0,0) can compensate.
-/

namespace Ex.FreeWill.Agency

open Choice
open scoped ENNReal

/-- At the actual pair, a contrasting answer is known. Only the guarantee is in doubt. -/
private theorem verdict (f : Inputs → Bool) (seen : ∀ a, f (a, true) = a) :
    ExactChoice f Prod.fst Prod.snd (true, true) ↔ f (true, false) = true := by
  constructor
  · exact fun yes => (yes.2 (true, false) rfl).trans (seen true)
  · intro stable
    refine ⟨⟨(false, true), rfl, by rw [seen, seen]; decide⟩, ?_⟩
    rintro ⟨a, b⟩ (same : a = true)
    subst a
    cases b
    · exact stable.trans (seen true).symm
    · rfl

/-- A rate interval can exclude both failures without pinning down the exact rate.
Its interpretation as a constraint on the true rate is an external assumption. -/
public theorem rate_defeats_iff (p : PMF Inputs) (allowed : ℝ≥0∞ → Prop) :
    (∃ f : Inputs → Bool, (∀ a, f (a, true) = a) ∧ allowed (p.map f true) ∧
      ¬ ExactChoice f Prod.fst Prod.snd (true, true)) ↔
      allowed (p (true, true)) ∨ allowed (p (true, true) + p (false, false)) := by
  constructor
  · rintro ⟨f, seen, accepts, fails⟩
    have lost := Bool.eq_false_iff.mpr fun yes => fails ((verdict f seen).mpr yes)
    cases other : f (false, false)
    · left
      simpa [PMF.map_apply, Fintype.sum_prod_type, seen, lost, other] using accepts
    · right
      simpa [PMF.map_apply, Fintype.sum_prod_type, seen, lost, other] using accepts
  · rintro (both | same)
    · let f := fun r : Inputs => r.1 && r.2
      have seen : ∀ a, f (a, true) = a := by decide
      refine ⟨f, seen, ?_, fun yes => Bool.false_ne_true ((verdict f seen).mp yes)⟩
      simpa [f, PMF.map_apply, Fintype.sum_prod_type] using both
    · let f := fun r : Inputs => r.1 == r.2
      have seen : ∀ a, f (a, true) = a := by decide
      refine ⟨f, seen, ?_, fun yes => Bool.false_ne_true ((verdict f seen).mp yes)⟩
      simpa [f, PMF.map_apply, Fintype.sum_prod_type] using same

/-- The rival flips A when U is zero. This preserves the yes rate exactly
when the two missing cells have equal probability, even for correlated inputs. -/
public theorem same_bits (p : PMF Inputs) :
    let f := fun r : Inputs => r.1 == r.2
    (∀ a, f (a, true) = a) ∧ ¬ ExactChoice f Prod.fst Prod.snd (true, true) ∧
      (p.map f true = p.map Prod.fst true ↔ p (false, false) = p (true, false)) := by
  intro f
  have seen : ∀ a, f (a, true) = a := by decide
  refine ⟨seen, fun yes => Bool.false_ne_true ((verdict f seen).mp yes), ?_⟩
  simp [f, PMF.map_apply, Fintype.sum_prod_type, ENNReal.add_right_inj (p.apply_ne_top _)]

/-- A rule matching the two probed answers and the exact overall rate must pass
precisely under these two conditions. This is an identification result for this data. -/
public theorem rate_forces_iff (p : PMF Inputs) :
    (∀ f : Inputs → Bool, (∀ a, f (a, true) = a) → p.map f true = p.map Prod.fst true →
      ExactChoice f Prod.fst Prod.snd (true, true)) ↔
      p (true, false) ≠ 0 ∧ p (false, false) ≠ p (true, false) := by
  rw [← not_iff_not]
  push Not
  rw [rate_defeats_iff p (fun r => r = p.map Prod.fst true)]
  have mass : p.map Prod.fst true = p (true, true) + p (true, false) := by
    simp [PMF.map_apply, Fintype.sum_prod_type]
  have zero : p (true, true) = p (true, true) + p (true, false) ↔ p (true, false) = 0 := by
    rw [← ENNReal.add_right_inj (p.apply_ne_top (true, true)) (b := p (true, false))
      (c := 0), add_zero, eq_comm]
  rw [mass, zero, ENNReal.add_right_inj (p.apply_ne_top _)]
  tauto

/-- With two independent copies and nondegenerate input probabilities, the
unmeasured cells have equal mass exactly at the fair law. -/
public theorem copies_rate_iff (p : PMF Bool) (no : p false ≠ 0) (yes : p true ≠ 0) :
    (∀ f : Inputs → Bool, (∀ a, f (a, true) = a) → (copies p).map f true = p true →
      ExactChoice f Prod.fst Prod.snd (true, true)) ↔ p false ≠ p true := by
  have result := rate_forces_iff (copies p)
  rwa [(copies_marginals p).1, copies_apply, copies_apply,
    and_iff_right (mul_ne_zero yes no), Ne, ENNReal.mul_left_inj no (p.apply_ne_top false)] at result

/--
info: 'Ex.FreeWill.Agency.same_bits' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms same_bits

/--
info: 'Ex.FreeWill.Agency.rate_defeats_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rate_defeats_iff

/--
info: 'Ex.FreeWill.Agency.rate_forces_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms rate_forces_iff

/--
info: 'Ex.FreeWill.Agency.copies_rate_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms copies_rate_iff

end Ex.FreeWill.Agency
