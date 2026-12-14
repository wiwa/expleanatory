module

public import Ex.FreeWill.Evidence.Main

/-!
# What would separate the two sources?

Both hypotheses draw the same pair of binary inputs (A, U). One decision copies A,
the other U. A test records the decision and any further discrete information V at
the decision, such as its purpose, timing bin or the experience of authorship.
Its conditional distribution given (A, U, D) is the same under both hypotheses.
This is a restriction. A direct log of which mechanism fired can violate it.

## Main statements

* `indistinguishable_iff` gives necessary and sufficient conditions for the entire
  record to have the same distribution. The inputs need not be fair or independent.

On the diagonal A = U both hypotheses make the same contribution to the distribution.
Cancel that common mass at each recorded value. For each decision only one remaining
pair contributes on each side. Summing over extra information recovers its weight.
-/

@[expose] public section

namespace Ex.FreeWill.Agency

open scoped ENNReal

universe u

/-- First the proposed personal input, then the residual. -/
abbrev Inputs := Bool × Bool

/-- Conditional distribution of the extra record at a specified pair and decision. -/
abbrev Channel (V : Type u) := Inputs → Bool → PMF V

variable {V : Type u}

/-- The observer gets the decision itself as well as the extra record. -/
noncomputable def observe (p : PMF Inputs) (extra : Channel V) (select : Inputs → Bool) :
    PMF (Bool × V) :=
  p.bind fun x => (extra x (select x)).map (Prod.mk (select x))

private theorem mass (p : PMF Inputs) (extra : Channel V) (d : Bool) (v : V) :
    observe p extra Prod.fst (d, v) =
      p (d, d) * extra (d, d) d v + p (d, !d) * extra (d, !d) d v ∧
    observe p extra Prod.snd (d, v) =
      p (d, d) * extra (d, d) d v + p (!d, d) * extra (!d, d) d v := by
  classical
  cases d <;> simp [observe, PMF.bind_apply, Fintype.sum_prod_type, add_comm]

private theorem cross_iff (p : PMF Inputs) (extra : Channel V) :
    observe p extra Prod.fst = observe p extra Prod.snd ↔
      ∀ d v, p (d, !d) * extra (d, !d) d v = p (!d, d) * extra (!d, d) d v := by
  have localEq (d : Bool) (v : V) :
      observe p extra Prod.fst (d, v) = observe p extra Prod.snd (d, v) ↔
        p (d, !d) * extra (d, !d) d v = p (!d, d) * extra (!d, d) d v := by
    rw [(mass p extra d v).1, (mass p extra d v).2]
    exact ENNReal.add_right_inj (ENNReal.mul_ne_top (p.apply_ne_top _) (PMF.apply_ne_top _ _))
  constructor
  · exact fun same d v => (localEq d v).mp (by rw [same])
  · exact fun cross => PMF.ext fun ⟨d, v⟩ => (localEq d v).mpr (cross d v)

/-- The two ways the signals can disagree have equal mass. If they can disagree with
positive mass, their extra observations must also have identical laws at each fixed D. -/
def SwapSymmetric (p : PMF Inputs) (extra : Channel V) : Prop :=
  p (false, true) = p (true, false) ∧
    (p (false, true) ≠ 0 → ∀ d, extra (false, true) d = extra (true, false) d)

/-- Exact observational equivalence for a shared input law and measurement channel.
A difference confined to a pair with zero mass cannot separate these hypotheses. -/
theorem indistinguishable_iff (p : PMF Inputs) (extra : Channel V) :
    observe p extra Prod.fst = observe p extra Prod.snd ↔ SwapSymmetric p extra := by
  rw [cross_iff]
  constructor
  · intro eq
    have balance : p (false, true) = p (true, false) := by
      have weights := tsum_congr (L := .unconditional V) (eq false)
      simpa only [Bool.not_false, ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one] using weights
    refine ⟨balance, fun pos d => PMF.ext fun v => ?_⟩
    apply (ENNReal.mul_right_inj pos (p.apply_ne_top _)).mp
    cases d
    · simpa only [Bool.not_false, ← balance] using eq false v
    · simpa only [Bool.not_true, ← balance] using (eq true v).symm
  · rintro ⟨balance, same⟩ d v
    by_cases zero : p (false, true) = 0
    · cases d <;> simp [← balance, zero]
    · cases d <;> simp [balance, same zero]

/--
info: 'Ex.FreeWill.Agency.indistinguishable_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms indistinguishable_iff

end Ex.FreeWill.Agency
