module

public import Ex.FreeWillTheorem.Countermodels
import Ex.FreeWillTheorem.ConstantBob

/-!
# Two tests one sheet can pass

Fix Bob's answer at one ray. At any different ray give him spin value one.
The two requirements always leave Alice at least one place for her zero.
This is useful for constructing histories that keep Bob's ray ambiguous.

## Main statements

* `compatible_pair` works for each triple, including those containing both rays.
-/

namespace Ex.FreeWillTheorem.Countermodels

/-- If the first test requires a zero, the second ray cannot occupy that
slot. Otherwise at most two slots are forbidden. -/
public theorem compatible_pair (ctx : Context) {w v : Ray} (distinct : v ≠ w) (b : Bool) :
    ∃ z, TwinAt ctx w z b ∧ TwinAt ctx v z false := by
  by_cases hit : Incident ctx w
  · obtain ⟨i, hi⟩ := hit
    have pick (z : ZeroSlot) (bit : b = isZero z i) (miss : slot ctx z ≠ some v) :
        TwinAt ctx w z b ∧ TwinAt ctx v z false := by
      constructor
      · intro j hj
        rwa [match_unique ctx j i w hj hi]
      · intro j hj
        have ne : j ≠ z := fun eq => miss (eq ▸ hj)
        simp [isZero, ne]
    cases b
    · obtain ⟨z, ne, miss⟩ := ConstantBob.another_slot ctx v i
      exact ⟨z, pick z (by simp [isZero, Ne.symm ne]) miss⟩
    · exact ⟨i, pick i (by simp [isZero])
        (fun hv => distinct (Option.some.inj (hv.symm.trans hi)))⟩
  obtain ⟨s, sc, sv, sb⟩ := can_set_bob ctx v false
  have ok := twin s
  rw [sc, sv, sb] at ok
  exact ⟨_, fun i hi => (hit ⟨i, hi⟩).elim, ok⟩

/--
info: 'Ex.FreeWillTheorem.Countermodels.compatible_pair'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms compatible_pair

end Ex.FreeWillTheorem.Countermodels
