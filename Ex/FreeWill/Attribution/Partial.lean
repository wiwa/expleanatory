module

public import Ex.FreeWill.Attribution.Main

/-!
# What follows when both the answers and the attribution are in doubt?

We know the actual answer and some comparison answers. For each admissible run
we are given which inputs would change and a record for each input.
A disputed rule assigns credit from these records, consistently with the same benchmarks.
The rule and all unmeasured answers are otherwise unrestricted.

## Main statements

* `possible_from_data_iff` tests whether **any** completion and rule can give credit.
  We need one potential alternative changing a nonempty set of unopposed inputs only.
  Every observed alternative must change at least one unopposed input.
* `forced_from_data_iff` tests whether **all** completions and rules give credit.
  We need an observed alternative changing only required inputs.
  Every potential alternative must change at least one required input.

Here an alternative gives a different answer. A potential one is either observed
to do so or still unmeasured. Correlated restrictions on the missing answers,
or doubts about which inputs would change, call for a different analysis.
-/

namespace Ex.FreeWill.Attribution

open Choice
open scoped Classical

variable {Case E R D I : Type*} [Nontrivial D] {tests : Commitments Case}
  {observe : Case → E} (consistent : ∃ rule, tests.Fits (rule ∘ observe))
  (answer : R → D) (actual : R) (measured : R → Prop)
  (known : measured actual) (changed : R → I → Prop) (record : I → E)

include known consistent

/-- To witness possibility it suffices to give at most one missing response
a different answer from the actual one. -/
public theorem possible_from_data_iff :
    let may := unopposed tests observe ∘ record
    (∃ (d : R → D) (rule : E → Prop), (∀ r, measured r → d r = answer r) ∧
      tests.Fits (rule ∘ observe) ∧ Settles d actual changed (rule ∘ record)) ↔
    (∃ r, (measured r → answer r ≠ answer actual) ∧ (∃ i, changed r i) ∧
      ∀ i, changed r i → may i) ∧
    (∀ r, measured r → answer r ≠ answer actual → ∃ i, changed r i ∧ may i) := by
  intro may
  constructor
  · rintro ⟨d, rule, fits, calibrated, yes⟩
    have h := (settles_possible_iff consistent d actual changed record).mp ⟨rule, calibrated, yes⟩
    obtain ⟨⟨r, diff, all⟩, every⟩ := h
    obtain ⟨i, change, _⟩ := every r diff
    exact ⟨⟨r, fun hr => by rwa [← fits r hr, ← fits actual known], ⟨i, change⟩, all⟩,
      fun s hs ne => every s (by rwa [fits s hs, fits actual known])⟩
  · rintro ⟨⟨r, diff, ⟨i, change⟩, all⟩, every⟩
    obtain ⟨other, ne⟩ := exists_ne (answer actual)
    let d := fun s => if measured s then answer s else if s = r then other else answer actual
    have fits : ∀ s, measured s → d s = answer s := fun s hs => ite_eq_left hs
    have yes : Settles d actual changed may := by
      refine ⟨⟨r, ?_, all⟩, fun s different => ?_⟩
      · rw [fits actual known]
        by_cases hr : measured r
        · rw [fits r hr]
          exact diff hr
        · simpa [d, hr] using ne
      · by_cases hs : measured s
        · exact every s hs (by rwa [← fits s hs, ← fits actual known])
        · by_cases same : s = r
          · subst s
            exact ⟨i, change, all i change⟩
          · simp [d, hs, same, known] at different
    obtain ⟨rule, calibrated, holds⟩ :=
      (settles_possible_iff consistent d actual changed record).mpr yes
    exact ⟨d, rule, fits, calibrated, holds⟩

/-- Two completions suffice for necessity. Fill every gap with the observed
actual answer to test for a witness, then with another answer to test the guarantee. -/
public theorem forced_from_data_iff :
    let must := required tests observe ∘ record
    (∀ (d : R → D) (rule : E → Prop), (∀ r, measured r → d r = answer r) →
      tests.Fits (rule ∘ observe) → Settles d actual changed (rule ∘ record)) ↔
    (∃ r, measured r ∧ answer r ≠ answer actual ∧ ∀ i, changed r i → must i) ∧
    (∀ r, (measured r → answer r ≠ answer actual) → ∃ i, changed r i ∧ must i) := by
  intro must
  constructor
  · intro forced
    let fill := fun (alt : D) r => if measured r then answer r else alt
    have each (alt : D) : Settles (fill alt) actual changed must :=
      (settles_forced_iff consistent (fill alt) actual changed record).mp
        fun rule => forced _ rule (fun _ h => ite_eq_left h)
    obtain ⟨r, diff, only⟩ := (each (answer actual)).1
    have hr : measured r := by
      by_contra missing
      simp [fill, missing] at diff
    refine ⟨⟨r, hr, by simpa [fill, hr, known] using diff, only⟩, fun s possible => ?_⟩
    obtain ⟨other, ne⟩ := exists_ne (answer actual)
    apply (each other).2
    by_cases hs : measured s
    · simpa [fill, hs, known] using possible hs
    · simpa [fill, hs, known] using ne
  · rintro ⟨⟨r, hr, diff, only⟩, every⟩ d rule fits calibrated
    refine (settles_forced_iff consistent d actual changed record).mpr ?_ rule calibrated
    refine ⟨⟨r, by rwa [fits r hr, fits actual known], only⟩, fun s ne => ?_⟩
    exact every s fun hs => by rwa [← fits s hs, ← fits actual known]

/--
info: 'Ex.FreeWill.Attribution.possible_from_data_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms possible_from_data_iff

/--
info: 'Ex.FreeWill.Attribution.forced_from_data_iff' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms forced_from_data_iff

end Ex.FreeWill.Attribution
