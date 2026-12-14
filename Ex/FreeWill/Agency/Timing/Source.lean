module

public import Ex.FreeWill.Agency.Timing.Main

/-!
# Does a recovered timing law ever determine who supplied it?

Fix any readiness law. Give two candidate sources independent draws from it.
Take only pairs of schedules with positive probability as admissible runs here.
One program uses the personal schedule, the other the outside schedule.
Either program realizes the recovered law before every delay test.

## Main statements

* `any_schedule` produces opposite baseline verdicts for conflicting reasons
  exactly when both answers have positive probability. This version needs no
  admissible exceptions of probability zero.

The construction still stipulates the source labels, joint distribution and
both programs. It is a check on what follows from identifying the timing law.
-/

namespace Ex.FreeWill.Agency.Timing

open Choice

/-- The admissible pairs are exactly the support of the experimental distribution.
The baseline answer is the winning reason's label. The same two proposed schedules
are used to predict experiments for any assignment of answers to reasons. -/
public theorem any_schedule (p : PMF Times) :
    let answer := fun s => (commit id (0, 0) s).answer
    let a := fun r : p.support × p.support => r.1.val
    let u := fun r : p.support × p.support => r.2.val
    (∀ s t, (s, t) ∈ (copies p).support ↔ s ∈ p.support ∧ t ∈ p.support) ∧
    (∀ supports, trials supports ((copies p).map Prod.fst) = trials supports p ∧
      trials supports ((copies p).map Prod.snd) = trials supports p) ∧
    ∀ x, ¬ ExactChoice (answer ∘ u) a u x ∧
      (ExactChoice (answer ∘ a) a u x ↔ ∀ b, b ∈ (p.map answer).support) := by
  intro answer a u
  obtain ⟨first, second⟩ := copies_marginals p
  refine ⟨?_, fun _ => by rw [first, second]; exact ⟨rfl, rfl⟩, fun x => ⟨?_, ?_⟩⟩
  · intro s t
    rw [PMF.mem_support_iff, copies_apply, mul_ne_zero_iff]
    exact Iff.rfl
  · rintro ⟨⟨r, same, diff⟩, _⟩
    exact diff (congrArg answer same)
  · constructor
    · rintro ⟨⟨r, _, different⟩, _⟩ b
      apply (PMF.mem_support_map_iff _ _ _).mpr
      by_cases same : answer (a x) = b
      · exact ⟨a x, x.1.property, same⟩
      · refine ⟨a r, r.1.property, ?_⟩
        change answer (a r) ≠ answer (a x) at different
        have binary : ∀ b c d : Bool, b ≠ c → c ≠ d → b = d := by decide
        exact binary _ _ _ different same
    · intro both
      obtain ⟨s, pos, other⟩ := (PMF.mem_support_map_iff _ _ _).mp (both (!(answer (a x))))
      exact ⟨⟨(⟨s, pos⟩, x.2), rfl, other.trans_ne (Bool.not_eq_self _).mp⟩,
        fun _ same => congrArg answer same⟩

/--
info: 'Ex.FreeWill.Agency.Timing.any_schedule' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms any_schedule

end Ex.FreeWill.Agency.Timing
