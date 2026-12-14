module

public import Ex.FreeWill.Evidence.Memory
public import Ex.FreeWill.Evidence.Repetition

/-!
# A new question or a new draw?

Compare the same two hypotheses in both designs. One predicts yes with probability
one half on the first draw, the other with probability three quarters. Each uses the
first answer throughout. Asking again and restarting the whole experiment then have
radically different error bounds.

## Main statements

* `restart_changes_inference` gives both bounds for this one pair.
-/

namespace Ex.FreeWill.Evidence

/-- With one initial draw, at least three quarters total error. With independent
restarts, both errors can be made smaller than any positive tolerance. -/
public theorem restart_changes_inference :
    let p := retain fair
    let q := retain tilted
    (∀ plan : Plan Unit Bool Bool, 2⁻¹ * 2⁻¹ + 2⁻¹ ≤ plan.run p [] true + plan.run q [] false) ∧
      ∃ plan : Plan Unit Bool Bool, ∀ ε : ℝ, 0 < ε → ∃ n : ℕ, 0 < n ∧
        ∃ s : Set (Fin n → Bool), (repeats (plan.run p []) n).real s < ε ∧
          (repeats (plan.run q []) n).real sᶜ < ε := by
  intro p q
  refine ⟨retained_bit_error_floor, (reliable_iff p q).mpr fun agree => ?_⟩
  have same : fair = tilted := agree [] one_ne_zero ()
  exact same_support_different_predictions.2.1.ne (congrArg (fun law : PMF Bool => law true) same)

/--
info: 'Ex.FreeWill.Evidence.restart_changes_inference' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms restart_changes_inference

end Ex.FreeWill.Evidence
