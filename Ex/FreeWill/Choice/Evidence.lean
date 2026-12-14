module

public import Ex.FreeWill.Choice.Chance
public import Ex.FreeWill.Choice.Source
public import Mathlib.Data.Fintype.Prod

/-!
# Who supplied the information in this decision?

Observe a single complete row, including the two source values and the decision.
At every history also observe the full decision support and exact binary probabilities,
averaging over independent uniform inputs. Switching which input the program reads can
leave this entire record identical while reversing a required judgment about the source.
The record omits the joint distribution of the inputs and decision on other trials.

## Main statements

* `exchanged_sources_agree` works for any finite sample type and nonconstant comparison.
* `decision_statistics_insufficient` applies the general test for definability to a
  reason-sensitive program. It excludes every revision using only this evidence.
-/

namespace Ex.FreeWill.Choice.Trial

universe u v w

variable {H : Type u} {A : Type v} {U : Type w}

/-- The one actual observation and the response statistics for every history.
The source and residual values are recorded together with the decision only on the actual run. -/
@[expose] public def record [Fintype A] [Fintype U] [Nonempty A] [Nonempty U]
    (t : Trial H A U Bool) :
    (H × A × U × Bool) × (H → Bool → Prop) × (H → ℚ) :=
  ((t.history, t.source, t.residual, t.actual), (fromSamples t.program).possible,
    fun h => chance (t.program h))

variable {S : Type v}

/-- Swapping two uniformly sampled inputs preserves all recorded observations.
When the table can change the actual answer, the two source judgments are opposite. -/
public theorem exchanged_sources_agree [Fintype S] [Nonempty S] (f : H → S → Bool)
    (h : H) (s : S) (varies : ∃ other, f h other ≠ f h s) :
    (viaSource f h s).record = (viaResidual f h s).record ∧
      (viaSource f h s).SourceOnly ∧ (viaResidual f h s).SourceInvariant := by
  obtain ⟨other, different⟩ := varies
  refine ⟨?_, ⟨⟨other, s, s, s, different⟩, fun _ _ _ => rfl⟩, fun _ _ => rfl⟩
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext i d
    apply propext
    constructor <;> rintro ⟨⟨a, u⟩, allowed⟩ <;> exact ⟨(u, a), allowed⟩
  · funext i
    have counts :
        (Finset.univ.filter fun pair : S × S => f i pair.1 = true).card =
        (Finset.univ.filter fun pair : S × S => f i pair.2 = true).card := by
      exact Finset.card_equiv (Equiv.prodComm S S) (by intro pair; simp)
    exact congrArg (fun k : ℕ => (k : ℚ) / Fintype.card (S × S)) counts

/-- Even giving the rule the actual inputs, every permitted decision and all assessment-specific
odds fails the two tests. The witness uses the same assessment thresholds as
`reasons_shift_open_decisions`. -/
public theorem decision_statistics_insufficient :
    ¬ ∃ rule, (tests (H := Bool) (A := Fin 10) (U := Fin 10) (D := Bool)).Fits
      (rule ∘ record) := by
  intro fits
  obtain ⟨same, direct, bypass⟩ := exchanged_sources_agree assessed false 0 ⟨5, by decide⟩
  exact ((Commitments.rule_exists_iff _ _).mp fits) _ _ direct bypass same

/--
info: 'Ex.FreeWill.Choice.Trial.exchanged_sources_agree' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms exchanged_sources_agree

/--
info: 'Ex.FreeWill.Choice.Trial.decision_statistics_insufficient' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms decision_statistics_insufficient

end Ex.FreeWill.Choice.Trial
