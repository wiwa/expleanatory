module

public import Ex.FreeWillTheorem.Histories.Inputs
import Mathlib.Data.Set.Finite.Lemmas

/-!
# A first sufficient time for a finite history

At a fixed frame time, ask whether the recorded facts up to and including
that time settle Alice's answer. The earliest sufficient time can precede
the display. It can also depend on the frame.

## Main statements

* `first_sufficient_time` finds a time at which the record suffices, while
  even supplementing the strictly earlier record with Alice's setting
  leaves the answer open. This dates a change in what the record determines.
  It does not locate a physical event common to all frames.
-/

namespace Ex.FreeWillTheorem.History

variable {Run : Type*} {h : History Run} {f : Boost}

/-- Every free site carries at least one observation. When there are
finitely many extra readings there are finitely many such dates. -/
private theorem finite_times [Finite h.Index] (f : Boost) (inputs : Set Event) :
    (h.freeTimes f inputs).Finite := by
  let sites : Set Event := insert h.schedule.settingA (insert h.schedule.settingB
    (insert h.schedule.responseA (insert h.schedule.responseB (Set.range h.site))))
  have finite : sites.Finite := by simp [sites, Set.finite_range]
  apply (finite.image (boostTime f)).subset
  rintro t ⟨p, ⟨_, fresh⟩, rfl⟩
  refine ⟨p, ?_, rfl⟩
  by_contra absent
  apply fresh
  intro r s _
  apply h.snapshot_eq_iff.mpr
  simp only [sites, Set.mem_insert_iff, Set.mem_range, not_or, not_exists] at absent
  obtain ⟨a, b, x, y, extra⟩ := absent
  exact ⟨fun eq => (a eq.symm).elim, fun eq => (b eq.symm).elim,
    fun eq => (x eq.symm).elim, fun eq => (y eq.symm).elim,
    fun i eq => (extra i eq).elim⟩

/-- The time lies between Alice's setting and readout, inclusive. The
strictly earlier record fails even with the setting given. No assumption
about the sufficiency of a particular set of intermediate inputs is needed. -/
public theorem first_sufficient_time [Finite h.Index] (twin : h.experiment.Twin)
    (free : h.TwoFrames) (overlap : h.experiment.Overlap (h.past f h.schedule.settingA)) :
    ∃ t, boostTime f h.schedule.settingA ≤ t ∧ t ≤ boostTime f h.schedule.responseA ∧
      Function.FactorsThrough h.experiment.alice (h.snapshot fun p => boostTime f p ≤ t) ∧
      ¬ h.Sufficient f {p | boostTime f p < t} := by
  let display := boostTime f h.schedule.responseA
  let dates := insert display (h.freeTimes f {p | boostTime f p < display})
  let resolves := fun t => Function.FactorsThrough h.experiment.alice
    (h.snapshot fun p => boostTime f p ≤ t)
  have finite : (dates ∩ {t | resolves t}).Finite :=
    ((finite_times f _).insert display).inter_of_left _
  have ends : display ∈ dates ∩ {t | resolves t} :=
    ⟨Set.mem_insert _ _, fun _ _ same => (h.snapshot_eq_iff.mp same).alice le_rfl⟩
  obtain ⟨t, ⟨_, enough⟩, first⟩ :=
    Set.exists_min_image _ id finite (Set.nonempty_of_mem ends)
  have upper : t ≤ display := first _ ends
  have lower : boostTime f h.schedule.settingA ≤ t := by
    by_contra! early
    obtain ⟨r, s, past, _, _, diff⟩ := varies_at_fixed_settings twin free overlap
    exact diff (enough (h.restrict (fun _ le => lt_of_le_of_lt le early) past))
  refine ⟨t, lower, upper, enough, ?_⟩
  intro earlier
  -- If the strict past already sufficed, the last free input in it
  -- would give a strictly earlier sufficient time.
  have prior : ∀ p ∈ {p | boostTime f p < t}, boostTime f p < display :=
    fun _ lt => lt_of_lt_of_le lt upper
  obtain ⟨_, _, _, latest, _⟩ :=
    last_free_input twin free overlap earlier (finite_times f _) prior
  obtain ⟨u, bound, _, _, byCut⟩ := free_input_boundary twin free overlap earlier prior
  have atCut : u ∈ h.freeTimes f {p | boostTime f p < t} :=
    (bound.unique latest.isLUB).symm ▸ latest.1
  obtain ⟨q, ⟨hq, fresh⟩, rfl⟩ := atCut
  have member : boostTime f q ∈ dates :=
    Set.mem_insert_of_mem _ ⟨q, ⟨prior q hq, fresh⟩, rfl⟩
  exact (not_lt_of_ge (first _ ⟨member, byCut⟩)) hq

/--
info: 'Ex.FreeWillTheorem.History.first_sufficient_time'
depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms first_sufficient_time

end Ex.FreeWillTheorem.History
